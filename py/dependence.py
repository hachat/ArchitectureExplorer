"""Dependence graphs (Parhi §1.4.4) and systolic mapping (Ch. 7, §7.2–7.4).

Mirrors lean/DspKb/Dependence.lean (namespace DSP.DG) and app/static/dg.js (the Explorer's Dependence graph pane);
tests/test_dependence.py checks this module against the Lean tables and against dg.js.

* fir_dg(N, K)               the regular 2D DG of an N-tap FIR over K input samples (Fig. 7.2): node (i, j) adds
                             w_j·x(i) into y(i + j); fundamental edges weight [1 0], input [0 1], result [1 −1].
* systolic(N, K, design | d, p, s)
                             linear mapping: processor pᵀI, time sᵀI, feasibility (7.2)/(7.3), HUE = 1/|sᵀd|, edge
                             mapping (pᵀe, sᵀe) with edge reversal where sᵀe < 0, and the systolic array it gives.
* unrolled(graph, K)         the DG of any SFG/DFG over K iterations: (u, n) → (v, n + w), no delays; ASAP schedule.
* matmul(R, C, K, solution | d, P, s, A, B)
                             §7.5: the 3D DG of C = A·B mapped to a 2D array by (d, Pᵀ, s) (Systolic.lean, Mapping3), run
                             clock by clock as the Lean `Exec.Run` semantics prescribes (DG.matArray_correct).
* delay_schedule(d, p, s, edges, N1)
                             §7.6: DGs with delays, link delay sᵀe + w·N′·|sᵀd| ≥ T_x per edge, eq. (7.24) (DG.delaySched_iff).
"""
from __future__ import annotations

from collections import defaultdict

FIR_EDGES = [
    {"id": "w", "label": "weight", "e": (1, 0), "note": "w_j is the same for every output: no precedence, may be reversed"},
    {"id": "x", "label": "input", "e": (0, 1), "note": "x(i) is the same for every tap: no precedence, may be reversed"},
    {"id": "y", "label": "result", "e": (1, -1), "note": "partial sum of y(i + j): reversed only by associativity"},
]

BOOK = {"dg": {"what": "dependence graph (§1.4.4), Fig. 1.26", "printed": 39, "pdf": 56},
        "regular": {"what": "regular DG, FIR space representation (Example 7.2.1, Fig. 7.2)", "printed": 190, "pdf": 205},
        "mapping": {"what": "projection, processor space and scheduling vectors, HUE, (7.2), (7.3), edge mapping", "printed": 191, "pdf": 206},
        "sched": {"what": "scheduling inequalities (7.16)–(7.20), RDG, Example 7.4.1", "printed": 202, "pdf": 217}}

# FIR systolic designs (§7.3) and Example 7.4.1: d, p, s and the edges as the book uses them (reversals included)
DESIGNS = {
    "B1": {"name": "B1: broadcast inputs, move results, weights stay", "d": (1, 0), "p": (0, 1), "s": (1, 0),
           "table": "7.1", "eq": "7.5", "printed": 192, "pdf": 207, "lean": "DG.table71"},
    "B2": {"name": "B2: broadcast inputs, move weights, results stay", "d": (1, -1), "p": (1, 1), "s": (1, 0),
           "table": "7.2", "eq": "7.7", "printed": 194, "pdf": 209, "lean": "DG.table72"},
    "F": {"name": "F: fan-in results, move inputs, weights stay", "d": (1, 0), "p": (0, 1), "s": (1, 1),
          "table": "7.3", "eq": "7.9", "printed": 196, "pdf": 211, "lean": "DG.table73"},
    "R1": {"name": "R1: results stay, inputs and weights move in opposite directions", "d": (1, -1), "p": (1, 1), "s": (1, -1),
           "table": "7.4", "eq": "7.10", "printed": 198, "pdf": 213, "lean": "DG.table74"},
    "R2": {"name": "R2: results stay, inputs and weights move in the same direction at different speeds", "d": (1, -1), "p": (1, 1),
           "s": (2, 1), "table": "7.5", "eq": "7.12", "printed": 199, "pdf": 214, "lean": "DG.table75"},
    "dualR2": {"name": "Dual R2: results stay, weights faster than inputs", "d": (1, -1), "p": (1, 1), "s": (1, 2),
               "table": "7.5", "eq": "7.12", "printed": 199, "pdf": 214, "lean": "DG.table75"},
    "W1": {"name": "W1: weights stay, inputs and results move in opposite directions", "d": (1, 0), "p": (0, 1), "s": (2, 1),
           "table": "7.6", "eq": "7.13", "printed": 200, "pdf": 215, "lean": "DG.table76"},
    "W2": {"name": "W2: weights stay, inputs and results move in the same direction", "d": (1, 0), "p": (0, 1), "s": (1, 2),
           "table": "7.7", "eq": "7.14", "printed": 200, "pdf": 215, "lean": "DG.table77"},
    "dualW2": {"name": "Dual W2: weights stay, inputs and results move in the same direction", "d": (1, 0), "p": (0, 1), "s": (1, -1),
               "table": "7.7", "eq": "7.14", "printed": 200, "pdf": 215, "lean": "DG.table77"},
    "ex741": {"name": "Example 7.4.1: s from the scheduling inequalities (T_mult 5, T_add 2, T_com 1)", "d": (1, -1), "p": (1, 1),
              "s": (9, 1), "table": "7.8", "eq": "7.23", "printed": 205, "pdf": 220, "lean": "DG.table78"},
}

LEAN = ["DG.DepGraph.acyclic_of_schedule", "DG.ofGDFG_periodic_iff", "DG.firDG_correct", "DG.Mapping.injective",
        "DG.Mapping.edge_uniform", "DG.Mapping.proc_along", "DG.Mapping.time_along", "DG.Mapping.respects", "DG.designs_feasible",
        "DG.designs_hue", "DG.Exec.run_correct", "DG.firArray_correct", "DG.designs_compute_fir"]


class DGError(ValueError):
    pass


def dot(a, b) -> int:
    return a[0] * b[0] + a[1] * b[1]


def _vec(v, name: str) -> tuple[int, int]:
    try:
        a, b = v
        return int(a), int(b)
    except (TypeError, ValueError):
        raise DGError(f"{name} must be a pair of integers [a, b]")


def fir_dg(N: int, K: int) -> dict:
    """Regular DG of an N-tap FIR over K input samples (Fig. 7.2). Node (i, j): y(i + j) += w_j · x(i)."""
    if not (1 <= N <= 32 and 1 <= K <= 48):
        raise DGError("taps N must be 1…32 and samples K 1…48")
    nodes = [{"id": f"{i},{j}", "i": i, "j": j, "computes": f"y({i + j}) += w{j}·x({i})"} for j in range(N) for i in range(K)]
    pts = {(i, j) for i in range(K) for j in range(N)}
    edges = [{"from": f"{i},{j}", "to": f"{i + e['e'][0]},{j + e['e'][1]}", "kind": e["id"]}
             for (i, j) in sorted(pts) for e in FIR_EDGES if (i + e["e"][0], j + e["e"][1]) in pts]
    return {"kind": "dg", "name": f"FIR DG, {N} taps, {K} samples", "N": N, "K": K, "dims": ["i (input sample)", "j (tap)"],
            "fundamental_edges": [{"id": e["id"], "label": e["label"], "e": list(e["e"]), "note": e["note"]} for e in FIR_EDGES],
            "nodes": nodes, "edges": edges, "regular": True,
            "lean": ["DG.firDG", "DG.firFund", "DG.firDG_correct"], "book": [BOOK["dg"], BOOK["regular"]]}


def _role(eid: str, pe: int, se: int) -> str:
    if pe == 0:
        return "stays" + (f" (recirculates through {se} D)" if se else "")
    if se == 0:
        return "fan-in (summed in one clock)" if eid == "y" else "broadcast"
    return f"moves {abs(pe)} PE {'right' if pe > 0 else 'left'} per {se} D"


def systolic(N: int, K: int, design: str | None = None, d=None, p=None, s=None) -> dict:
    """Map the FIR DG with (d, p, s) or a named design; checks feasibility and builds the edge table and array."""
    if design:
        if design not in DESIGNS:
            raise DGError("unknown design; one of " + ", ".join(DESIGNS))
        D = DESIGNS[design]
        d, p, s = D["d"], D["p"], D["s"]
    d, p, s = _vec(d, "d"), _vec(p, "p"), _vec(s, "s")
    g = fir_dg(N, K)
    sd = dot(s, d)
    checks = [
        {"id": "p_orthogonal_d", "ok": dot(p, d) == 0, "detail": f"pᵀd = {dot(p, d)} (must be 0, eq. 7.2: nodes along d share a processor)"},
        {"id": "s_not_orthogonal_d", "ok": sd != 0, "detail": f"sᵀd = {sd} (must be ≠ 0, eq. 7.3: one processor never runs two nodes at once)"},
        {"id": "p_nonzero", "ok": p != (0, 0), "detail": "p ≠ 0 (a processor axis)"},
    ]
    feasible = all(c["ok"] for c in checks)
    table = []
    for e in FIR_EDGES:
        v = e["e"]
        rev = dot(s, v) < 0
        if rev:
            v = (-v[0], -v[1])
        pe, se = dot(p, v), dot(s, v)
        table.append({"id": e["id"], "label": e["label"], "e": list(v), "reversed": rev, "pe": pe, "se": se,
                      "role": _role(e["id"], pe, se) if feasible else ""})
    checks.append({"id": "causal", "ok": True, "detail": "sᵀe ≥ 0 on every edge" + (
        " after reversing " + ", ".join(t["label"] for t in table if t["reversed"]) + " (no precedence / associativity, p. 198)"
        if any(t["reversed"] for t in table) else "")})
    for n in g["nodes"]:
        n["pe"], n["t"] = dot(p, (n["i"], n["j"])), dot(s, (n["i"], n["j"]))
    out = {"N": N, "K": K, "design": design, "mapping": {"d": list(d), "p": list(p), "s": list(s)}, "checks": checks,
           "feasible": feasible, "dg": g, "edges": table, "lean": LEAN, "book": [BOOK["mapping"], BOOK["sched"]]}
    if design:
        D = DESIGNS[design]
        out["book"] = [{"what": f"{D['name']}, eq. ({D['eq']}), Table {D['table']}", "printed": D["printed"], "pdf": D["pdf"]}] + out["book"]
        out["lean"] = [D["lean"], *LEAN]
    if not feasible:
        return out
    seen = defaultdict(list)
    for n in g["nodes"]:
        seen[(n["pe"], n["t"])].append(n["id"])
    pes = sorted({n["pe"] for n in g["nodes"]})
    times = [n["t"] for n in g["nodes"]]
    busy = defaultdict(int)
    for n in g["nodes"]:
        busy[n["pe"]] += 1
    out.update({
        "hue": 1 / abs(sd), "hue_den": abs(sd), "period": abs(sd),
        "conflicts": [v for v in seen.values() if len(v) > 1],  # always empty: Mapping.injective
        "pes": pes, "pe_count": len(pes), "time_span": [min(times), max(times)],
        "array": {"pes": [{"pe": q, "tasks": busy[q]} for q in pes],
                  "links": [{"signal": t["label"], "id": t["id"], "hop": t["pe"], "delays": t["se"], "role": t["role"]} for t in table]},
    })
    return out


def _contract(nodes: list[dict], edges: list[dict]) -> tuple[list[dict], list[dict]]:
    """Fold zero-time branch points ('node') into their edges: a → node (w1) → b (w2) becomes a → b (w1 + w2)."""
    keep = {n["id"] for n in nodes if n.get("op") != "node"}
    ins = defaultdict(list)
    for e in edges:
        ins[e["to"]].append(e)
    out = []

    def sources(v, w, depth=0):
        if depth > len(nodes):
            raise DGError("a loop of branch points without operations")
        if v in keep:
            yield v, w
            return
        for e in ins[v]:
            yield from sources(e["from"], w + int(e.get("delay", 0)), depth + 1)

    for e in edges:
        if e["to"] in keep:
            for u, w in sources(e["from"], int(e.get("delay", 0))):
                out.append({"from": u, "to": e["to"], "delay": w})
    return [n for n in nodes if n["id"] in keep], out


def unrolled(graph: dict, K: int = 4, t_mult: float = 2.0, t_add: float = 1.0) -> dict:
    """DG of an SFG/DFG over K iterations (§1.4.4): node (v, n) for every operation v and iteration n < K; the edge
    u → v with w delays becomes (u, n) → (v, n + w). No delays remain. ASAP times with the operation times."""
    import graphs
    if not (1 <= K <= 16):
        raise DGError("iterations K must be 1…16")
    dfg = graphs.to_dfg(graph, t_mult, t_add)
    nodes, edges = _contract(dfg["nodes"], dfg["edges"])
    if len(nodes) * K > 2000:
        raise DGError("graph too large to unroll; use fewer iterations")
    T = {n["id"]: float(n.get("time", 0)) for n in nodes}
    dg_nodes = [{"id": f"{n['id']}@{k}", "v": n["id"], "n": k, "op": n.get("op"), "time": T[n["id"]]} for k in range(K) for n in nodes]
    dg_edges = [{"from": f"{e['from']}@{k}", "to": f"{e['to']}@{k + e['delay']}", "w": e["delay"]}
                for k in range(K) for e in edges if k + e["delay"] < K]
    # ASAP schedule: start(v) = max over preds (start(u) + T_u); a cycle means a zero-delay loop (not a DG)
    preds = defaultdict(list)
    for e in dg_edges:
        preds[e["to"]].append(e["from"])
    start, state = {}, {}

    def visit(x):
        if state.get(x) == 1:
            raise DGError("zero-delay loop: the graph has no DG (and no schedule)")
        if x in start:
            return start[x]
        state[x] = 1
        start[x] = max((visit(u) + T[u.rsplit("@", 1)[0]] for u in preds[x]), default=0.0)
        state[x] = 2
        return start[x]

    for n in dg_nodes:
        n["start"] = visit(n["id"])
    span = max((n["start"] + n["time"] for n in dg_nodes), default=0.0)
    # rows in data-flow order: ASAP start in iteration 0, inputs first, outputs last
    rank = {"input": 0, "output": 2}
    first = {n["v"]: n["start"] for n in dg_nodes if n["n"] == 0}
    nodes.sort(key=lambda n: (rank.get(n.get("op"), 1), first.get(n["id"], 0), n["id"]))
    return {"kind": "dg", "name": f"DG of {graph.get('name') or 'the design'}, {K} iterations", "K": K,
            "ops": [n["id"] for n in nodes], "op_kind": {n["id"]: n.get("op") for n in nodes},
            "nodes": dg_nodes, "edges": dg_edges, "asap_span": span,
            "note": "one node per operation and iteration; a DFG edge with w delays links iteration n to iteration n + w",
            "lean": ["DG.ofGDFG", "DG.ofGDFG_periodic_iff", "DG.DepGraph.acyclic_of_schedule"], "book": [BOOK["dg"]]}


# ------------------------------------------------------------------------------------------------ §7.5 matrix product
MAT_EDGES = [{"id": "a", "e": (0, 1, 0), "label": "A(i, t) moves along j"},
             {"id": "b", "e": (1, 0, 0), "label": "B(t, j) moves along i"},
             {"id": "c", "e": (0, 0, 1), "label": "C(i, j) accumulates along t"}]

# Solutions 1–6 of §7.5 as in Systolic.lean (Solution 2 with the corrected Pᵀ row (0 1 1); see errata)
MAT_SOLUTIONS = {
    "sol1": {"d": (0, 0, 1), "P": ((1, 0, 0), (0, 1, 0)), "s": (1, 1, 1), "name": "Solution 1 (Fig. 7.19)"},
    "sol2": {"d": (1, 1, -1), "P": ((1, 0, 1), (0, 1, 1)), "s": (1, 1, 1), "name": "Solution 2, Pᵀ row 2 corrected to (0 1 1) (Fig. 7.20)"},
    "sol3": {"d": (1, 0, 1), "P": ((1, 0, -1), (0, 1, 0)), "s": (1, 1, 1), "name": "Solution 3"},
    "sol4": {"d": (1, 1, 1), "P": ((1, 0, -1), (0, 1, -1)), "s": (1, 1, 1), "name": "Solution 4 (hexagonal)"},
    "sol5": {"d": (0, 1, -1), "P": ((0, 1, 1), (1, 0, 0)), "s": (1, 2, 1), "name": "Solution 5"},
    "sol6": {"d": (2, 1, 1), "P": ((1, -1, -1), (0, 1, -1)), "s": (1, 1, 1), "name": "Solution 6"},
    "sol2_printed": {"d": (1, 1, -1), "P": ((1, 0, 1), (1, 1, 1)), "s": (1, 1, 1), "name": "Solution 2 as printed (p. 208): infeasible"},
    "sol7_printed": {"d": (-1, -1, 2), "P": ((1, 1, 0), (1, -1, 0)), "s": (1, 2, 1), "name": "Solution 7 as printed (p. 210): infeasible"},
}
BOOK["matmul"] = {"what": "§7.5 2D systolic arrays for matrix multiplication, Solutions 1–7, Table 7.9", "printed": 205, "pdf": 220}
BOOK["delays"] = {"what": "§7.6 systolic design for DGs with delays, (7.24), Example 7.6.1, Table 7.10", "printed": 210, "pdf": 225}


def dot3(a, b) -> int:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def _vec3(v, name: str):
    try:
        a, b, c = v
        return int(a), int(b), int(c)
    except (TypeError, ValueError):
        raise DGError(f"{name} must be three integers [a, b, c]")


def matmul(R: int = 3, C: int = 3, K: int = 3, solution: str | None = "sol1", d=None, P=None, s=None, A=None, B=None) -> dict:
    """2D systolic array for C = A·B (R × K times K × C) from the 3D DG node (i, j, t): c += a·b (§7.5).
    Checks Pᵀd = 0, sᵀd ≠ 0, rank Pᵀ = 2 (Mapping3.Feasible), maps every node to processor Pᵀ(i, j, t) and clock sᵀ(i, j, t),
    and runs the array: a cell reads each input from the neighbour Pᵀe away, sᵀe clocks earlier, or from the host when that
    neighbour is idle (Exec.Run). DG.matArray_correct proves the result is A·B for every feasible mapping."""
    if not (1 <= R <= 12 and 1 <= C <= 12 and 1 <= K <= 12):
        raise DGError("R, C and K must be 1…12")
    if d is None or P is None or s is None:
        if (solution or "sol1") not in MAT_SOLUTIONS:
            raise DGError("unknown solution; one of " + ", ".join(MAT_SOLUTIONS))
        S = MAT_SOLUTIONS[solution or "sol1"]
        d, P, s = S["d"], S["P"], S["s"]
    else:
        solution = None
    d, s = _vec3(d, "d"), _vec3(s, "s")
    if not isinstance(P, (list, tuple)) or len(P) != 2:
        raise DGError("P must be two rows [[..3..], [..3..]] (Pᵀ, the processor space matrix)")
    P1, P2 = _vec3(P[0], "P row 1"), _vec3(P[1], "P row 2")
    sd = dot3(s, d)
    checks = [
        {"id": "P_orthogonal_d", "ok": dot3(P1, d) == 0 and dot3(P2, d) == 0,
         "detail": f"Pᵀd = ({dot3(P1, d)}, {dot3(P2, d)}) (must be 0: nodes along d share a processor)"},
        {"id": "s_not_orthogonal_d", "ok": sd != 0, "detail": f"sᵀd = {sd} (must be ≠ 0)"},
        {"id": "P_rank_2", "ok": cross(P1, P2) != (0, 0, 0), "detail": f"P₁ × P₂ = {cross(P1, P2)} (must be ≠ 0: a 2D processor array)"},
    ]
    feasible = all(c["ok"] for c in checks)
    edges = []
    for e in MAT_EDGES:
        pe, se = (dot3(P1, e["e"]), dot3(P2, e["e"])), dot3(s, e["e"])
        edges.append({"id": e["id"], "label": e["label"], "e": list(e["e"]), "pe": list(pe), "se": se,
                      "role": "stays" if pe == (0, 0) else "broadcast/fan-in (0 clocks)" if se == 0 else f"moves {pe} per {se} D"})
    checks.append({"id": "causal", "ok": all(e["se"] >= 0 for e in edges), "detail": "sᵀe ≥ 0 on every edge (a link needs ≥ 0 registers)"})
    out = {"R": R, "C": C, "K": K, "solution": solution, "name": MAT_SOLUTIONS[solution]["name"] if solution else "custom mapping",
           "mapping": {"d": list(d), "P": [list(P1), list(P2)], "s": list(s)}, "checks": checks, "feasible": feasible,
           "edges": edges, "lean": ["DG.Mapping3.injective", "DG.matArray_correct", "DG.matSols_feasible", "DG.matSols_hue",
                                    "DG.table79", "DG.sol2_printed_bad", "DG.sol7_printed_bad"], "book": [BOOK["matmul"]]}
    if not feasible:
        return out
    A = [[int(v) for v in r] for r in A] if A is not None else [[i + t + 1 for t in range(K)] for i in range(R)]
    B = [[int(v) for v in r] for r in B] if B is not None else [[(t - j) % 3 - 1 for j in range(C)] for t in range(K)]
    if len(A) != R or any(len(r) != K for r in A) or len(B) != K or any(len(r) != C for r in B):
        raise DGError(f"A must be {R} × {K} and B {K} × {C}")
    nodes = [(i, j, t) for i in range(R) for j in range(C) for t in range(K)]
    proc = {I: (dot3(P1, I), dot3(P2, I)) for I in nodes}
    time = {I: dot3(s, I) for I in nodes}
    slot = defaultdict(list)
    for I in nodes:
        slot[(proc[I], time[I])].append(I)
    conflicts = [v for v in slot.values() if len(v) > 1]       # always empty: Mapping3.injective
    # Exec.Run: each input comes from the processor Pᵀe away, sᵀe clocks earlier, if that slot runs a node; else from the host
    arr: dict = {}
    hosted = 0
    # evaluate in a DG order (each edge raises i + j + t by 1); with sᵀe ≥ 0 (causal) this is also clock order. Exec.Run is a
    # fixed-point equation, so the order does not change the values; it only has to put producers first.
    for I in sorted(nodes, key=lambda I: (sum(I), I)):
        ins = []
        for k, e in enumerate(MAT_EDGES):
            pe = edges[k]["pe"]
            src = ((proc[I][0] - pe[0], proc[I][1] - pe[1]), time[I] - edges[k]["se"])
            prev = (I[0] - e["e"][0], I[1] - e["e"][1], I[2] - e["e"][2])
            if src in arr and slot[src] == [prev]:
                ins.append(arr[src][k])
            else:  # host feed of the DG boundary (Exec.Feeds): a(i, t), b(t, j), c = 0
                hosted += 1
                ins.append(A[I[0]][I[2]] if k == 0 else B[I[2]][I[1]] if k == 1 else 0)
        a, b, c = ins
        arr[(proc[I], time[I])] = (a, b, c + a * b)
    Cres = [[arr[(proc[(i, j, K - 1)], time[(i, j, K - 1)])][2] for j in range(C)] for i in range(R)]
    ref = [[sum(A[i][t] * B[t][j] for t in range(K)) for j in range(C)] for i in range(R)]
    pes = sorted(set(proc.values()))
    times = sorted(set(time.values()))
    out.update({"hue": 1 / abs(sd), "hue_den": abs(sd), "pe_count": len(pes), "pes": [list(q) for q in pes],
                "time_span": [times[0], times[-1]], "conflicts": [[list(I) for I in v] for v in conflicts],
                "schedule": [{"node": list(I), "pe": list(proc[I]), "t": time[I]} for I in sorted(nodes, key=lambda I: (time[I], I))],
                "A": A, "B": B, "product": Cres, "reference": ref, "correct": Cres == ref and not conflicts,
                "host_inputs": hosted})
    return out


def delay_schedule(d=(0, 1), p=(1, 0), s=(1, 1), edges=None, N1: int = 4) -> dict:
    """§7.6: iteration l of node I runs at sᵀI + l·N′·|sᵀd|. An edge e with w delays and producer time T_x is met in every
    iteration iff sᵀe + w·N′·|sᵀd| ≥ T_x, eq. (7.24) (DG.delaySched_iff). Default: Example 7.6.1 (Table 7.10)."""
    d, p, s = _vec(d, "d"), _vec(p, "p"), _vec(s, "s")
    if edges is None:
        edges = [{"id": "a", "e": [0, 1], "w": 0, "T": 1}, {"id": "b", "e": [1, 0], "w": 0, "T": 1},
                 {"id": "c", "e": [-1, -1], "w": 4, "T": 1}]
    if not isinstance(edges, list) or not edges:
        raise DGError("edges must be a list of {id, e: [a, b], w: delays, T: producer time}")
    N1 = int(N1)
    if N1 < 1:
        raise DGError("N1 (N′, nodes per projection line) must be ≥ 1")
    sd = dot(s, d)
    period = N1 * abs(sd)
    rows = []
    for k, e in enumerate(edges):
        v = _vec(e.get("e"), f"edge {k}")
        w, T = int(e.get("w", 0)), int(e.get("T", 1))
        if w < 0:
            raise DGError("delays w must be ≥ 0")
        link = dot(s, v) + w * period
        rows.append({"id": str(e.get("id", k)), "e": list(v), "w": w, "T": T, "pe": dot(p, v), "se": dot(s, v),
                     "link": link, "ok": link >= T})
    checks = [{"id": "p_orthogonal_d", "ok": dot(p, d) == 0, "detail": f"pᵀd = {dot(p, d)} (must be 0)"},
              {"id": "s_not_orthogonal_d", "ok": sd != 0, "detail": f"sᵀd = {sd} (must be ≠ 0)"},
              {"id": "eq_7_24", "ok": all(r["ok"] for r in rows), "detail": "sᵀe + w·N′·|sᵀd| ≥ T_x on every edge (7.24)"}]
    return {"mapping": {"d": list(d), "p": list(p), "s": list(s)}, "N1": N1, "iteration_period": period, "hue": (1 / abs(sd)) if sd else None,
            "edges": rows, "checks": checks, "feasible": all(c["ok"] for c in checks),
            "lean": ["DG.delaySched_iff", "DG.delayLink", "DG.ex761_ineq", "DG.table710"], "book": [BOOK["delays"]]}


def dependence_graph(N: int | None = None, K: int | None = None, design: str | None = None, d=None, p=None, s=None,
                     graph: dict | None = None, iterations: int | None = None, t_mult: float = 2.0, t_add: float = 1.0) -> dict:
    """One entry point for the API and MCP: `graph` → unrolled DG; otherwise the FIR DG and, with design or d/p/s, its mapping."""
    if graph is not None:
        return unrolled(graph, int(iterations or K or 4), t_mult, t_add)
    N, K = int(N or 4), int(K or 6)
    if design or (d is not None and p is not None and s is not None):
        return systolic(N, K, design, d, p, s)
    return fir_dg(N, K)


# ------------------------------------------------------------------------------------------------ FIR array as an SFG
SFG_DESIGNS = ("B1", "F", "W2", "dualW2")   # weights stay (pᵀ(1, 0) = 0) and HUE = 1 (sᵀd = 1)


def array_checks(N: int, design: str | None = None, d=None, p=None, s=None) -> tuple[list[dict], tuple | None]:
    """Preconditions for drawing the systolic array of an FIR design as a signal-flow graph (Explorer step 'systolic')."""
    if design:
        if design not in DESIGNS:
            raise DGError("unknown design; one of " + ", ".join(DESIGNS))
        D = DESIGNS[design]
        d, p, s = D["d"], D["p"], D["s"]
    d, p, s = _vec(d, "d"), _vec(p, "p"), _vec(s, "s")
    c = [{"id": "p_orthogonal_d", "ok": dot(p, d) == 0 and p != (0, 0), "detail": f"pᵀd = {dot(p, d)}, p = {p} (7.2: nodes along d share a processor)"},
         {"id": "s_not_orthogonal_d", "ok": dot(s, d) != 0, "detail": f"sᵀd = {dot(s, d)} (7.3)"},
         {"id": "weights_stay", "ok": d[1] == 0 and dot(p, (1, 0)) == 0,
          "detail": f"pᵀ(1, 0) = {dot(p, (1, 0))}: each processor keeps its own coefficient w_j, so the array is a fixed-coefficient "
                    "SFG (designs with moving weights, B2, R1, R2, dual R2, are arrays whose coefficients travel; see the Dependence graph pane)"},
         {"id": "full_rate", "ok": dot(s, d) == 1,
          "detail": f"sᵀd = {dot(s, d)}: a new sample every clock (HUE = 1); with |sᵀd| = k the array takes a sample every k clocks (W1: k = 2)"}]
    return c, (d, p, s)


def systolic_fir_graph(taps: list, d, p, s, name: str = "") -> dict:
    """The array of a weight-stationary, full-rate FIR design (d = (1, 0), p = (0, ±1), s = (1, s₂)) as an SFG.
    Processor j holds w_j (node t_j: its input register tap, a_j: its adder; the book-grid names of the FIR family). The input travels along the input edge (0, 1) with |s₂| registers per hop (s₂ = 0: broadcast),
    the partial sum along the result edge (1, −1) with |1 − s₂| registers per hop (0: fan-in chain). Edges with sᵀe < 0 are
    reversed (p. 198), so every link has ≥ 0 registers. DG.firArray_correct: the array outputs y(n − latency)."""
    N = len(taps)
    s2, sy = s[1], s[0] - s[1]
    nodes = [{"id": "x", "op": "input"}] + [{"id": f"t{j}"} for j in range(N)] + [{"id": f"a{j}"} for j in range(N)] + [{"id": "y", "op": "output"}]
    edges = []
    if s2 >= 0:
        edges.append({"from": "x", "to": "t0", "delay": 0, "gain": 1})
        edges += [{"from": f"t{j}", "to": f"t{j + 1}", "delay": s2, "gain": 1} for j in range(N - 1)]
    else:
        edges.append({"from": "x", "to": f"t{N - 1}", "delay": 0, "gain": 1})
        edges += [{"from": f"t{j + 1}", "to": f"t{j}", "delay": -s2, "gain": 1} for j in reversed(range(N - 1))]
    edges += [{"from": f"t{j}", "to": f"a{j}", "delay": 0, "gain": taps[j], "multiplier": True} for j in range(N)]
    if sy >= 0:
        edges += [{"from": f"a{j + 1}", "to": f"a{j}", "delay": sy, "gain": 1} for j in reversed(range(N - 1))]
        edges.append({"from": "a0", "to": "y", "delay": 0, "gain": 1})
    else:
        edges += [{"from": f"a{j}", "to": f"a{j + 1}", "delay": -sy, "gain": 1} for j in range(N - 1)]
        edges.append({"from": f"a{N - 1}", "to": "y", "delay": 0, "gain": 1})
    return {"kind": "sfg", "name": name or f"systolic array, d = {tuple(d)}, p = {tuple(p)}, s = {tuple(s)} ({N} taps)",
            "nodes": nodes, "edges": edges}
