"""Dependence graphs (Parhi §1.4.4) and systolic mapping (Ch. 7, §7.2–7.4).

Mirrors lean/DspKb/Dependence.lean (namespace DSP.DG) and app/static/dg.js (the Explorer's Dependence graph pane);
tests/test_dependence.py checks this module against the Lean tables and against dg.js.

* fir_dg(N, K)               the regular 2D DG of an N-tap FIR over K input samples (Fig. 7.2): node (i, j) adds
                             w_j·x(i) into y(i + j); fundamental edges weight [1 0], input [0 1], result [1 −1].
* systolic(N, K, design | d, p, s)
                             linear mapping: processor pᵀI, time sᵀI, feasibility (7.2)/(7.3), HUE = 1/|sᵀd|, edge
                             mapping (pᵀe, sᵀe) with edge reversal where sᵀe < 0, and the systolic array it gives.
* unrolled(graph, K)         the DG of any SFG/DFG over K iterations: (u, n) → (v, n + w), no delays; ASAP schedule.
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
        "DG.designs_hue"]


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


def dependence_graph(N: int | None = None, K: int | None = None, design: str | None = None, d=None, p=None, s=None,
                     graph: dict | None = None, iterations: int | None = None, t_mult: float = 2.0, t_add: float = 1.0) -> dict:
    """One entry point for the API and MCP: `graph` → unrolled DG; otherwise the FIR DG and, with design or d/p/s, its mapping."""
    if graph is not None:
        return unrolled(graph, int(iterations or K or 4), t_mult, t_add)
    N, K = int(N or 4), int(K or 6)
    if design or (d is not None and p is not None and s is not None):
        return systolic(N, K, design, d, p, s)
    return fir_dg(N, K)
