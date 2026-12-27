"""Folding (Parhi Ch. 6): time-multiplex the operations of a DFG onto a few hardware units.

Mirrors lean/DspKb/Folding.lean:
  * folding equation (6.1)  D_F(U → V) = N·w(e) − P_U + v − u            (Fold.Folding.DF)
  * realizable iff D_F ≥ 0 on every edge (p. 153)                         (Fold.Folding.Realizable)
  * retiming for folding (6.3–6.5): r(U) − r(V) ≤ ⌊D_F/N⌋, solved by Bellman–Ford on the constraint graph (§4.3)
                                                                          (Fold.Folding.retime_realizable_iff)
  * the folded hardware computes the DFG: every value switched into H_V at N·l + v is the DFG's input of V at
    iteration l (Fold.Folding.folded_reads / folded_correct), simulated here step by step by `simulate`
  * registers: one tapped chain per unit as in Fig. 6.4 (unitRegisters), and the lifetime-analysis minimum
    (§6.3.1, Table 6.4, maxLive) reached by forward-backward allocation (§6.3.2)

The input node is a source that delivers x(l) at time N·l (order 0, P = 0); the output node is a sink sampled at N·l
(order 0, P = 0). With r(input) = 0 the folded output is y delayed by r(output) samples (retiming, Ch. 4).
"""
from __future__ import annotations

import math
import re
from collections import defaultdict

import graphs as G

OPS = ("mult", "add")


class FoldError(G.GraphError):
    pass


def op_dfg(graph: dict, t_mult: float = 2.0, t_add: float = 1.0) -> dict:
    """The DFG with operation nodes only: branch points (1-input pass nodes) are wires and are contracted, their delays
    added to the edges through them and their signs multiplied (an edge with sign −1 is subtracted at its adder). A sum of
    k > 2 values is k − 1 two-input additions, and an output that sums is an adder followed by the output terminal, so
    every operation fits one unit and every output is sampled."""
    d = G.to_dfg(graph, t_mult, t_add)
    nodes = {n["id"]: dict(n) for n in d["nodes"]}
    if any(n.get("op") == "mult2" for n in nodes.values()):
        raise FoldError("fold the design before splitting multipliers (fine-grain pipelining)")
    edges = [dict(e) for e in d["edges"]]
    passes = [v for v, n in nodes.items() if n.get("op") in (None, "node")]
    for p in passes:
        ins = [e for e in edges if e["to"] == p]
        outs = [e for e in edges if e["from"] == p]
        if len(ins) > 1:
            raise FoldError(f"node {p} sums several inputs but is not an adder")
        edges = [e for e in edges if e["to"] != p and e["from"] != p]
        if ins:
            for o in outs:
                edges.append({"from": ins[0]["from"], "to": o["to"], "delay": ins[0]["delay"] + o["delay"],
                              **_sign(ins[0].get("sign", 1) * o.get("sign", 1))})
        del nodes[p]
    for v in [v for v, n in nodes.items() if n.get("op") == "add" and n.get("port") == "output"]:
        s, n = f"Σ{v}", nodes.pop(v)
        nodes[s] = {**n, "id": s, "port": None}
        nodes[v] = {"id": v, "op": "output", "time": 0}
        edges = [{**e, "to": s} if e["to"] == v else e for e in edges] + [{"from": s, "to": v, "delay": 0}]
    for v in [v for v, n in nodes.items() if n.get("op") == "add"]:
        ins = [e for e in edges if e["to"] == v]
        if len(ins) <= 2:
            continue
        # inputs of the tightest loops (fewest delays around) join last, so splitting the sum adds the least work to a loop
        loop = _least_delay(edges, v)
        ins.sort(key=lambda e: -(loop.get(e["from"], math.inf) + e["delay"]))
        edges = [e for e in edges if e["to"] != v]
        acc = ins[0]
        for i, e in enumerate(ins[1:]):
            last = i == len(ins) - 2
            t = v if last else f"{v}#{i + 1}"
            if not last:
                nodes[t] = {"id": t, "op": "add", "inputs": 2, "time": t_add}
            edges += [{**acc, "to": t}, {**e, "to": t}]
            acc = {"from": t, "delay": 0}
        nodes[v] = {**nodes[v], "inputs": 2, "time": t_add}
    return {"nodes": list(nodes.values()), "edges": edges}


def _least_delay(edges: list[dict], src: str) -> dict[str, int]:
    """Fewest delays on a path from src to every node it reaches."""
    d = {src: 0}
    todo = [src]
    while todo:
        u = todo.pop()
        for e in edges:
            if e["from"] == u and d[u] + e["delay"] < d.get(e["to"], math.inf):
                d[e["to"]] = d[u] + e["delay"]
                todo.append(e["to"])
    return d


def factor_label(f) -> str:
    return "" if f == 1 else " (−)" if f == -1 else f" (×{f})"


def _sign(s) -> dict:
    """The factor of a branch without a multiplier: −1 for a subtraction, 2ᵏ for shifted wires."""
    return {"sign": s} if s != 1 else {}


def _kind(n: dict) -> str | None:
    op = n.get("op")
    return op if op in OPS else None


def stages(t_mult: float, t_add: float, pipelined: bool) -> tuple[dict, float]:
    """Pipeline depth P per unit kind and the clock: pipelined units (the book's example: P_M = 2, P_A = 1, clock 1 u.t.)
    have ⌈T⌉ stages at a 1 u.t. clock; unpipelined units take one clock of max(T_M, T_A) (P = 1)."""
    if pipelined:
        return {"mult": max(1, math.ceil(t_mult)), "add": max(1, math.ceil(t_add))}, 1.0
    return {"mult": 1, "add": 1}, float(max(t_mult, t_add))


def auto_sets(dfg: dict, N: int) -> dict:
    """A simple folding-set assignment: operations of one kind in ASAP order, filled N per unit (positions 0 … N−1)."""
    nodes = {n["id"]: n for n in dfg["nodes"]}
    zero = defaultdict(list)
    for e in dfg["edges"]:
        if e["delay"] == 0:
            zero[e["to"]].append(e["from"])
    asap: dict[str, float] = {}

    def t(v, seen=()):
        if v in asap:
            return asap[v]
        if v in seen:
            return 0.0
        asap[v] = max([t(u, seen + (v,)) + float(nodes[u].get("time", 0)) for u in zero[v]] or [0.0])
        return asap[v]
    for v in nodes:
        t(v)
    sets = {}
    for k in OPS:
        ops = sorted([v for v, n in nodes.items() if _kind(n) == k], key=lambda v: (asap[v], v))
        for i, v in enumerate(ops):
            sets[v] = [f"{'M' if k == 'mult' else 'A'}{i // N}", i % N]
    return sets


def _sets_feasible(dfg: dict, sets: dict, N: int, P: dict) -> int | None:
    """Registers Σ D_F after retiming for folding if these folding sets are realizable (no negative cycle in
    r(U) − r(V) ≤ ⌊D_F/N⌋, r(input) = 0 reachable), else None. Used to pick automatic folding sets."""
    kind = {n["id"]: _kind(n) for n in dfg["nodes"]}
    ins = [n["id"] for n in dfg["nodes"] if n.get("op") == "input"]

    def DF(e):
        u, v = e["from"], e["to"]
        return N * e["delay"] - (P[kind[u]] if u in sets else 0) + (sets[v][1] if v in sets else 0) - (sets[u][1] if u in sets else 0)
    sol = _bellman_ford([n["id"] for n in dfg["nodes"]], [(e["from"], e["to"], DF(e) // N) for e in dfg["edges"]])
    if sol is None:
        return None
    base = sol[ins[0]] if ins else 0
    if any(sol[v] != base for v in ins):
        return None
    return sum(N * (e["delay"] + sol[e["to"]] - sol[e["from"]]) - (P[kind[e["from"]]] if e["from"] in sets else 0)
               + (sets[e["to"]][1] if e["to"] in sets else 0) - (sets[e["from"]][1] if e["from"] in sets else 0) for e in dfg["edges"])


def loop_sets(dfg: dict, N: int, P: dict, tries: int = 400) -> dict | None:
    """Folding sets for a recursive DFG (IIR), where the ASAP order of auto_sets can put a loop's consumer before its
    producer and make the folding infeasible even though N is large enough. Same units as auto_sets (⌈ops/N⌉ per
    kind); first a list schedule in clock cycles (operation starts after its zero-delay predecessors finish, P_U
    cycles), then seeded random slot assignments; returns the feasible one with the fewest registers, or None."""
    import random
    nodes = {n["id"]: n for n in dfg["nodes"]}
    zero = defaultdict(list)
    for e in dfg["edges"]:
        if e["delay"] == 0:
            zero[e["to"]].append(e["from"])
    t0: dict[str, int] = {}

    def t(v, seen=()):
        if v in t0:
            return t0[v]
        if v in seen:
            return 0
        t0[v] = max([t(u, seen + (v,)) + (P[_kind(nodes[u])] if _kind(nodes[u]) else 0) for u in zero[v]] or [0])
        return t0[v]
    byk = {k: sorted([v for v, n in nodes.items() if _kind(n) == k], key=lambda v: (t(v), v)) for k in OPS}
    slots = {k: [(f"{'M' if k == 'mult' else 'A'}{h}", o) for h in range(-(-len(byk[k]) // N)) for o in range(N)] for k in OPS}
    cands = []
    ls = {}
    for k in OPS:   # list schedule: earliest free slot (mod N) at or after the operation's ASAP cycle
        used = set()
        for v in byk[k]:
            for c in range(t(v), t(v) + N):
                free = [s for s in slots[k] if s[1] == c % N and s not in used]
                if free:
                    used.add(free[0]); ls[v] = list(free[0]); break
    cands.append(ls)
    rnd = random.Random(0)
    for _ in range(tries):
        c = {}
        for k in OPS:
            for v, sl in zip(byk[k], rnd.sample(slots[k], len(byk[k]))):
                c[v] = list(sl)
        cands.append(c)
    best = None
    for c in cands:
        if len(c) != sum(len(x) for x in byk.values()):
            continue
        cost = _sets_feasible(dfg, c, N, P)
        if cost is not None and (best is None or cost < best[0]):
            best = (cost, c)
    return best[1] if best else None


def _bellman_ford(nodes: list[str], cons: list[tuple[str, str, int]]) -> dict | None:
    """Solve r(a) − r(b) ≤ c for all (a, b, c): constraint-graph edge b → a with weight c, shortest paths from a
    virtual source (§4.3). None if there is a negative cycle."""
    dist = {v: 0 for v in nodes}
    for _ in range(len(nodes) + 1):
        changed = False
        for a, b, c in cons:
            if dist[b] + c < dist[a]:
                dist[a] = dist[b] + c
                changed = True
        if not changed:
            return dist
    return None


def circular_chart(lifetimes, N: int) -> list[int]:
    """Circular lifetime chart (Fig. 6.9, DSP.Fold.liveAt): live variables in each time partition j < N, counting cycles
    T_in + 1 … T_out of every lifetime modulo N. Its maximum is the minimum register count (DSP.Life.min_registers_eq_maxLive)."""
    return [sum(sum(1 for t in range(a + 1, b + 1) if t % N == j) for a, b in lifetimes) for j in range(N)]


def plan(graph: dict, N: int, sets: dict | None = None, pipelined: bool = True, t_mult: float = 2.0,
         t_add: float = 1.0) -> dict:
    """Check a folding and compute everything for the folded architecture (without building it)."""
    N = int(N)
    dfg = op_dfg(graph, t_mult, t_add)
    nodes = {n["id"]: n for n in dfg["nodes"]}
    P, clock = stages(t_mult, t_add, pipelined)
    checks = []
    checks.append({"id": "N_positive", "ok": N >= 1, "detail": f"folding factor N = {N}"})
    if N < 1:
        return {"checks": checks, "valid": False}
    auto = not sets
    if auto:
        sets = auto_sets(dfg, N)
        # ASAP sets that break a loop (IIR): try loop-aware sets before giving up (a no-op for feed-forward graphs)
        if N >= 1 and _sets_feasible(dfg, sets, N, P) is None:
            sets = loop_sets(dfg, N, P) or sets
    sets = {str(k): [str(v[0]), int(v[1])] for k, v in sets.items()}
    ops = [v for v, n in nodes.items() if _kind(n)]
    missing = [v for v in ops if v not in sets]
    checks.append({"id": "all_assigned", "ok": not missing, "detail": "every operation is in a folding set" + (f"; missing {missing[:6]}" if missing else "")})
    wrong = [v for v in ops if v in sets and sets[v][0][:1] != ("M" if _kind(nodes[v]) == "mult" else "A")]
    checks.append({"id": "unit_kinds", "ok": not wrong, "detail": "multiplications on multipliers (M…), additions on adders (A…)" + (f"; wrong: {wrong[:6]}" if wrong else "")})
    out_range = [v for v in ops if v in sets and not 0 <= sets[v][1] < N]
    checks.append({"id": "orders", "ok": not out_range, "detail": f"folding orders 0 … N−1 = {N - 1}" + (f"; out of range: {out_range[:6]}" if out_range else "")})
    slot = defaultdict(list)
    for v in ops:
        if v in sets:
            slot[tuple(sets[v])].append(v)
    clash = [f"{h}|{u}: {', '.join(vs)}" for (h, u), vs in slot.items() if len(vs) > 1]
    checks.append({"id": "no_conflict", "ok": not clash, "detail": "one operation per unit and time partition (Fold.Folding.Valid)" + (f"; clashes {clash[:4]}" if clash else "")})
    if not all(c["ok"] for c in checks):
        return {"checks": checks, "valid": False, "sets": sets}

    def unit(v):
        return sets[v][0] if v in sets else ("IN" if nodes[v].get("op") == "input" else "OUT")

    def order(v):
        return sets[v][1] if v in sets else 0

    def Pof(v):
        return P[_kind(nodes[v])] if v in sets else 0

    def DF(e, w=None):
        return N * (e["delay"] if w is None else w) - Pof(e["from"]) + order(e["to"]) - order(e["from"])

    table = [{"from": e["from"], "to": e["to"], "w": e["delay"], "DF": DF(e), **_sign(e.get("sign", 1))} for e in dfg["edges"]]
    neg = [t for t in table if t["DF"] < 0]
    ins = [v for v, n in nodes.items() if n.get("op") == "input"]
    outs = [v for v, n in nodes.items() if n.get("op") == "output"]
    r = {v: 0 for v in nodes}
    if neg:
        cons = [(e["from"], e["to"], DF(e) // N) for e in dfg["edges"]]   # (6.5): r(U) − r(V) ≤ ⌊D_F/N⌋
        # the terminals of one block stay together: all inputs share one r, all outputs share one latency
        cons += [(q, w, 0) for io in (ins, outs) for a, b in zip(io, io[1:]) for q, w in ((a, b), (b, a))]
        sol = _bellman_ford(list(nodes), cons)
        why = ""
        if sol is None:
            # a loop with W delays and Σ P_U clock cycles of work can only be folded with N·W ≥ Σ P_U (iteration bound
            # in clock cycles, §2.4 and 6.2): N below that bound is infeasible for every choice of folding sets
            tb = G._iteration_bound([{**n, "time": P[_kind(n)] if _kind(n) else 0} for n in dfg["nodes"]], dfg["edges"])["value"]
            nmin = math.ceil(tb - 1e-9) if tb else 0
            why = (f"; a loop needs N ≥ {nmin} (its {tb:g} clock cycles of work per delay, the iteration bound in clocks): no folding sets work"
                   if nmin > N else "; other folding sets (time slots) may work" + ("" if auto else ", or press auto-assign"))
        checks.append({"id": "retiming", "ok": sol is not None,
                       "detail": ("retiming for folding (6.5) solved by Bellman–Ford: " if sol is not None else
                                  "the constraints r(U) − r(V) ≤ ⌊D_F/N⌋ have a negative cycle: these folding sets are infeasible ") +
                                 f"({len(neg)} edge(s) with D_F < 0)" + why})
        if sol is None:
            return {"checks": checks, "valid": False, "sets": sets, "table": table}
        base = sol[ins[0]] if ins else 0
        r = {v: sol[v] - base for v in nodes}
        bad_in = [v for v in ins if r[v] != 0]
        checks.append({"id": "inputs_fixed", "ok": not bad_in, "detail": "r(input) = 0 for every input" + (f"; {bad_in}" if bad_in else "")})
        if bad_in:
            return {"checks": checks, "valid": False, "sets": sets, "table": table}
    else:
        checks.append({"id": "realizable", "ok": True, "detail": "D_F ≥ 0 on every edge, no retiming needed (Fold.Folding.Realizable)"})
    redges = [{**e, "delay": e["delay"] + r[e["to"]] - r[e["from"]]} for e in dfg["edges"]]
    for t, e in zip(table, redges):
        t["w_r"] = e["delay"]
        t["DF_r"] = DF(e)
    assert all(t["DF_r"] >= 0 for t in table)
    lat = max([r[v] for v in outs] or [0])
    # registers: one tapped chain per unit (Fig. 6.4) and the lifetime-analysis minimum (§6.3.1)
    chain = defaultdict(int)
    longest = defaultdict(int)
    for t in table:   # every source: the units, and the input (its samples also wait in registers)
        chain[unit(t["from"])] = max(chain[unit(t["from"])], t["DF_r"])
        longest[t["from"]] = max(longest[t["from"]], t["DF_r"])
    life = {v: (order(v) + Pof(v), order(v) + Pof(v) + longest[v]) for v in ops + ins}
    live = circular_chart(life.values(), N)
    units = sorted({sets[v][0] for v in ops}, key=lambda h: (h[0] != "M", int(h[1:]) if h[1:].isdigit() else 0, h))
    return {"checks": checks, "valid": True, "N": N, "P": P, "clock": clock, "pipelined": pipelined, "sets": sets,
            "r": {v: x for v, x in r.items() if x}, "table": table, "latency": lat, "units": units,
            "unit_registers": sum(chain.values()), "edge_registers": sum(t["DF_r"] for t in table),
            "lifetimes": {v: list(x) for v, x in life.items()}, "live": live, "min_registers": max(live or [0]),
            "dfg": dfg, "retimed_edges": redges}


def fold(graph: dict, N: int, sets: dict | None = None, pipelined: bool = True, t_mult: float = 2.0,
         t_add: float = 1.0) -> dict:
    """The folded architecture as a graph of kind 'folded': hardware units, the folded edges with D_F registers and the
    switch time N·l + v at the input of H_V (Fig. 6.2(b)), plus everything needed to simulate it."""
    p = plan(graph, N, sets, pipelined, t_mult, t_add)
    if not p["valid"]:
        bad = [c["detail"] for c in p["checks"] if not c["ok"]]
        raise FoldError("folding not possible: " + "; ".join(bad))
    dfg, sets, N = p["dfg"], p["sets"], p["N"]
    nodes = {n["id"]: n for n in dfg["nodes"]}

    def unit(v):
        return sets[v][0] if v in sets else v
    ops = {v: {"op": nodes[v]["op"], "unit": sets[v][0], "order": sets[v][1], **({"gain": nodes[v]["gain"]} if "gain" in nodes[v] else {})}
           for v in sets}
    io = {v: nodes[v]["op"] for v in nodes if v not in sets}
    gnodes = [{"id": v, "op": io[v]} for v in io]
    for h in p["units"]:
        mine = sorted([v for v in sets if sets[v][0] == h], key=lambda v: sets[v][1])
        k = "mult" if h.startswith("M") else "add"
        lab = ", ".join((f"{ops[v]['gain']}" if k == "mult" else v) + f"@{sets[v][1]}" for v in mine)
        gnodes.append({"id": h, "op": k, "label": f"{h}: {lab}", "time": t_mult if k == "mult" else t_add, "ops": mine})
    fedges, seen = [], set()
    for t in p["table"]:
        a, b = unit(t["from"]), unit(t["to"])
        sw = (sets[t["to"]][1] if t["to"] in sets else 0)
        key = (a, b, t["DF_r"], sw, t.get("sign", 1))
        if key in seen:
            continue
        seen.add(key)
        fedges.append({"from": a, "to": b, "delay": t["DF_r"], "switch": f"{N}l+{sw}" + factor_label(t.get("sign", 1))})
    return {"kind": "folded", "name": f"folded N = {N}", "N": N, "P": p["P"], "clock": p["clock"], "pipelined": p["pipelined"],
            "nodes": gnodes, "edges": fedges, "ops": ops, "io": io,
            "folded_edges": [{"from": t["from"], "to": t["to"], "w": t["w_r"], "DF": t["DF_r"], **_sign(t.get("sign", 1))} for t in p["table"]],
            "r": p["r"], "latency": p["latency"], "unit_registers": p["unit_registers"], "min_registers": p["min_registers"],
            "lifetimes": p["lifetimes"], "live": p["live"],
            "counts": {"mult_ops": sum(1 for v in ops.values() if v["op"] == "mult"), "add_ops": sum(1 for v in ops.values() if v["op"] == "add")}}


def metrics(fg: dict, unit_ns: float = 1.0, word_bits: int = 16, area_mult=None, area_add=None, area_reg=None) -> dict:
    """Graph metrics of a folded architecture (units, registers, clock, sample period N·clock)."""
    mult_units = sum(1 for n in fg["nodes"] if n["op"] == "mult")
    add_units = sum(1 for n in fg["nodes"] if n["op"] == "add")
    L = max(1, sum(1 for op in fg["io"].values() if op == "input"))   # samples per iteration (a block transform takes several)
    T = fg["N"] * fg["clock"] / L
    thr = 1.0 / (T * unit_ns * 1e-9) if T > 0 else None
    am = G.area_model(word_bits, area_mult, area_add, area_reg)
    c = fg["counts"]
    return {"values": {
        "multipliers": mult_units, "adders": add_units, "macs": c["mult_ops"] / L, "ops_per_sample": (c["mult_ops"] + c["add_ops"]) / L,
        "delays": fg["unit_registers"], "registers": fg["min_registers"], "critical_path": fg["clock"], "iteration_bound": None,
        "parallelism": L, "folding_factor": fg["N"], "clock_period": fg["clock"], "sample_period": T,
        "throughput": thr, "data_rate": thr * word_bits if thr else None,
        "concurrency": round((c["mult_ops"] + c["add_ops"]) / max(1, mult_units + add_units) / fg["N"], 3),
        "area": am["A_M"] * mult_units + am["A_A"] * add_units + am["A_R"] * fg["unit_registers"]},
        "details": {"critical_path_nodes": []},
        "notes": [f"Folded architecture, N = {fg['N']}: each unit does N operations per {'block of ' + str(L) + ' samples' if L > 1 else 'sample'}; clock {fg['clock']:g} u.t., "
                  f"sample period N·clock{f'/{L}' if L > 1 else ''} = {T:g} u.t. Registers: {fg['unit_registers']} as one chain per unit (Fig. 6.4), "
                  f"{fg['min_registers']} after register minimization (lifetime analysis, §6.3)."]}


def simulate(fg: dict, x: list[float], samples: int | None = None) -> list[float]:
    """Run the folded hardware step by step (Fig. 6.2(b)): unit H_U writes its result at N·l + u + P_U onto its output
    bus; edge U → V delivers the bus value D_F steps later, switched into H_V at N·l + v. Returns y(l) at the output;
    with several terminals, iteration l takes x(Ll + j) at input j and gives y(Ll + j) at output j."""
    N, P = fg["N"], fg["P"]
    ops, io = fg["ops"], fg["io"]
    num = lambda v: int(re.search(r"(\d*)$", v).group(1) or 0)   # noqa: E731
    xs, ys = (sorted([v for v, op in io.items() if op == k], key=num) for k in ("input", "output"))
    B = max(1, len(xs))
    L = samples or -(-len(x) // B)
    ins = defaultdict(list)
    for e in fg["folded_edges"]:
        ins[e["to"]].append(e)
    bus: dict[tuple[str, int], float] = {}

    def unit(v):
        return ops[v]["unit"] if v in ops else v

    def read(e, l):
        v = e["to"]
        t = N * l + (ops[v]["order"] if v in ops else 0) - e["DF"]
        return e.get("sign", 1) * bus.get((unit(e["from"]), t), 0.0)
    events = sorted([(ops[v]["order"], v) for v in ops])
    y = []
    for l in range(L):
        for j, v in enumerate(xs):
            bus[(v, N * l)] = x[B * l + j] if B * l + j < len(x) else 0.0
        # every unit fires its nodes at N·l + order; results appear P steps later, after every read of this period
        # that could need them (D_F ≥ 0 keeps reads at or after the write time)
        for _, v in events:
            vals = [read(e, l) for e in ins[v]]
            o = ops[v]
            val = o["gain"] * vals[0] if o["op"] == "mult" else sum(vals)
            key = (o["unit"], N * l + o["order"] + P[o["op"]])
            assert key not in bus, f"bus conflict at {key}"
            bus[key] = val
        for v in ys:
            y.append(sum(read(e, l) for e in ins[v]))
    return y
