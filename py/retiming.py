"""Retiming for the shortest clock (Parhi §4.4.2, printed p. 105 ff.; Leiserson–Saxe): the search that proposes r(v).

Nothing here needs to be trusted: the r it returns is applied by the global operator `retime`, which checks w_r(e) ≥ 0 and
r(input) = 0 (SFG.retime_iirResponse), and the analyzer measures the new critical path.

A combinational path u ⇝ v that takes longer than the clock c must hold a register after retiming:
r(u) − r(v) ≤ W(u, v) − 1; every edge keeps w_r(e) ≥ 0: r(u) − r(v) ≤ w(e). These are difference constraints (Bellman–Ford).
A multiplier on a branch stays on its side of the branch's registers, as the analyzer counts it.
"""
from __future__ import annotations

import graphs

MAX_SEARCH_NODES = 80


def shortest_clock(graph: dict, t_mult: float = 2.0, t_add: float = 1.0, latency: int = 0) -> tuple[float, dict] | None:
    """(clock, r) with the smallest critical path when the outputs may come `latency` samples later. None: graph too large."""
    _, nodes, edges = graphs._norm(graph)
    ids = [n["id"] for n in nodes]
    if len(ids) > MAX_SEARCH_NODES:
        return None
    time = {n["id"]: float(n.get("time", 0)) for n in graphs.to_dfg(graph, t_mult, t_add)["nodes"]}
    ins = [n["id"] for n in nodes if n.get("op") == "input"]
    outs = [n["id"] for n in nodes if n.get("op") == "output"]
    inf = float("inf")
    head, tail = dict.fromkeys(ids, 0.0), dict.fromkeys(ids, 0.0)
    best: dict = {u: {} for u in ids}        # u → v: (fewest registers W, longest time D among those paths)
    for e in edges:
        u, v = e["from"], e["to"]
        t = 0.0
        if graphs._is_mult_edge(e) or e.get("stage"):
            t = float(e["time"]) if e.get("time") is not None else t_mult if graphs._is_mult_edge(e) else 0.0
        if e.get("wait"):                    # a slow input pin: its time comes after the registers of the edge
            t = float(e["wait"])
            head[v] = max(head[v], t)
        elif t and e.get("delay_first"):
            head[v] = max(head[v], t)
        else:
            tail[u] = max(tail[u], t)
        k = (e["delay"], -(t + time.get(v, 0)))
        if k < best[u].get(v, (inf, 0)):
            best[u][v] = k
    for m in ids:                            # Floyd–Warshall on (W, −D): fewest registers first, then the longest time
        bm = list(best[m].items())
        for u in ids:
            a = best[u].get(m)
            if a is None:
                continue
            bu = best[u]
            for v, b in bm:
                k = (a[0] + b[0], a[1] + b[1])
                if k < bu.get(v, (inf, 0)):
                    bu[v] = k
    paths = [(u, v, k[0], time.get(u, 0) - k[1] + head[u] + tail[v]) for u in ids for v, k in best[u].items()]
    lone = max((time.get(v, 0) + head[v] + tail[v] for v in ids), default=0)
    fixed = [(e["from"], e["to"], e["delay"]) for e in edges]
    for v in ins[1:]:
        fixed += [(v, ins[0], 0), (ins[0], v, 0)]
    for v in outs[1:]:
        fixed += [(v, outs[0], 0), (outs[0], v, 0)]
    if ins and outs:                         # 0 ≤ r(output) − r(input) ≤ latency
        fixed += [(outs[0], ins[0], latency), (ins[0], outs[0], 0)]

    def solve(c: float) -> tuple[dict, list] | None:
        cons = {}
        for a, b, w in fixed + [(u, v, w - 1) for u, v, w, d in paths if d > c + 1e-9]:
            if a == b and w < 0:
                return None
            cons[a, b] = min(w, cons.get((a, b), inf))
        lim = [(a, b, w) for (a, b), w in cons.items() if a != b]
        r = dict.fromkeys(ids, 0)
        for _ in range(len(ids) + 1):
            moved = False
            for a, b, w in lim:              # r(a) ≤ r(b) + w
                if r[b] + w < r[a]:
                    r[a], moved = r[b] + w, True
            if not moved:
                return r, lim
        return None
    cs = sorted({c for c in [lone, *(p[3] for p in paths)] if c >= lone - 1e-9})
    lo, hi, found = 0, len(cs) - 1, None
    while lo <= hi:
        mid = (lo + hi) // 2
        s = solve(cs[mid])
        if s:
            found, hi = (cs[mid], *s), mid - 1
        else:
            lo = mid + 1
    if found is None:
        return None
    c, r, lim = found
    # fewer registers: move single nodes while every constraint still holds
    gain = dict.fromkeys(ids, 0)             # registers added per unit of r(v)
    for e in edges:
        gain[e["to"]] += 1
        gain[e["from"]] -= 1
    up, down = {v: [] for v in ids}, {v: [] for v in ids}
    for a, b, w in lim:
        up[a].append((b, w))
        down[b].append((a, w))
    pin = set(ins) | set(outs)
    for _ in range(50):
        moved = False
        for v in ids:
            if v in pin or not gain[v]:
                continue
            new = min((r[b] + w for b, w in up[v]), default=r[v]) if gain[v] < 0 else max((r[a] - w for a, w in down[v]), default=r[v])
            if new != r[v]:
                r[v], moved = new, True
        if not moved:
            break
    z = r[ins[0]] if ins else 0
    return c, {v: x - z for v, x in r.items() if x != z}
