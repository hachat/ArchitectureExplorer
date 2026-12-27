"""Catalogue transformations as tools (the ready-made options in every Explorer tool; MCP list_moves / apply_moves).

Every entry of transformations.json carries a `tool` record that says how it is executed:
  kind "graph"       acts on a design graph. moves(graph, id) lists every systematic way the rule fits the design; each move is
                     a list of steps {op, params} for rules.apply_global, so it is checked against the Lean preconditions.
  kind "calculation" computes tables or an array from numbers (`api`, `fields`); it does not take a design graph.
  kind "none"        proved in Lean, but no program executes it yet (`reason`).
A person picks one move by hand; a design space search takes all of them (moves without an id) and applies them the same way.
"""
from __future__ import annotations

import json

import graphs
import retiming
import rules

MAX_NODES = 600
MAX_RETIME = 24


class XformError(ValueError):
    pass


def catalogue() -> dict:
    return {t["id"]: t for t in json.loads(rules.CATALOG.read_text())["transformations"]}


NAMES = {"pipeline": "pipeline cut", "split": "fine-grain", "lookahead": "look-ahead", "fastfir": "fast FIR", "fastconv": "fast FIR from", "archmap": "map", "expand": "full adders"}


def _one(op: str, params: dict, label: str) -> tuple[str, list[dict]]:
    """One option with one step; the step's own label names it in a recipe."""
    return label, [{"op": op, "params": params, "label": f"{NAMES.get(op, op)}: {label}"}]


def _mults(graph: dict) -> list[list[str]]:
    _, _, edges = graphs._norm(graph)
    return [[e["from"], e["to"]] for e in edges if graphs._is_mult_edge(e)]


def _critical(graph: dict, tm: float, ta: float) -> list[list[str]]:
    """Multipliers on the critical path: the only ones that must be split to shorten it."""
    d = graphs.to_dfg(graph, tm, ta)
    path = set(graphs._critical_path(d["nodes"], d["edges"])[1])
    return [e for e in _mults(graph) if f"×({e[0]}→{e[1]})" in path]


def _transpose(g, tm, ta):
    yield _one("transpose", {}, "reverse the whole graph")


def _cuts(g, tm, ta):
    import multiplier
    cuts = rules.arrival_cuts(g, tm, ta)
    for op, params, label in cuts:
        yield _one(op, params, label)
    if multiplier.is_bitlevel(g) and len(cuts) > 1:
        yield f"registers after every stage ({len(cuts)} cuts)", [{"op": op, "params": p, "label": x} for op, p, x in cuts]


def _split(g, tm, ta):
    import mulword
    m = [] if mulword.is_word(g) else _mults(g)        # a row of AND gates has nothing to split
    crit = _critical(g, tm, ta)
    for share, name in ((0.5, "½ + ½"), (0.25, "¼ + ¾"), (0.75, "¾ + ¼")):
        if m:
            yield _one("split", {"edges": m, "m1": share * tm}, f"every multiplier, {name} of its time")
    if crit and len(crit) < len(m):
        yield _one("split", {"edges": crit, "m1": tm / 2}, f"only the {len(crit)} on the critical path, ½ + ½")


def _finegrain(g, tm, ta):
    for label, steps in _split(g, tm, ta):
        r = rules.apply_global("split", g, steps[0]["params"], False, tm, ta)
        if not r.get("graph"):
            yield label, steps
            continue
        cut = [[e["from"], e["to"]] for e in r["graph"]["edges"] if e.get("stage") == 1 and not e.get("delay")]
        yield f"split {label}, then registers between the stages", steps + [{"op": "pipeline", "params": {"edges": cut, "k": 1}, "label": "pipeline cut between the multiplier stages"}]
        for _, more in _shortest(r["graph"], tm, ta, (1,)):       # the only way inside a feedback loop, where no cut is allowed
            yield f"split {label}, then retimed", [*steps, *more]


def _shortest(g, tm, ta, latencies=(0, 1, 2)):
    """Retiming for the shortest clock (§4.4.2), once per allowed latency as long as it still gets faster."""
    now = graphs.analyze(g, tm, ta)["values"].get("critical_path") or 0
    for k in latencies:
        s = retiming.shortest_clock(g, tm, ta, k)
        if s and s[1] and s[0] < now - 1e-9:
            now = s[0]
            yield _one("retime", {"r": s[1]}, "shortest clock, " + ("same latency" if not k else f"output {k} sample{'s' if k > 1 else ''} later"))


def _retime(g, tm, ta):
    yield from _shortest(g, tm, ta)
    _, nodes, edges = graphs._norm(g)
    n = 0
    for v in nodes:
        if v.get("op") in ("input", "output"):
            continue
        i, o = [e for e in edges if e["to"] == v["id"]], [e for e in edges if e["from"] == v["id"]]
        for r, src, txt in ((1, o, "outputs to its inputs"), (-1, i, "inputs to its outputs")):
            if i and o and all(e["delay"] >= 1 for e in src) and n < MAX_RETIME:
                n += 1
                yield _one("retime", {"r": {v["id"]: r}}, f"move one register of {v['id']} from its {txt}")


def _unfold(g, tm, ta):
    for J in (2, 3, 4):
        yield _one("unfold", {"J": J}, f"{J} copies (J = {J})")


def _parallel(g, tm, ta):
    for L in (2, 3, 4):
        yield _one("parallel", {"ffa": f"plain{L}"}, f"{L} samples per clock")


def _fastfir(g, tm, ta):
    for f, n in (("2", "2-parallel, sub-filter H₀ + H₁"), ("2d", "2-parallel, sub-filter H₀ − H₁"), ("3", "3-parallel")):
        yield _one("fastfir", {"ffa": f}, n)
        yield _one("fastfir", {"ffa": f, "transposed": True}, n + ", transposed")


def _lookahead(g, tm, ta, values=None):
    import lookahead
    for params, label in lookahead.options(g, values):
        yield _one("lookahead", params, label)
        r = rules.apply_global("lookahead", g, params, False, tm, ta)
        for _, steps in _shortest(r["graph"], tm, ta, (1,)) if r.get("graph") else ():      # use the new loop registers at once
            yield f"{label}, then retimed", [{"op": "lookahead", "params": params, "label": f"look-ahead: {label}"}, *steps]


def _fold(g, tm, ta):
    m = len(_mults(g))
    for N in sorted({2, 3, 4, m} - {0, 1}):
        yield _one("fold", {"N": N}, f"{N} operations share a unit (N = {N})")


def _systolic(g, tm, ta):
    for d, n in (("B1", "B1: broadcast inputs"), ("F", "F: results fan in"), ("W2", "W2: inputs and results move the same way"), ("dualW2", "dual W2")):
        yield _one("systolic", {"design": d}, f"design {n}")


def _archmap(g, tm, ta):
    import dct
    blocks = dct.find_blocks(g)
    if len(blocks) > 1:
        yield _one("archmap", {"rule": "three_mult"}, f"4 → 3 multipliers in all {len(blocks)} blocks")
    for b in blocks[:12]:
        yield _one("archmap", {"rule": "three_mult", "blocks": [b["id"]]}, f"4 → 3 multipliers in the block {b['u']}, {b['v']} → {b['p']}, {b['q']}")
    who = dct.identify(g)
    if who["ok"]:
        for e in dct.entries(who["N"]):
            yield _one("archmap", {"rule": "structure", "structure": e["structure"]}, f"rebuild as: {e['name']}")


def _fastconv(*choices):
    def f(g, tm, ta):
        for params, label in choices:
            yield _one("fastconv", params, label)
    return f


def _multiplier(*ops):
    def f(g, tm, ta):
        import multiplier
        import mulword
        for op, params, label in multiplier.options(g) if multiplier.is_bitlevel(g) else mulword.options(g):
            if op in ops:
                yield _one(op, params, label)
    return f


GENERATORS = {
    "bit_level": _multiplier("expand"), "tree_reduce": _multiplier("reduce"), "wire_swap": _multiplier("rewire"), "booth_recode": _multiplier("recode"),
    "transpose": _transpose, "pipeline": _cuts, "nodesplit": _split, "finegrain": _finegrain, "retime": _retime, "unfold": _unfold,
    "parallel": _parallel, "lookahead": _lookahead, "fastfir": _fastfir, "fold": _fold, "systolic": _systolic, "archmap": _archmap,
    "mod_cook_toom": _fastconv(({"method": "modified_cook_toom", "L": 2}, "2 × 2 block"), ({"instance": "ex823"}, "Example 8.2.3 (2 × 2)")),
    "iterated_conv": _fastconv(({"method": "iterated", "L": 4, "block": 2}, "4 × 4 from 2 × 2 blocks"), ({"instance": "ex841"}, "Example 8.4.1 (4 × 4)")),
}


def apply_moves(graph: dict, steps: list[dict], t_mult: float = 2.0, t_add: float = 1.0) -> dict:
    """Apply steps [{op, params}] one after the other, each with its checks; stops at the first one that does not fit."""
    if not isinstance(steps, list) or not steps:
        raise XformError("steps must be a list of {op, params}")
    if any(not isinstance(s, dict) or "op" not in s for s in steps):
        raise XformError("every step needs an op")
    done, g = [], graph
    for s in steps[:64]:
        r = rules.apply_global(str(s.get("op")), g, s.get("params") or {}, False, t_mult, t_add)
        g2 = r.pop("graph", None)
        r.pop("metrics", None)
        done.append({**r, "params": s.get("params") or {}})
        if not r.get("valid") or g2 is None:
            return {"valid": False, "steps": done, "error": r.get("error")}
        g = g2
    return {"valid": True, "steps": done, "graph": g, "before": graphs.analyze(graph, t_mult, t_add)["values"],
            "after": graphs.analyze(g, t_mult, t_add)["values"]}


def moves(graph: dict, transformation: str = "", t_mult: float = 2.0, t_add: float = 1.0, values: dict | None = None) -> dict:
    """Every systematic way `transformation` (or, if empty, any executable transformation) fits the design.
    values {a1: 0.5, …} lets look-ahead check stability for these coefficients."""
    cat = catalogue()
    if transformation and transformation not in cat:
        raise XformError(f"unknown transformation {transformation!r}")
    if transformation and transformation not in GENERATORS:
        t = cat[transformation]["tool"]
        raise XformError(t.get("reason") or f"{cat[transformation]['name']} does not act on a design graph; use {t.get('api')}")
    if graph.get("kind") == "folded":
        raise XformError("a folded design is final here; go back to the design before folding")
    out = []
    for x in [transformation] if transformation else GENERATORS:
        for label, steps in GENERATORS[x](graph, t_mult, t_add, **({"values": values} if x == "lookahead" else {})):
            r = apply_moves(graph, steps, t_mult, t_add)
            last, g2 = r["steps"][-1], r.get("graph")
            ok = r["valid"] and len(g2["nodes"]) <= MAX_NODES
            bad = [c["detail"] for s in r["steps"] for c in s.get("checks", []) if not c["ok"]]
            out.append({"transformation": x, "label": label, "steps": steps, "valid": ok, "safe": ok and all(s.get("safe") for s in r["steps"]),
                        "lean": sorted({n for s in r["steps"] for n in s.get("lean", [])}), "relation": last.get("relation"),
                        "why_not": None if ok else (bad[0] if bad else r.get("error") or f"the result has more than {MAX_NODES} nodes"),
                        "after": r.get("after") if ok else None})
    return {"transformation": transformation or None, "before": graphs.analyze(graph, t_mult, t_add)["values"], "moves": out}
