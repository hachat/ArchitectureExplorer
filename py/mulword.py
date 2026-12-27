"""The multiplier as a signal-flow graph of whole rows: p = Σ a·b(i)·2ⁱ (Parhi §13.2.1, Horner's rule (13.5); §13.4.1).

With the bits of b as coefficients the product is linear in a, so it has an SFG like an FIR filter: a branch with the gain b3·2³ is
one partial-product row (N AND gates and a shift, which is only wiring), a node with two inputs is one row adder. Every general
tool (transpose, pipeline, retime, unfold, fold) works on it. Forms:
  chain    row after row, the least significant first      a_i = a_{i−1} + b_i·2ⁱ·a          (array multiplier)
  horner   the most significant first, ×2 between the rows  s = 2·s + b_i·a, eq. (13.5)       (shift and add)
  tree     neighbouring rows are added in pairs             ⌈log₂ rows⌉ adders in a path     (row version of a Wallace tree)
Rows: `and` one per bit of b, `booth` one per radix-4 digit d_i = b(2i−1) + b(2i) − 2·b(2i+1).
A row takes time 0: the book counts row additions and leaves the AND gates out (p. 494). `expand` draws the same design in full adders
(multiplier.py). A full adder is not linear, so below the rows there is no SFG, only a data-flow graph.
Lean: Mul.shiftAdd_correct, Mul.horner_correct, Mul.SumTree.multiplies, Mul.booth_correct.
"""
from __future__ import annotations

import graphs
import multiplier as MUL

FORMS = {"chain": "Row after row", "horner": "Horner's rule", "tree": "Tree of row adders"}
TREE_OF = {"chain": "array", "horner": "array", "tree": "wallace"}
OPS = ("reduce", "recode", "expand")
_SUP = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def is_word(graph) -> bool:
    return isinstance(graph, dict) and graph.get("kind") == "sfg" and (graph.get("mult") or {}).get("level") == "word"


def coefficients(N: int, signed: bool, rows: str) -> list[tuple[str, int]]:
    """[(name with sign, exponent of 2)] of the rows, least significant first."""
    if rows == "and":
        return [(("−" if signed and i == N - 1 else "") + f"b{i}", i) for i in range(N)]
    return [(f"d{i}", 2 * i) for i in range(N // 2 + (not signed))]


def digit_bits(i: int, N: int) -> str:
    """The Booth digit d_i in the bits of b, eq. (13.10); bits below 0 and above N − 1 are 0."""
    t = [f"b{k}" for k in (2 * i - 1, 2 * i) if 0 <= k < N]
    return "(" + " + ".join(t) + (f" − 2·b{2 * i + 1}" if 2 * i + 1 < N else "") + ")"


def in_bits(graph: dict) -> dict:
    """Booth digits written out in the bits of b, so that designs with different rows can be compared exactly."""
    m = (graph or {}).get("mult") or {}
    if not is_word(graph) or m.get("rows") != "booth":
        return graph
    import re
    f = lambda g: re.sub(r"d(\d+)", lambda x: digit_bits(int(x.group(1)), m["N"]), g) if isinstance(g, str) else g  # noqa: E731
    return {**graph, "edges": [{**e, "gain": f(e.get("gain", 1))} for e in graph["edges"]]}


def _pow(e: int) -> str:
    return "" if e == 0 else "·2" if e == 1 else "·2" + str(e).translate(_SUP)


def build(N: int = 8, signed: bool = False, rows: str = "and", form: str = "chain") -> dict:
    if N not in MUL.SIZES:
        raise MUL.MulError(f"N must be one of {', '.join(map(str, MUL.SIZES))}")
    if rows not in MUL.ROWS or form not in FORMS:
        raise MUL.MulError(f"rows must be one of {', '.join(MUL.ROWS)} and form one of {', '.join(FORMS)}")
    C, step = coefficients(N, signed, rows), 1 if rows == "and" else 2
    M = len(C)
    row = lambda u, v, g: {"from": u, "to": v, "delay": 0, "gain": g, "multiplier": True, "time": 0}  # noqa: E731
    wire = lambda u, v: {"from": u, "to": v, "delay": 0, "gain": 1}  # noqa: E731
    if form == "tree":
        nodes, edges = [{"id": "x", "op": "input", "stage": 0, "lane": M - 1}], []
        level = []
        for k, (c, e) in enumerate(C):
            nodes.append({"id": f"r{k}", "stage": 1, "lane": 2 * k})
            edges.append(row("x", f"r{k}", c + _pow(e)))
            level.append((f"r{k}", 2 * k))
        s = 1
        while len(level) > 1:
            s += 1
            nxt = []
            for j in range(0, len(level) - 1, 2):
                (u, lu), (v, lv) = level[j], level[j + 1]
                w, lane = f"s{s - 1}_{j // 2}", (lu + lv) / 2
                nodes.append({"id": w, "stage": s, "lane": lane})
                edges += [wire(u, w), wire(v, w)]
                nxt.append((w, lane))
            level = nxt + ([level[-1]] if len(level) % 2 else [])
        nodes.append({"id": "y", "op": "output", "stage": s + 1, "lane": level[0][1]})
        edges.append(wire(level[0][0], "y"))
    else:
        T = range(M)
        nodes = [{"id": "x", "op": "input"}] + [{"id": f"t{k}"} for k in T] + [{"id": f"a{k}"} for k in T] + [{"id": "y", "op": "output"}]
        order = C if form == "chain" else C[::-1]
        shift = {"gain": 2 ** step, "multiplier": False, "shift": step} if form == "horner" else {}
        edges = [wire("x", "t0")] + [wire(f"t{i}", f"t{i + 1}") for i in range(M - 1)]
        edges += [row(f"t{k}", f"a{k}", c + (_pow(e) if form == "chain" else "")) for k, (c, e) in enumerate(order)]
        edges += [{**wire(f"a{i}", f"a{i + 1}"), **shift} for i in range(M - 1)] + [wire(f"a{M - 1}", "y")]
    what = f"{N} × {N} {'signed' if signed else 'unsigned'}, {MUL.ROWS[rows]}, {FORMS[form][0].lower() + FORMS[form][1:] if form != 'horner' else FORMS[form]}"
    return {"kind": "sfg", "name": what, "mult": {"level": "word", "N": N, "signed": bool(signed), "rows": rows, "form": form}, "nodes": nodes, "edges": edges}


# ------------------------------------------------------------------------------------------------------- recognising a design
def weight(graph: dict) -> dict:
    """The exact gain from a to p of a delay-free SFG, as a polynomial in the bits of b."""
    import transfer
    _, nodes, edges = graphs._norm(in_bits(graph))
    into = {n["id"]: [] for n in nodes}
    for e in edges:
        into[e["to"]].append(e)
    val = {n["id"]: transfer.ONE for n in nodes if n.get("op") == "input"}

    def go(v, path=()):
        if v in path:
            raise MUL.MulError("the graph has a loop")
        if v not in val:
            s = {}
            for e in into[v]:
                s = transfer._add(s, transfer._mul(go(e["from"], (*path, v)), transfer.gain(e["gain"], None), None))
            val[v] = s
        return val[v]
    return go(next(n["id"] for n in nodes if n.get("op") == "output"))


def _ready(graph: dict) -> list[dict]:
    c = [{"id": "row_level", "ok": is_word(graph), "detail": "a multiplier drawn as a signal-flow graph of rows"}]
    if not c[0]["ok"]:
        return c
    _, nodes, edges = graphs._norm(graph)
    regs = sum(e["delay"] for e in edges)
    c.append({"id": "no_registers", "ok": not regs, "detail": "no registers inside yet" if not regs else f"{regs} registers inside: rebuild the rows before pipelining"})
    one = sum(n.get("op") == "input" for n in nodes) == 1 and sum(n.get("op") == "output" for n in nodes) == 1
    c.append({"id": "one_copy", "ok": one, "detail": "one input a and one output p" if one else "several copies: rebuild the rows before unfolding"})
    if regs or not one:
        return c
    m = graph["mult"]
    try:
        ok = weight(graph) == weight(build(m["N"], bool(m.get("signed")), "and"))
    except (KeyError, ValueError) as e:
        return [*c, {"id": "is_product", "ok": False, "detail": str(e)}]
    return [*c, {"id": "is_product", "ok": ok, "detail": "the exact weight from a to p is " + ("Σ b(i)·2ⁱ, so p = a·b" if ok else "not Σ b(i)·2ⁱ")}]


def apply(op: str, graph: dict, params: dict) -> dict:
    m = graph["mult"]
    N, signed, rows, form = m["N"], bool(m.get("signed")), m["rows"], m["form"]
    if op == "reduce":
        f = str(params.get("form") or form)
        if f not in FORMS:
            raise MUL.MulError(f"form must be one of {', '.join(FORMS)} (array, wallace and dadda need the design in full adders: op expand)")
        return build(N, signed, rows, f)
    if op == "recode":
        return build(N, signed, str(params.get("rows") or "booth"), form)
    if op == "expand":
        tree = str(params.get("tree") or TREE_OF[form])
        if tree not in MUL.TREES:
            raise MUL.MulError(f"tree must be one of {', '.join(MUL.TREES)}")
        return MUL.to_graph(*MUL.design(N, signed, rows, tree, str(params.get("adder") or "fast")))
    raise MUL.MulError("exchanging single wires needs the design in full adders (op expand)")


def checks(op: str, graph: dict, params: dict) -> list[dict]:
    if op == "rewire":
        return [{"id": "bit_level", "ok": False, "detail": "wires are single bits; this design is drawn in whole rows"}]
    c = _ready(graph)
    if not all(x["ok"] for x in c):
        return c
    try:
        g = apply(op, graph, params)
    except MUL.MulError as e:
        return [*c, {"id": {"reduce": "tree", "recode": "rows", "expand": "tree"}[op], "ok": False, "detail": str(e)}]
    if op == "expand":
        r = MUL.run(g)
        return [*c, {"id": "simulated", "ok": r["ok"], "detail": f"every row becomes its dots and every row adder its full adders; product compared with a·b on {'all ' if r['all'] else ''}{r['pairs']} input pairs"}]
    ok = weight(g) == weight(graph)
    return [*c, {"id": "same_weight", "ok": ok, "detail": "the new graph has the same exact weight from a to p" if ok else "the weight from a to p would change"}]


def options(graph: dict) -> list[tuple[str, dict, str]]:
    if not is_word(graph) or not all(x["ok"] for x in _ready(graph)):
        return []
    m = graph["mult"]
    out = [("reduce", {"form": f}, n) for f, n in FORMS.items() if f != m["form"]]
    out += [("recode", {"rows": r}, n) for r, n in MUL.ROWS.items() if r != m["rows"]]
    return out + [("expand", {"tree": t}, n) for t, n in MUL.TREES.items()]


def table(N: int, signed: bool) -> list[dict]:
    """What each form costs, for the Design pane."""
    out = []
    for rows in MUL.ROWS:
        for form in FORMS:
            v = graphs.analyze(build(N, signed, rows, form), 0, 1)["values"]
            out.append({"rows": rows, "form": form, "name": f"{FORMS[form]}, {MUL.ROWS[rows]}", "row_count": v["multipliers"], "adders": v["adders"], "critical_path": v["critical_path"]})
    return out
