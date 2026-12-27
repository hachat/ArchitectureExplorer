"""Binary multipliers: Wallace, Dadda and array trees, Baugh-Wooley and radix-4 Booth rows (Parhi App. E.3, §13.2).

A multiplier has three parts: the dots (partial-product bits; a bit in column c is worth 2^c), the adder tree that reduces them,
and the final carry-propagate adder. The design graph holds all of it as cells (kind "dfg"):
  input   a, b                 words of N bits, two operands of one sample (field `operand`)
  dots    pp   a(i)·b(j)       (inv: inverted, rule N)
          sel  Booth selector  digit d(i), bit j (inv: inverted sign position)
          neg  Booth sign bit  of digit i (inv: inverted)
          one  constant 1
  adders  fa, ha, wire         3, 2 or 1 used inputs (ports 0, 1, 2) in column `col`; outputs "s" (column col) and "c" (col + 1)
  final   cpa                  carry-propagate adder, `adder` = ripple | fast; its edges carry `col`
  output  p
An edge {from, out, to, port} is one wire. Every wire has one destination, so exchanging two wires of one column (rule W) is
exchanging the destinations of two edges. A wire of column 2N or more would only change p modulo 2^(2N) and is left out.

Lean: lean/DspKb/Multiplier.lean. `inspect` checks that a graph is a valid tree (`Mul.Wiring`: one destination per wire, equal
weights, no loop) on the right dots; then `Mul.conserve` says that it multiplies. `run` also simulates it.
Times are in units of one XOR gate (a common gate model, not from the book): AND ½, half adder 1, full adder 1 from its fast input
(port 2) and 2 from the others, Booth selector 2, Booth sign 1, ripple adder w + 1, fast adder 2⌈log₂ w⌉ + 2.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from math import ceil, log2
import random

import graphs

SIZES = (4, 6, 8, 12, 16)
TREES = {"array": "Carry-save array", "wallace": "Wallace tree", "dadda": "Dadda tree"}
ROWS = {"and": "AND rows", "booth": "Booth rows (radix 4)"}
ADDERS = {"ripple": "ripple-carry", "fast": "fast (tree carry look-ahead)"}
BITOPS = {"pp", "sel", "neg", "one", "fa", "ha", "wire", "cpa"}
CELLS = ("wire", "wire", "ha", "fa")
DOTS = ("pp", "sel", "neg", "one")
TIME = {"pp": 0.5, "sel": 2, "neg": 1, "one": 0, "fa": 1, "ha": 1, "wire": 0}
Z = None                                                        # the constant 0 on an unused adder input


class MulError(graphs.GraphError):
    pass


def is_bitlevel(graph) -> bool:
    return isinstance(graph, dict) and any(n.get("op") in BITOPS for n in graph.get("nodes") or [])


# ---------------------------------------------------------------------------------------------------------------- the dots
def matrix(N: int, signed: bool, rows: str) -> list[dict]:
    """The dots as [{id, op, col, row, …}]: positive weights only (negative dots are inverted by rule N, their constants added up)."""
    if N not in SIZES:
        raise MulError(f"N must be one of {', '.join(map(str, SIZES))}")
    if rows not in ROWS:
        raise MulError(f"rows must be one of {', '.join(ROWS)}")
    top, K, out = 2 * N, 0, []

    def dot(op, col, row, neg=False, **f):
        nonlocal K
        if col < top:
            if neg:
                K -= 1 << col
            out.append({"id": f"{op}{'_'.join(str(f[k]) for k in ('i', 'j') if k in f)}", "op": op, "col": col, "row": row,
                        **f, **({"inv": True} if neg else {})})
    if rows == "and":
        for j in range(N):
            for i in range(N):
                dot("pp", i + j, j, signed and (i == N - 1) != (j == N - 1), i=i, j=j)
    else:
        n = N // 2
        for i in range(n):
            for j in range(N + 1):
                dot("sel", 2 * i + j, i, signed and j == N, i=i, j=j)
            dot("neg", 2 * i, i + 1, False, i=i, j=0)           # the +1 of −m = m̄ + 1; its place in the next row is free
            if not signed:
                dot("neg", 2 * i + N + 1, i, True, i=i, j=1)    # −neg·2^(W+1) of booth_row_unsigned
        if not signed:
            for i in range(N):
                dot("pp", 2 * n + i, n, False, i=i, j=N - 1)    # the lent top bit: a plain AND row
    K %= 1 << top
    used = {(d["row"], d["col"]) for d in out}
    for c in range(top):
        if K >> c & 1:
            r = next(r for r in range(N + 3) if (r, c) not in used)
            used.add((r, c))
            out.append({"id": f"one{c}", "op": "one", "col": c, "row": r})
    return out


class Net:
    """A tree on the dots: ad[k] = [column, [three wires or Z]], outs[column] = wires left for the final adder.
    A wire is (cell id, "s" | "c") for an adder output and (dot id, "") for a dot."""

    def __init__(s, dots):
        s.dots = dots
        s.dcol = {(d["id"], ""): d["col"] for d in dots}
        s.ad: dict = {}
        s.outs = defaultdict(list)
        s.n = 0
        s.now, s.st = 0, {}                                     # stage in which build() places an adder (a Dadda adder may wait although its dots are ready)

    def add(s, col, wires):
        k = f"A{s.n}"
        s.n += 1
        s.ad[k] = [col, list(wires) + [Z] * (3 - len(wires))]
        if s.now:
            s.st[k] = s.now
        return (k, "s"), (k, "c")

    def copy(s):
        t = Net(s.dots)
        t.ad = {k: [c, list(w)] for k, (c, w) in s.ad.items()}
        t.outs = defaultdict(list, {c: list(w) for c, w in s.outs.items()})
        t.n, t.st = s.n, dict(s.st)
        return t

    def col(s, w):
        return s.dcol[w] if w in s.dcol else s.ad[w[0]][0] + (w[1] == "c")

    def order(s):
        """Adders in an order in which each reads only earlier ones; MulError if there is a loop."""
        need = {k: {w[0] for w in ws if w is not Z and w[1]} for k, (_, ws) in s.ad.items()}
        users = defaultdict(list)
        for k, u in need.items():
            for x in u:
                users[x].append(k)
        left = {k: len(u) for k, u in need.items()}
        ready, out = [k for k in s.ad if not left[k]], []
        while ready:
            k = ready.pop()
            out.append(k)
            for u in users[k]:
                left[u] -= 1
                if not left[u]:
                    ready.append(u)
        if len(out) != len(s.ad):
            raise MulError("the adders form a loop")
        return out

    def levels(s):
        """Reduction stage of every adder: after the stages it reads from, and not before its planned stage."""
        lv = {}
        for k in s.order():
            lv[k] = max(s.st.get(k, 1), 1 + max((lv[w[0]] for w in s.ad[k][1] if w is not Z and w[1]), default=0))
        return lv


# ---------------------------------------------------------------------------------------------------------------- the trees
def _finish(net, d):
    net.outs, net.now = defaultdict(list, {c: list(w) for c, w in d.items() if w}), 0
    return net


def _by_col(dots):
    d = defaultdict(list)
    for x in sorted(dots, key=lambda x: (x["col"], x["row"])):
        d[x["col"]].append((x["id"], ""))
    return d


def _rows(dots):
    r = defaultdict(dict)
    for x in dots:
        r[x["row"]][x["col"]] = (x["id"], "")
    return [r[k] for k in sorted(r)]


def _three_rows(net, rows, top):
    """One carry-save step on up to three rows: full adders on 3 dots, half adders on 2, single dots pass."""
    S, C = {}, {}
    for c in range(top):
        q = [r[c] for r in rows if c in r]
        if len(q) == 1:
            S[c] = q[0]
        elif q:
            S[c], C[c + 1] = net.add(c, q)
    return S, C


def build(dots, tree, top):
    """array: one row at a time (Fig. 13.6); wallace: rows in groups of three, as early as possible (Fig. E.5, E.6);
    dadda: only as many adders as the next height 2, 3, 4, 6, 9, 13 … needs (Fig. E.7)."""
    net = Net(dots)
    if tree == "dadda":
        d = _by_col(dots)
        seq = [2]
        while seq[-1] * 3 // 2 < max(map(len, d.values())):
            seq.append(seq[-1] * 3 // 2)
        for T in reversed(seq):
            net.now += 1
            nd = defaultdict(list)
            for c in range(top + 1):
                q = list(d[c])
                while c < top and len(q) + len(nd[c]) > T:
                    s, cy = net.add(c, [q.pop(0) for _ in range(2 if len(q) + len(nd[c]) == T + 1 else 3)])
                    nd[c].append(s)
                    nd[c + 1].append(cy)
                nd[c] += q
            d = nd
        return _finish(net, d)
    if tree not in TREES:
        raise MulError(f"tree must be one of {', '.join(TREES)}")
    rows, over = _rows(dots), defaultdict(list)
    if tree == "array":
        S, C = rows[0], {}
        for r in rows[1:]:
            over[top] += [C.pop(top)] if top in C else []
            net.now += 1
            S, C = _three_rows(net, [S, C, r], top)
        rows = [S, C]
    else:
        while len(rows) > 2:
            g, new = len(rows) // 3 * 3, []
            net.now += 1
            for a in range(0, g, 3):
                for r in _three_rows(net, rows[a:a + 3], top):
                    over[top] += [r.pop(top)] if top in r else []
                    if r:
                        new.append(r)
            rows = new + rows[g:]
    for r in rows:
        for c, w in r.items():
            over[c].append(w)
    return _finish(net, over)


# ---------------------------------------------------------------------------------------------------------------- nets as graphs
def _sources(d, N, signed):
    """Which bits of a and b a dot reads (for the drawing and the JSON; the cell's fields i, j, inv define its function)."""
    i, j = d.get("i"), d.get("j")
    if d["op"] == "pp":
        return [i], [j]
    if d["op"] == "one":
        return [], []
    b = [x for x in (2 * i - 1, 2 * i, 2 * i + 1) if x >= 0]
    if d["op"] == "neg":
        return [], b
    return sorted({min(x, N - 1) if signed else x for x in (j - 1, j) if 0 <= x and (signed or x < N)}), b


def to_graph(net, meta, name="") -> dict:
    N, signed, top = meta["N"], bool(meta["signed"]), 2 * meta["N"]
    nodes = [{"id": "a", "op": "input", "operand": "a", "bits": N}, {"id": "b", "op": "input", "operand": "b", "bits": N}]
    edges = []
    for d in net.dots:
        nodes.append({**d, "time": TIME[d["op"]]})
        for src, bits in zip("ab", _sources(d, N, signed)):
            if bits:
                edges.append({"from": src, "to": d["id"], "bits": bits, "delay": 0})
    lv = net.levels()
    for k, (c, ws) in sorted(net.ad.items(), key=lambda x: (lv[x[0]], x[1][0], int(x[0][1:]))):
        op = CELLS[sum(w is not Z for w in ws)]
        nodes.append({"id": k, "op": op, "col": c, "time": TIME[op], "stage": lv[k]})
        for p, w in enumerate(ws):
            if w is not Z:
                edges.append({"from": w[0], "out": w[1], "to": k, "port": p, "delay": 0, **({"wait": 1} if op == "fa" and p < 2 else {})})
    two = [c for c, w in net.outs.items() if len(w) > 1 and c < top]
    width = max(two) - min(two) + 1 if two else 0
    nodes.append({"id": "cpa", "op": "cpa", "adder": meta["adder"], "width": width, "time": cpa_time(meta["adder"], width)})
    for c in sorted(net.outs):
        for r, w in enumerate(net.outs[c]):
            if c < top:
                edges.append({"from": w[0], "out": w[1], "to": "cpa", "port": r, "col": c, "delay": 0})
    nodes.append({"id": "p", "op": "output", "bits": top})
    edges.append({"from": "cpa", "to": "p", "delay": 0})
    what = f"{N} × {N} {'signed' if signed else 'unsigned'}, {ROWS[meta['rows']]}, {TREES.get(meta['tree'], 'rewired tree')}"
    return {"kind": "dfg", "name": name or what, "mult": dict(meta), "nodes": nodes, "edges": edges}


def cpa_time(adder, width):
    if not width:
        return 0
    return width + 1 if adder == "ripple" else 2 * ceil(log2(width)) + 2 if width > 1 else 2


def from_graph(graph) -> tuple[Net, dict]:
    """Read a graph back. Raises MulError when it is not a multiplier drawn by the rules above (nothing is taken on trust
    from the field `mult` except N, signed, rows, which name the dots that must be there)."""
    if not is_bitlevel(graph):
        raise MulError("this is not a bit-level multiplier (choose the problem Binary multiplier at Design)")
    _, nodes, edges = graphs._norm(graph)
    meta = dict(graph.get("mult") or {})
    N, rows = meta.get("N"), meta.get("rows")
    if N not in SIZES or rows not in ROWS:
        raise MulError("the graph does not say which multiplier it is (field mult: N, signed, rows)")
    if any("copy" in n for n in nodes) or any(e["delay"] for e in edges):
        raise MulError("this design holds registers or several copies; change the tree before pipelining, retiming or unfolding")
    signed, top = bool(meta.get("signed")), 2 * N
    want = {d["id"]: d for d in matrix(N, signed, rows)}
    have = {n["id"]: n for n in nodes if n.get("op") in DOTS}
    keys = ("op", "col", "i", "j", "inv")
    if len({n["id"] for n in nodes}) != len(nodes) or set(want) != set(have) or any(want[k].get(f) != have[k].get(f) for k in want for f in keys):
        raise MulError(f"the dots are not the {ROWS[rows]} of a {'signed' if signed else 'unsigned'} {N} × {N} multiplier")
    other = {n["id"]: n for n in nodes if n["id"] not in want}
    if [other.get(k, {}).get("op") for k in ("a", "b", "cpa", "p")] != ["input", "input", "cpa", "output"]:
        raise MulError("a multiplier has the inputs a and b, one final adder cpa and the output p")
    net, used = Net(list(want.values())), Counter()
    for k, n in other.items():
        if n.get("op") in ("fa", "ha", "wire"):
            if not isinstance(n.get("col"), int) or not (k[:1] == "A" and k[1:].isdigit()):
                raise MulError(f"adder {k} needs a column and an id A0, A1, …")
            net.ad[k] = [n["col"], [Z] * 3]
            net.n = max(net.n, int(k[1:]) + 1)
            if isinstance(n.get("stage"), int):
                net.st[k] = n["stage"]
        elif k not in ("a", "b", "cpa", "p"):
            raise MulError(f"unknown cell {k}")
    for e in edges:
        w, to = (e["from"], e.get("out", "")), e["to"]
        if e["from"] in ("a", "b") and to in want or (e["from"], to) == ("cpa", "p"):
            continue
        if not (w in net.dcol or e["from"] in net.ad and w[1] in ("s", "c")):
            raise MulError(f"wire {e['from']}.{w[1]} does not exist")
        used[w] += 1
        if to in net.ad:
            p = e.get("port")
            if p not in (0, 1, 2) or net.ad[to][1][p] is not Z:
                raise MulError(f"input {p} of {to} is not free")
            net.ad[to][1][p] = w
            c = net.ad[to][0]
        elif to == "cpa":
            c = e.get("col")
            net.outs[c].append(w)
        else:
            raise MulError(f"a wire cannot go to {to}")
        if net.col(w) != c:
            raise MulError(f"wire {w[0]}{'.' + w[1] if w[1] else ''} is worth 2^{net.col(w)} but goes to column {c}: the product would change")
    if any(v > 1 for v in used.values()):
        raise MulError("a wire goes to two places: its bit would be added twice")
    for w in [*net.dcol, *((k, o) for k in net.ad for o in "sc")]:
        if not used[w]:
            if net.col(w) < top:
                raise MulError(f"wire {w[0]}{'.' + w[1] if w[1] else ''} goes nowhere: its bit would be lost")
            net.outs[net.col(w)].append(w)
    net.order()
    meta.setdefault("tree", "rewired")
    meta["signed"], meta["adder"] = signed, other["cpa"].get("adder")
    if meta["adder"] not in ADDERS:
        raise MulError(f"the final adder must be one of {', '.join(ADDERS)}")
    high = max((len(w) for c, w in net.outs.items() if c < top), default=0)
    if high > 2:
        raise MulError(f"the final adder takes two rows, but a column still has {high} dots")
    return net, meta


# ---------------------------------------------------------------------------------------------------------------- simulation
def _dot_value(n, a, b, full, N, signed):
    """The bit of a dot cell; a(i), b(i): masks, one bit per test vector or clock."""
    A = lambda i: 0 if i < 0 else a[min(i, N - 1)] if signed or i < N else 0  # noqa: E731
    B = lambda i: b[i] if 0 <= i < N else 0  # noqa: E731
    op, i, j = n["op"], n.get("i"), n.get("j")
    if op == "one":
        return full
    if op == "pp":
        v = A(i) & B(j)
    else:
        h, m, l = B(2 * i + 1), B(2 * i), B(2 * i - 1)
        neg = h & (full ^ (m & l))
        v = neg if op == "neg" else (((m ^ l) & A(j)) | (((h & ~m & ~l) | (~h & m & l)) & full & A(j - 1))) ^ neg
    return v ^ full if n.get("inv") else v


def _sum_columns(cols, top):
    """Add dots given as {column: [mask, …]}: the product bits as masks."""
    out, carry = [], []
    for c in range(top):
        q, nxt = list(cols.get(c, [])) + carry, []
        while len(q) > 1:
            x, y, z = q.pop(), q.pop(), q.pop() if q else 0
            q.append(x ^ y ^ z)
            nxt.append((x & y) | (x & z) | (y & z))
        out.append(q[0] if q else 0)
        carry = nxt
    return out


def _masks(xs, N):
    return [sum(1 << t for t, x in enumerate(xs) if x >> i & 1) for i in range(N)]


def simulate(graph, a: list[int], b: list[int], copies: int = 1) -> list[int]:
    """Run any graph made from a multiplier (registers and unfolded copies allowed) on a(t), b(t); samples go to the copies in turn."""
    _, nodes, edges = graphs._norm(graph)
    m = graph.get("mult") or next((n["mult"] for n in nodes if "mult" in n), {})
    N, signed = m["N"], bool(m.get("signed"))
    T = len(a) // copies
    full, top = (1 << T) - 1, 2 * N
    into = defaultdict(list)
    for e in edges:
        into[e["to"]].append(e)
    bits = {}                                                   # words as lists of masks (one bit per clock)
    for n in nodes:
        if n.get("op") == "input":
            q = int(n.get("copy", 0))
            xs = (a if n.get("operand") == "a" else b)[q::copies][:T]
            bits[n["id"]] = _masks([x % (1 << N) for x in xs], N)
    val, byid = {}, {n["id"]: n for n in nodes}
    late = lambda x, d: (x << d) & full  # noqa: E731

    def cell(v):
        n, op = byid[v], byid[v]["op"]
        if op in DOTS:
            src = {byid[e["from"]].get("operand"): [late(x, e["delay"]) for x in bits[e["from"]]] for e in into[v]}
            val[v, ""] = _dot_value(n, src.get("a", [0] * N), src.get("b", [0] * N), full, N, signed)
        elif op in ("fa", "ha", "wire"):
            x = [late(val[e["from"], e.get("out", "")], e["delay"]) for e in into[v]] + [0, 0, 0]
            x, y, z = x[:3]
            val[v, "s"], val[v, "c"] = x ^ y ^ z, (x & y) | (x & z) | (y & z)
        elif op == "cpa":
            cols = defaultdict(list)
            for e in into[v]:
                cols[e["col"]].append(late(val[e["from"], e.get("out", "")], e["delay"]))
            bits[v] = _sum_columns(cols, top)
        elif op == "output":
            e = into[v][0]
            bits[v] = [late(x, e["delay"]) for x in bits[e["from"]]]
    left = {n["id"]: len(into[n["id"]]) for n in nodes}
    users = defaultdict(list)
    for e in edges:
        users[e["from"]].append(e["to"])
    ready, seen = [v for v in left if not left[v]], 0
    while ready:
        v = ready.pop()
        seen += 1
        cell(v)
        for u in users[v]:
            left[u] -= 1
            if not left[u]:
                ready.append(u)
    if seen != len(nodes):
        raise MulError("the graph has a loop")
    y = [0] * (T * copies)
    for n in nodes:
        if n.get("op") == "output":
            q = int(n.get("copy", 0))
            for t in range(T):
                y[t * copies + q] = sum((bits[n["id"]][c] >> t & 1) << c for c in range(top))
    return y


def product(x: int, y: int, N: int, signed: bool) -> int:
    f = lambda v: v - (1 << N) if signed and v >> (N - 1) & 1 else v  # noqa: E731
    return f(x) * f(y) % (1 << 2 * N)


def vectors(N: int, count: int = 256) -> tuple[list[int], list[int]]:
    """Every pair for N = 4, otherwise the corner cases and fixed pseudo-random pairs."""
    if N == 4:
        return [x for x in range(16) for _ in range(16)], [y for _ in range(16) for y in range(16)]
    c, rng = [0, 1, (1 << N) - 1, 1 << (N - 1), (1 << (N - 1)) - 1, (1 << N) // 3], random.Random(N)
    pairs = [(x, y) for x in c for y in c]
    pairs += [(rng.randrange(1 << N), rng.randrange(1 << N)) for _ in range(count - len(pairs))]
    return [p[0] for p in pairs], [p[1] for p in pairs]


def run(graph) -> dict:
    """Simulate against direct multiplication: {ok, pairs}."""
    m = graph["mult"]
    a, b = vectors(m["N"])
    y = simulate(graph, a, b)
    bad = [(x, z) for x, z, v in zip(a, b, y) if v != product(x, z, m["N"], bool(m.get("signed")))]
    return {"ok": not bad, "pairs": len(a), "all": m["N"] == 4, "first_wrong": bad[0] if bad else None}


# ---------------------------------------------------------------------------------------------------------------- metrics
def values(graph) -> dict:
    """Cell counts of a bit-level graph, whatever was done to it."""
    c, late = Counter(n.get("op") for n in graph["nodes"]), {}
    out = next((int(n["bits"]) for n in graph["nodes"] if n.get("op") == "output"), 1)
    for e in graph["edges"]:                                    # one-bit registers; a wire read by several cells shares its registers
        d = int(e.get("delay", 0) or 0)
        for b in e.get("bits") or (range(out) if "out" not in e else [0]):
            key = e["from"], e.get("out", ""), b
            late[key] = max(late.get(key, 0), d)
    regs = sum(late.values())
    cp = [n for n in graph["nodes"] if n.get("op") == "cpa"]
    return {"full_adders": c["fa"], "half_adders": c["ha"], "dots": sum(c[k] for k in DOTS), "final_adder_bits": sum(int(n.get("width", 0)) for n in cp),
            "delays": regs, "registers": regs}


def stages(net) -> int:
    return max(net.levels().values(), default=0)


def tree_time(net) -> float:
    """Latest arrival at the final adder (XOR units), the partial products included."""
    t = arrivals(net)
    return max((t[w] for c, ws in net.outs.items() for w in ws), default=0)


def arrivals(net) -> dict:
    t = {(d["id"], ""): TIME[d["op"]] for d in net.dots}
    for k in net.order():
        ws = net.ad[k][1]
        full = sum(w is not Z for w in ws)
        r = max((t[w] + (full == 3 and p < 2) for p, w in enumerate(ws) if w is not Z), default=0) + (full > 1)
        t[k, "s"] = t[k, "c"] = r
    return t


def summary(net, meta) -> dict:
    n = Counter(sum(w is not Z for w in ws) for _, ws in net.ad.values())
    top = 2 * meta["N"]
    two = [c for c, w in net.outs.items() if len(w) > 1 and c < top]
    w = max(two) - min(two) + 1 if two else 0
    tt = tree_time(net)
    return {"full_adders": n[3], "half_adders": n[2], "stages": stages(net), "tree_time": tt, "final_adder_bits": w,
            "critical_path": tt + cpa_time(meta["adder"], w), "dots": len(net.dots), "height": max(Counter(d["col"] for d in net.dots).values())}


# ---------------------------------------------------------------------------------------------------------------- rules W and Z
def _where(net):
    at = {}
    for k, (_, ws) in net.ad.items():
        for p, w in enumerate(ws):
            if w is not Z:
                at[w] = (k, p)
    for c, ws in net.outs.items():
        for p, w in enumerate(ws):
            if w is not Z:
                at[w] = ("out", c, p)
    return at


def _get(net, q):
    return net.outs[q[1]][q[2]] if q[0] == "out" else net.ad[q[0]][1][q[1]]


def _put(net, q, w):
    if q[0] == "out":
        net.outs[q[1]][q[2]] = w
    else:
        net.ad[q[0]][1][q[1]] = w


def wire(x) -> tuple:
    """"A3.s", "pp1_2" or ["A3", "s"] → a wire."""
    if isinstance(x, (list, tuple)):
        return str(x[0]), str(x[1]) if len(x) > 1 else ""
    a, _, o = str(x).partition(".")
    return a, o


def swap(net, x, y) -> None:
    """Rule W: exchange the destinations of two wires of one column; refused when a loop would appear."""
    at = _where(net)
    for w in (x, y):
        if w not in at:
            raise MulError(f"wire {w[0]}{'.' + w[1] if w[1] else ''} is not in this design")
    if x == y:
        raise MulError("choose two different wires")
    if net.col(x) != net.col(y):
        raise MulError(f"the wires have different weights (2^{net.col(x)} and 2^{net.col(y)}): exchanging them would change the product")
    _put(net, at[x], y)
    _put(net, at[y], x)
    try:
        net.order()
    except MulError:
        _put(net, at[x], x)
        _put(net, at[y], y)
        raise MulError("the exchange would make an adder wait for its own result (a loop)") from None


def convert(A: Net, B: Net) -> dict:
    """Turn tree A into tree B on the same dots with rules W and Z only; the constructive proof of Mul.swaps_connect.
    Returns {moves: [{rule, col, …}], idle, swaps}: rule Z+ puts an idle adder on a wire, W moves wires to their new places,
    Z− removes the idle adders. Unused adder inputs hold the constant 0, a wire like any other."""
    if {(d["id"], d["col"]) for d in A.dots} != {(d["id"], d["col"]) for d in B.dots}:
        raise MulError("the two trees add different dots; recode the rows first (rules S and N)")
    A, B, moves, idle = A.copy(), B.copy(), [], [0, 0]
    ca, cb = Counter(c for c, _ in A.ad.values()), Counter(c for c, _ in B.ad.values())
    for c in range(max([*ca, *cb], default=-1) + 1):            # rule Z: the same number of adders in every column of both
        for net, k, side in ((A, cb[c] - ca[c], 0), (B, ca[c] - cb[c], 1)):
            for _ in range(max(0, k)):
                x = net.outs[c][0] if net.outs[c] else Z
                s, cy = net.add(c, [x])
                net.outs[c][:1] = [s]
                net.outs[c + 1].append(cy)
                idle[side] += 1
                if not side:
                    moves.append({"rule": "Z+", "col": c, "adder": s[0], "wire": list(x) if x else None})
    for c in set(A.outs) | set(B.outs):
        for net, o in ((A, B), (B, A)):
            net.outs[c] += [Z] * (len(o.outs[c]) - len(net.outs[c]))
    lvl, name, swaps = B.levels(), {}, 0                        # name: adder of B → the adder of A that plays its part
    tr = lambda w: w if w is Z or not w[1] else (name[w[0]], w[1])  # noqa: E731
    at = _where(A)
    ina, inb = defaultdict(list), defaultdict(list)
    for k in A.ad:
        ina[A.ad[k][0]].append(k)
    for k in sorted(B.ad, key=lambda k: lvl[k]):
        inb[B.ad[k][0]].append(k)

    def exchange(p, x, c, free):
        """Bring wire x (or a 0) to place p; what was there goes to the place x leaves."""
        nonlocal swaps
        q = at[x] if x is not Z else next(q for q in free() if q != p and _get(A, q) is Z)
        old = _get(A, p)
        _put(A, p, x)
        _put(A, q, old)
        mv = []
        for w, to in ((x, p), (old, q)):
            if w is not Z:
                at[w] = to
                mv.append({"wire": list(w), "to": "cpa" if to[0] == "out" else to[0], "port": to[-1]})
        swaps += 1
        moves.append({"rule": "W", "col": c, "wires": mv})
    for c in sorted({*ina, *A.outs}):
        fixed, here = set(), set(ina[c])
        for kb in inb[c]:
            want = [tr(w) for w in B.ad[kb][1]]
            ready = [k for k in ina[c] if k not in fixed and all(w is Z or w[1] != "s" or w[0] not in here or w[0] in fixed for w in A.ad[k][1])]
            same = lambda k: sum((Counter(want) & Counter(A.ad[k][1])).values())  # noqa: E731,B023
            ka = max(ready, key=same)
            rest, goal = list(want), [False] * 3                # the inputs of an adder are interchangeable: keep what is right already
            for p in range(3):
                if A.ad[ka][1][p] in rest:
                    goal[p] = A.ad[ka][1][p]
                    rest.remove(goal[p])
            fixed.add(ka)
            free = lambda: [(k, r) for k in ina[c] if k not in fixed for r in range(3)] + [("out", c, r) for r in range(len(A.outs[c]))]  # noqa: E731,B023
            for p in range(3):
                if goal[p] is False:
                    exchange((ka, p), rest.pop(), c, free)
            name[kb] = ka
        assert Counter(map(tr, B.outs[c])) == Counter(A.outs[c])
    A.order()
    gone = [k for k, (_, ws) in A.ad.items() if sum(w is not Z for w in ws) < 2]
    if gone:
        moves.append({"rule": "Z-", "adders": gone})
    return {"moves": moves, "idle": idle[0] + idle[1], "swaps": swaps, "names": {v: k for k, v in name.items()}, "last": A}


def fastest(net: Net) -> Net:
    """The same adders per column, wired for the earliest arrival: every adder takes the earliest wires that are left, the latest of
    the three on its fast input (the three-greedy method of Oklobdzija et al. and Stelling et al.)."""
    count = defaultdict(Counter)
    for c, ws in net.ad.values():
        count[c][sum(w is not Z for w in ws)] += 1
    if any(k[1] or k[0] for k in count.values()):
        raise MulError("remove the idle adders first")
    best = None
    for first in (True, False):                                 # the half adders before or after the full adders of a column
        new, d = Net(net.dots), _by_col(net.dots)
        t = {(x["id"], ""): TIME[x["op"]] for x in net.dots}
        for c in range(max([*count, *d]) + 2):
            fa, ha = count[c][3], count[c][2]
            for size in ([2] * ha + [3] * fa) if first else ([3] * fa + [2] * ha):
                d[c].sort(key=lambda w: t[w])
                q, d[c] = d[c][:size], d[c][size:]
                s, cy = new.add(c, q)
                t[s] = t[cy] = max(t[w] + (size == 3 and p < 2) for p, w in enumerate(q)) + 1
                d[c].append(s)
                d[c + 1].append(cy)
        _finish(new, d)
        key = (tree_time(new), sum(t[w] for ws in new.outs.values() for w in ws))
        if best is None or key < best[0]:
            best = (key, new)
    return best[1]


def _drop_idle(net, k):
    """Rule Z backwards: an adder with at most one used input is a wire."""
    if k not in net.ad:
        raise MulError(f"{k} is not an adder of this design")
    ws = [w for w in net.ad[k][1] if w is not Z]
    if len(ws) > 1:
        raise MulError(f"{k} adds {len(ws)} wires; only an idle adder can be removed")
    at = _where(net)
    if ws:
        _put(net, at[k, "s"], ws[0])
    else:
        _clear(net, at[k, "s"])
    _clear(net, _where(net)[k, "c"])                            # its carry is the constant 0
    del net.ad[k]


def _clear(net, q):
    if q[0] == "out":
        net.outs[q[1]].pop(q[2])
    else:
        net.ad[q[0]][1][q[1]] = Z


# ---------------------------------------------------------------------------------------------------------------- global operators
def _changed(op: str, graph: dict, params: dict) -> tuple[Net, dict]:
    net, meta = from_graph(graph)
    N, signed = meta["N"], meta["signed"]
    if op == "reduce":
        tree, adder = str(params.get("tree") or meta["tree"]), str(params.get("adder") or meta["adder"])
        if adder not in ADDERS:
            raise MulError(f"the final adder must be one of {', '.join(ADDERS)}")
        if tree not in TREES and tree != meta["tree"]:
            raise MulError(f"tree must be one of {', '.join(TREES)}")
        return (build(net.dots, tree, 2 * N) if tree in TREES else net), {**meta, "tree": tree, "adder": adder}
    if op == "recode":
        rows = str(params.get("rows") or "booth")
        dots = matrix(N, signed, rows)
        tree = meta["tree"] if meta["tree"] in TREES else "dadda"
        return build(dots, tree, 2 * N), {**meta, "rows": rows, "tree": tree}
    if op != "rewire":
        raise MulError(f"unknown multiplier operator {op}")
    if params.get("goal") == "fastest":
        for k in [k for k, (_, ws) in net.ad.items() if sum(w is not Z for w in ws) < 2]:
            _drop_idle(net, k)
        return fastest(net), {**meta, "tree": "rewired"}
    net = net.copy()
    did = 0
    for x in params.get("idle") or []:
        w = wire(x)
        at = _where(net)
        if w not in at:
            raise MulError(f"wire {'.'.join(w)} is not in this design")
        c = net.col(w)
        s, cy = net.add(c, [w])
        _put(net, at[w], s)
        # the carry of an idle adder is 0: it takes a free adder input of the next column, else a free place at the final adder
        q = next(((k, r) for k, (cc, ws) in net.ad.items() if cc == c + 1 for r in range(3) if ws[r] is Z), None)
        if q:
            _put(net, q, cy)
            try:
                net.order()
            except MulError:
                _put(net, q, Z)
                net.outs[c + 1].append(cy)
        else:
            net.outs[c + 1].append(cy)
        did += 1
    for s in params.get("swaps") or []:
        if not isinstance(s, (list, tuple)) or len(s) != 2:
            raise MulError("a swap names two wires, like [\"A3.s\", \"pp1_2\"]")
        swap(net, wire(s[0]), wire(s[1]))
        did += 1
    gone = params.get("remove") or []
    if gone == "all":
        gone = [k for k, (_, ws) in net.ad.items() if sum(w is not Z for w in ws) < 2]
    for k in gone:
        _drop_idle(net, str(k))
        did += 1
    if not did:
        raise MulError("nothing to do: give swaps, idle, remove or goal \"fastest\"")
    high = max(len(w) for c, w in net.outs.items() if c < 2 * N)
    if high > 2:
        raise MulError(f"the final adder takes two rows, but a column would have {high} wires")
    return net, {**meta, "tree": "rewired"}


def apply(op: str, graph: dict, params: dict) -> dict:
    net, meta = _changed(op, graph, params)
    return to_graph(net, meta)


def checks(op: str, graph: dict, params: dict) -> list[dict]:
    out = [{"id": "bit_level", "ok": is_bitlevel(graph), "detail": "a binary multiplier drawn in full adders and half adders"}]
    if not out[0]["ok"]:
        return out
    try:
        net, meta = from_graph(graph)
    except MulError as e:
        return [*out, {"id": "valid_tree", "ok": False, "detail": str(e)}]
    out.append({"id": "valid_tree", "ok": True, "detail": "every wire goes to one place of its own column, no loop, and the dots are those of the product (Mul.Wiring)"})
    try:
        n2, m2 = _changed(op, graph, params)
        g2 = to_graph(n2, m2)
        from_graph(g2)
    except MulError as e:
        return [*out, {"id": {"rewire": "equal_weight", "recode": "rows", "reduce": "tree"}[op], "ok": False, "detail": str(e)}]
    if op == "recode":
        out.append({"id": "same_product", "ok": True, "detail": "the new rows add up to a·b: rules S and N (Mul.booth_multiplies_signed, "
                    "Mul.booth_multiplies_unsigned, Mul.baughWooley_correct); the tree is rebuilt, because it now adds other dots"})
    else:
        k = convert(net, n2)
        out.append({"id": "rules_WZ", "ok": True, "detail": f"reached with {k['swaps']} exchange{'s' if k['swaps'] != 1 else ''} of two equal-weight wires (rule W) and "
                    f"{k['idle']} idle adder{'s' if k['idle'] != 1 else ''} put in or taken out (rule Z)"})
    r = run(g2)
    out.append({"id": "simulated", "ok": r["ok"], "detail": f"product compared with a·b on {'all ' if r['all'] else ''}{r['pairs']} input pairs"
                + ("" if r["ok"] else f"; wrong for {r['first_wrong']}")})
    return out


def startup_check(graph: dict) -> dict | None:
    """Registers start at 0. Cells that turn zeros into a 1 give wrong products until real data arrives (GDFG.retime_comb)."""
    if not any(n.get("inv") or n.get("op") == "one" for n in graph["nodes"]):
        return None
    return {"id": "startup", "ok": True, "detail": "this design has inverters or constant 1s, so the first k products after a reset are not valid; "
            "from then on every product is right, k samples later (GDFG.retime_comb)"}


# ---------------------------------------------------------------------------------------------------------------- views for the UI and MCP
RULES = [
    {"id": "W", "name": "exchange two wires of equal weight", "lean": "Mul.swaps_connect"},
    {"id": "Z", "name": "put in or take out an idle adder", "lean": "Mul.idle_fa"},
    {"id": "S", "name": "string rule: x·2ᵏ = x·2ᵏ⁺¹ − x·2ᵏ", "lean": "Mul.string_rule"},
    {"id": "N", "name": "complement rule: −x = (1 − x) − 1", "lean": "Mul.complement_rule"},
]


def design(N: int = 8, signed: bool = False, rows: str = "and", tree: str = "array", adder: str = "fast") -> tuple[Net, dict]:
    if adder not in ADDERS:
        raise MulError(f"the final adder must be one of {', '.join(ADDERS)}")
    return build(matrix(N, signed, rows), tree, 2 * N), {"N": N, "signed": bool(signed), "rows": rows, "tree": tree, "adder": adder}


def view(N: int = 8, signed: bool = False, rows: str = "and", tree: str = "array", adder: str = "fast",
         a: int | None = None, b: int | None = None) -> dict:
    net, meta = design(N, signed, rows, tree, adder)
    g = to_graph(net, meta)
    table = [{"rows": r, "tree": t, "name": f"{TREES[t]}, {ROWS[r]}", **summary(*design(N, signed, r, t, adder))} for r in ROWS for t in TREES]
    out = {"N": N, "signed": bool(signed), "rows": rows, "tree": tree, "adder": adder, "graph": g, "designs": table, "check": run(g), "rules": RULES,
           "time_unit": "one XOR gate delay; AND ½, half adder 1, full adder 2 (1 from its fast input), Booth selector 2, ripple adder w + 1, fast adder 2⌈log₂ w⌉ + 2",
           "lean": ["Mul.multiplier_correct", "Mul.conserve", "Mul.trees_agree"]
           + (["Mul.booth_multiplies_signed" if signed else "Mul.booth_multiplies_unsigned"] if rows == "booth" else ["Mul.baughWooley_correct"] if signed else []),
           "book": {"wallace": "App. E.3, Fig. E.5, E.6, p. 758-760 [766-768]", "dadda": "App. E.3, Fig. E.7, p. 759-761 [767-769]",
                    "array": "§13.2.1.2, Fig. 13.6, p. 485 [496]", "booth": "§13.2.3, Table 13.1, p. 488 [499]", "signed": "§13.2.2, Fig. 13.8, p. 486 [497]"}}
    import mulword
    out["sfg"] = mulword.build(N, signed, rows, {"array": "chain"}.get(tree, "tree"))
    out["forms"] = mulword.table(N, signed)
    if a is not None and b is not None:
        f = lambda v: v - (1 << 2 * N) if signed and v >> (2 * N - 1) else v  # noqa: E731
        lo, hi = (-(1 << N - 1), (1 << N - 1) - 1) if signed else (0, (1 << N) - 1)
        if not (lo <= a <= hi and lo <= b <= hi):
            raise MulError(f"a and b must be between {lo} and {hi}")
        out.update(a=a, b=b, p=f(simulate(g, [a], [b])[0]))
    return out


def conversion(graph: dict, tree: str = "", target: dict | None = None) -> dict:
    """The rule steps from this design to another tree on the same dots, for playing them on the drawing."""
    net, meta = from_graph(graph)
    if target is not None:
        goal, m2 = from_graph(target)
    else:
        goal, m2 = build(net.dots, tree or "dadda", 2 * meta["N"]), {**meta, "tree": tree or "dadda"}
    k = convert(net, goal)
    return {"from": summary(net, meta), "to": summary(goal, m2), "tree": m2["tree"], "moves": k["moves"], "swaps": k["swaps"], "idle": k["idle"],
            "names": k["names"], "graph": to_graph(goal, m2), "lean": ["Mul.swaps_connect", "Mul.idle_fa", "Mul.conserve"]}


def options(graph: dict) -> list[tuple[str, dict, str]]:
    """The systematic steps for a multiplier: other trees, the other final adder, the fastest wiring, the other rows."""
    try:
        net, meta = from_graph(graph)
    except MulError:
        return []
    out = [("reduce", {"tree": t}, n) for t, n in TREES.items() if t != meta["tree"]]
    out += [("reduce", {"adder": a}, f"final adder: {n}") for a, n in ADDERS.items() if a != meta["adder"]]
    if tree_time(net) > tree_time(fastest(net)) if all(sum(w is not Z for w in ws) > 1 for _, ws in net.ad.values()) else True:
        out.append(("rewire", {"goal": "fastest"}, "the same adders, wired for the shortest delay"))
    return out + [("recode", {"rows": r}, n) for r, n in ROWS.items() if r != meta["rows"]]


def stage_cuts(graph: dict) -> list[tuple[str, dict, str]]:
    """Registers after the partial products, after each reduction stage, and before the final adder (feed-forward cutsets)."""
    _, nodes, edges = graphs._norm(graph)
    byid, into = {n["id"]: n for n in nodes}, defaultdict(list)
    for e in edges:
        into[e["to"]].append(e)
    lv: dict = {}
    for _ in range(len(nodes)):                                 # longest path in stages: dots 0, adders 1, 2, …, final adder last
        moved = False
        for v, n in byid.items():
            if v in lv or any(e["from"] not in lv for e in into[v]):
                continue
            u = max((lv[e["from"]] for e in into[v]), default=-1)
            lv[v] = -1 if n.get("op") == "input" else 0 if n.get("op") in DOTS else max(u + 1, int(n.get("stage", 0)))
            moved = True
        if not moved:
            break
    if len(lv) != len(byid):
        return []
    last = max(lv[v] for v in lv if byid[v].get("op") in ("cpa", *DOTS))
    out = []
    for s in range(last):
        S = {v for v in lv if lv[v] <= s}
        for v in list(S):                                       # a constant 1 needs no register: keep it on the side of its reader
            if byid[v].get("op") == "one" and all(e["to"] not in S for e in edges if e["from"] == v):
                S.discard(v)
        cut = sorted({(e["from"], e["to"]) for e in edges if e["from"] in S and e["to"] not in S})
        name = "the partial products" if not s else "the last stage, before the final adder" if s == last - 1 else f"stage {s}"
        if cut:
            out.append(("pipeline", {"edges": [list(c) for c in cut], "k": 1}, f"registers after {name}"))
    return out
