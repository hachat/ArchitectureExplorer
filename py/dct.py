"""DCT architectures and algorithm–architecture mapping (Parhi §9.3), on signal-flow graphs.

The architectures are Lean values: `lake exe dspkb-rules dct` renders DCT.directOf / evenOddOf / fig914With / fastOf
(lean/DspKb/DCTArch.lean, each proved to compute (9.46)) into static/api/dct.json. This module does not restate them. It

* recognises a graph as a DCT or inverse DCT by its exact transfer matrix (`identify`): gains are elements of
  ℚ[x]/(x^{2N} + 1) with c_i = cos(iπ/2N) = (x^i + x^{−i})/2, so there is no rounding and no tolerance;
* replaces the whole graph by another proved architecture of the same matrix (`structure`; Arch.equiv_of_implements);
* replaces 4-multiplier 2 × 2 blocks by the 3-multiplier form of Fig. 9.13(a) anywhere in any graph (`find_blocks`,
  `map_blocks`; Arch.sym4_eq_sym3, Arch.skew4_eq_skew3, in context by Arch.clocked_replace).
"""
from __future__ import annotations

import json
import math
import re
from collections import defaultdict
from fractions import Fraction as Fr
from pathlib import Path

import graphs

HERE = Path(__file__).resolve().parent
EXPORT = HERE / "static" / "api" / "dct.json"
SIZES = (2, 4, 8, 16)
BOOK = {"dct": {"what": "(9.46) DCT, (9.47) inverse DCT", "printed": 277, "pdf": 291},
        "mapping": {"what": "Fig. 9.13 algorithm-architecture mapping rules", "printed": 281, "pdf": 295},
        "final": {"what": "Fig. 9.14 the 13-multiplier 8-point DCT", "printed": 282, "pdf": 296},
        "fast": {"what": "§9.3.2 fast DCT, decimation in frequency", "printed": 281, "pdf": 295}}
_DATA: dict | None = None


class DCTError(graphs.GraphError):
    pass


def data() -> dict:
    global _DATA
    if _DATA is None:
        _DATA = json.loads(EXPORT.read_text())
    return _DATA


def entries(N: int) -> list[dict]:
    return [e for e in data()["entries"] if e["N"] == N]


def entry(N: int, structure: str) -> dict:
    if N not in SIZES:
        raise DCTError(f"N must be one of {', '.join(map(str, SIZES))} (powers of two), not {N}")
    for e in entries(N):
        if e["structure"] == structure:
            return e
    raise DCTError(f"no structure {structure!r} for N = {N}; known: " + ", ".join(e["structure"] for e in entries(N)))


def architecture(N: int = 8, structure: str = "direct", inverse: bool = False) -> dict:
    return json.loads(json.dumps(entry(N, structure)["idct" if inverse else "dct"]))


# ------------------------------------------------------------------------------- exact cosines: ℚ[x]/(x^{2N} + 1)
def _mono(M: int, e: int, c: Fr) -> dict:
    e %= 2 * M
    return {e: c} if e < M else {e - M: -c}


def _add(a: dict, b: dict, s: int = 1) -> dict:
    out = dict(a)
    for k, v in b.items():
        t = out.get(k, 0) + s * v
        if t:
            out[k] = t
        else:
            out.pop(k, None)
    return out


def _mul(M: int, a: dict, b: dict) -> dict:
    out: dict = {}
    for i, u in a.items():
        for j, v in b.items():
            k, w = i + j, u * v
            if k >= M:
                k, w = k - M, -w
            t = out.get(k, 0) + w
            if t:
                out[k] = t
            else:
                out.pop(k, None)
    return out


def cosine(N: int, i: int) -> dict:
    """c_i = (x^i + x^{−i})/2 with x = exp(iπ/2N), x^{2N} = −1."""
    M = 2 * N
    return _add(_mono(M, i, Fr(1, 2)), _mono(M, -i, Fr(1, 2)))


def _inverse(N: int, a: dict) -> dict:
    """Inverse of q or q·c_i (the only divisors that occur): 1/(x^i + x^{−i}) = x^i/(1 + y), y = x^{2i}, and
    (1 + y)·Σ_{j<m} (−y)^j = 2 when y^m = −1 with m even."""
    M = 2 * N
    if len(a) == 1 and 0 in a:
        return {0: 1 / a[0]}
    for i in range(1, N):
        c = cosine(N, i)
        if set(c) == set(a):
            k = next(iter(c))
            q = a[k] / c[k]
            if {e: q * v for e, v in c.items()} != a:
                continue
            m = 1
            while _mono(M, 2 * i * m, Fr(1)) != {0: Fr(-1)}:
                m += 1
                if m > 4 * M:
                    raise DCTError("not invertible")
            s: dict = {}
            for j in range(m):
                s = _add(s, _mono(M, 2 * i * j, Fr((-1) ** j)))
            inv = _mul(M, _mono(M, i, Fr(1)), {e: v / 2 for e, v in s.items()})      # 1/(x^i + x^{−i})
            return {e: 2 * v / q for e, v in inv.items()}
    raise DCTError("only division by a number or by a multiple of one cosine is supported")


_TOK = re.compile(r"\s*(?:(\d+(?:\.\d+)?)|c(\d+)|([-+*/()]))")


def gain_value(g, N: int) -> dict:
    """Exact value of a branch gain: a number or an expression in c<i> ("c4", "−c5", "(c3 − c5)", "1/(2c3)")."""
    if isinstance(g, (int, float)) and not isinstance(g, bool):
        v = Fr(g)
        return {0: v} if v else {}
    s = str(g).replace("−", "-").replace("·", "*")
    toks, i = [], 0
    while i < len(s.rstrip()):
        m = _TOK.match(s, i)
        if not m:
            raise DCTError(f"the gain {g!r} is not an expression in the cosines c<i>")
        toks.append(("n", Fr(m.group(1))) if m.group(1) else ("c", int(m.group(2))) if m.group(2) else ("o", m.group(3)))
        i = m.end()
    M, pos = 2 * N, 0

    def peek():
        return toks[pos] if pos < len(toks) else (None, None)

    def expr():
        nonlocal pos
        a = term()
        while peek() in (("o", "+"), ("o", "-")):
            op = toks[pos][1]
            pos += 1
            a = _add(a, term(), 1 if op == "+" else -1)
        return a

    def term():
        nonlocal pos
        a = factor()
        while True:
            t = peek()
            if t in (("o", "*"), ("o", "/")):
                pos += 1
                b = factor()
                a = _mul(M, a, b if t[1] == "*" else _inverse(N, b))
            elif t[0] in ("n", "c") or t == ("o", "("):       # 2c3
                a = _mul(M, a, factor())
            else:
                return a

    def factor():
        nonlocal pos
        k, v = peek()
        pos += 1
        if k == "n":
            return {0: v} if v else {}
        if k == "c":
            return cosine(N, v)
        if v == "-":
            return _add({}, factor(), -1)
        if v == "(":
            a = expr()
            if peek() != ("o", ")"):
                raise DCTError(f"unbalanced parentheses in {g!r}")
            pos += 1
            return a
        raise DCTError(f"cannot read the gain {g!r}")

    out = expr()
    if pos != len(toks):
        raise DCTError(f"cannot read the gain {g!r}")
    return out


def _io(nodes: list[dict]) -> tuple[list[str], list[str]]:
    key = lambda v: int(m.group(1)) if (m := re.search(r"(\d+)$", v)) else 0  # noqa: E731
    return (sorted((n["id"] for n in nodes if n.get("op") == "input"), key=key),
            sorted((n["id"] for n in nodes if n.get("op") == "output"), key=key))


def transfer_matrix(graph: dict, N: int) -> list[list[dict]]:
    """Exact matrix (outputs × inputs) of a delay-free SFG."""
    _, nodes, edges = graphs._norm(graph)
    ins, outs = _io(nodes)
    into = defaultdict(list)
    memo: dict = {}
    for e in edges:
        if e["delay"]:
            raise DCTError("the graph has registers; its transfer matrix is not a constant matrix")
        g = str(e["gain"])
        if g not in memo:
            memo[g] = gain_value(e["gain"], N)
        into[e["to"]].append((e["from"], memo[g]))
    row: dict = {v: {i: {0: Fr(1)}} for i, v in enumerate(ins)}
    busy: set = set()

    def go(v):
        if v in row:
            return row[v]
        if v in busy:
            raise DCTError("delay-free loop")
        busy.add(v)
        acc: dict = {}
        for u, g in into[v]:
            for i, a in go(u).items():
                acc[i] = _add(acc.get(i, {}), _mul(2 * N, a, g))
        row[v] = acc
        return acc
    return [[go(o).get(i, {}) for i in range(len(ins))] for o in outs]


def dct_matrix(N: int) -> list[list[dict]]:
    """(9.46): D(k, n) = e(k)·c_{(2n+1)k}, e(0) = c_{N/2} = 1/√2."""
    return [[cosine(N, N // 2) if k == 0 else cosine(N, (2 * n + 1) * k) for n in range(N)] for k in range(N)]


def identify(graph: dict) -> dict:
    """{'ok', 'N', 'inverse', 'detail'}: is the graph exactly an N-point DCT, or a transposed one ((N/2)·inverse DCT)?"""
    try:
        kind, nodes, edges = graphs._norm(graph)
        ins, outs = _io(nodes)
        N = len(ins)
        if kind != "sfg" or N not in SIZES or len(outs) != N:
            return {"ok": False, "detail": f"needs an SFG with N inputs and N outputs, N = {', '.join(map(str, SIZES))}; this one has {N} and {len(outs)}"}
        T, D = transfer_matrix(graph, N), dct_matrix(N)
    except graphs.GraphError as e:
        return {"ok": False, "detail": str(e)}
    if T == D:
        return {"ok": True, "N": N, "inverse": False, "detail": f"its transfer matrix is exactly the {N}-point DCT matrix (9.46)"}
    if T == [list(c) for c in zip(*D)]:
        return {"ok": True, "N": N, "inverse": True, "detail": f"its transfer matrix is exactly the transposed {N}-point DCT matrix (inverse DCT (9.47) without the factor 2/N)"}
    return {"ok": False, "detail": "its transfer matrix is not the DCT matrix (9.46) or its transpose"}


# ------------------------------------------------------------------------------- 3-multiplication blocks, Fig. 9.13(a)
def _linear(g):
    """A gain as a number or a linear combination {atom: coefficient}; anything else is one atom."""
    if isinstance(g, (int, float)) and not isinstance(g, bool):
        return {"": Fr(g)} if g else {}
    s = str(g).replace("−", "-").strip()
    if s.startswith("(") and s.endswith(")") and "(" not in s[1:-1]:
        s = s[1:-1]
    parts = re.findall(r"([+-]?)\s*(?:(\d+)\s*[·*]\s*)?([A-Za-z]\w*|\d+(?:\.\d+)?)\s*", s)
    if "".join(re.sub(r"\s", "", a + (b + "·" if b else "") + c) for a, b, c in parts) != re.sub(r"\s", "", s).replace("*", "·"):
        return {str(g): Fr(1)}
    out: dict = {}
    for sign, k, a in parts:
        c = Fr(-1 if sign == "-" else 1) * (int(k) if k else 1)
        atom, c = ("", c * Fr(a)) if a[0].isdigit() else (a, c)
        out[atom] = out.get(atom, Fr(0)) + c
    return {k: v for k, v in out.items() if v}


def _render(L: dict):
    if not L:
        return 0
    if set(L) == {""}:
        v = L[""]
        return int(v) if v.denominator == 1 else float(v)
    out = []
    for atom, c in L.items():
        mag = "" if abs(c) == 1 and atom else str(abs(c)) + ("·" if atom else "")
        out.append(("− " if c < 0 else "+ ") + mag + atom)
    s = " ".join(out)
    s = s[2:] if s.startswith("+ ") else "−" + s[2:]
    return f"({s})" if len(out) > 1 else s


def _comb(a: dict, b: dict, s: int) -> dict:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fr(0)) + s * v
    return {k: v for k, v in out.items() if v}


def find_blocks(graph: dict) -> list[dict]:
    """Disjoint 2 × 2 blocks with four multipliers and equal or opposite off-diagonal gains:
    p = a·u ± b·v, q = b·u + d·v. Each can be computed with three multiplications."""
    kind, nodes, edges = graphs._norm(graph)
    if kind != "sfg":
        return []
    pair = defaultdict(list)
    for i, e in enumerate(edges):
        pair[(e["from"], e["to"])].append(i)
    ok = lambda i: graphs._is_mult_edge(edges[i]) and not edges[i]["delay"]  # noqa: E731
    into = defaultdict(list)
    for (u, p), l in pair.items():
        if len(l) == 1 and ok(l[0]):
            into[p].append((u, l[0]))
    lin = {i: _linear(edges[i]["gain"]) for l in into.values() for _, i in l}
    ps = [n["id"] for n in nodes if len(into[n["id"]]) >= 2]
    used: set = set()
    out = []
    for x, p in enumerate(ps):
        for q in ps[x + 1:]:
            iq = dict(into[q])
            common = [(u, i, iq[u]) for u, i in into[p] if u in iq and i not in used and iq[u] not in used]
            done = False
            for m in range(len(common)):
                for n in range(len(common)):
                    if m == n:
                        continue
                    (u, up, uq), (v, vp, vq) = common[m], common[n]
                    b, b2 = lin[uq], lin[vp]
                    sign = 1 if b == b2 else -1 if not _comb(b, b2, 1) else 0
                    if sign == 0 or (sign == 1 and m > n):
                        continue
                    used.update((up, uq, vp, vq))
                    out.append({"u": u, "v": v, "p": p, "q": q, "sign": sign, "edges": [up, vp, uq, vq],
                                "gains": [edges[i]["gain"] for i in (up, vp, uq, vq)],
                                "a": _render(lin[up]), "b": _render(b), "d": _render(lin[vq]),
                                "rule": "Arch.sym4_eq_sym3" if sign == 1 else "Arch.skew4_eq_skew3", "id": f"{u},{v}>{p},{q}"})
                    done = True
                    break
                if done:
                    break
    return out


def map_blocks(graph: dict, ids: list[str] | None = None) -> dict:
    """Replace the chosen blocks (default all): p = (a − b)·u + w, q = w + (d ∓ b)·v with w = b·(u ± v)."""
    kind, nodes, edges = graphs._norm(graph)
    blocks = find_blocks(graph)
    known = {b["id"]: b for b in blocks}
    ids = list(known) if not ids else list(ids)
    missing = [i for i in ids if i not in known]
    if missing:
        raise DCTError("not a 4-multiplier block of this design: " + ", ".join(missing))
    if not ids:
        raise DCTError("no 4-multiplier block with equal or opposite off-diagonal gains in this design")
    at = {n["id"]: n for n in nodes}
    names = set(at)
    drop: set = set()
    new_nodes, new_edges = [], []
    hints = all("stage" in n and "lane" in n for n in nodes)
    if hints:       # make room for the two new columns once per input column (the rest of the drawing keeps its shape)
        for s in sorted({max(at[known[i]["u"]]["stage"], at[known[i]["v"]]["stage"]) for i in ids}, reverse=True):
            for n in nodes:
                if n["stage"] > s:
                    n["stage"] += 2
    for i in ids:
        b = known[i]
        a_, b_, d_ = (_linear(b[k]) for k in "abd")
        w = f"w_{b['p']}_{b['q']}"
        while w in names or w + "m" in names:
            w += "'"
        names |= {w, w + "m"}
        pos = [{}, {}]
        if hints:
            s, l = max(at[b["u"]]["stage"], at[b["v"]]["stage"]), (at[b["u"]]["lane"] + at[b["v"]]["lane"]) / 2
            pos = [{"stage": s + 1, "lane": l}, {"stage": s + 2, "lane": l}]
        new_nodes += [{"id": w, **pos[0]}, {"id": w + "m", **pos[1]}]
        drop |= set(b["edges"])
        g1, g3 = _render(_comb(a_, b_, -1)), _render(_comb(d_, b_, -b["sign"]))
        new_edges += [{"from": b["u"], "to": w, "gain": 1, "delay": 0, "multiplier": False},
                      {"from": b["v"], "to": w, "gain": b["sign"], "delay": 0, "multiplier": False},
                      {"from": w, "to": w + "m", "gain": b["b"], "delay": 0, "multiplier": True},
                      {"from": b["u"], "to": b["p"], "gain": g1, "delay": 0, "multiplier": True},
                      {"from": w + "m", "to": b["p"], "gain": 1, "delay": 0, "multiplier": False},
                      {"from": w + "m", "to": b["q"], "gain": 1, "delay": 0, "multiplier": False},
                      {"from": b["v"], "to": b["q"], "gain": g3, "delay": 0, "multiplier": True}]
    # a gain that became 0 is no branch (a = b)
    new_edges = [e for e in new_edges if e["gain"] != 0]
    return {"kind": kind, "name": f"3-multiplier blocks ({graph.get('name') or 'graph'})", "nodes": nodes + new_nodes,
            "edges": [e for i, e in enumerate(edges) if i not in drop] + new_edges}


# ------------------------------------------------------------------------------- the global operator `archmap`
def checks(graph: dict, params: dict) -> list[dict]:
    if params.get("rule", "structure") == "three_mult":
        kind = (graph.get("kind") or "dfg").lower()
        out = [{"id": "sfg", "ok": kind == "sfg", "detail": f"kind is {kind}; the blocks are read from the gains of an SFG"}]
        if kind != "sfg":
            return out
        have = {b["id"] for b in find_blocks(graph)}
        want = [str(i) for i in params.get("blocks") or []]
        missing = [i for i in want if i not in have]
        out.append({"id": "blocks_exist", "ok": bool(have) and not missing,
                    "detail": f"{len(want) or len(have)} block(s) p = a·u ± b·v, q = b·u + d·v with four multipliers and no register inside"
                              + (f"; not found: {missing}" if missing else "")})
        return out
    who = identify(graph)
    out = [{"id": "is_dct", "ok": who["ok"], "detail": who["detail"]}]
    if who["ok"]:
        try:
            e = entry(who["N"], str(params.get("structure", "evenodd")))
            out.append({"id": "structure_exists", "ok": True, "detail": f"{e['name']}, proved for N = {who['N']}: {', '.join(e['lean'])}"})
        except DCTError as err:
            out.append({"id": "structure_exists", "ok": False, "detail": str(err)})
    return out


def apply(graph: dict, params: dict) -> dict:
    if params.get("rule", "structure") == "three_mult":
        return map_blocks(graph, params.get("blocks"))
    who = identify(graph)
    if not who["ok"]:
        raise DCTError(who["detail"])
    return architecture(who["N"], str(params.get("structure", "evenodd")), who["inverse"])


# ------------------------------------------------------------------------------- views for MCP and the web page
def values(x: list[float], inverse: bool = False) -> list[float]:
    """(9.46) or (9.47) in floating point, for any N ≥ 1."""
    N = len(x)
    e = lambda k: math.sqrt(0.5) if k == 0 else 1.0  # noqa: E731
    c = lambda k, n: math.cos((2 * n + 1) * k * math.pi / (2 * N))  # noqa: E731
    if inverse:
        return [2 / N * sum(e(k) * x[k] * c(k, n) for k in range(N)) for n in range(N)]
    return [e(k) * sum(x[n] * c(k, n) for n in range(N)) for k in range(N)]


def view(N: int = 8, structure: str = "", inverse: bool = False, x: list[float] | None = None) -> dict:
    """The DCT problem: definition, the proved architectures for N with their costs, optionally one graph and the transform of x."""
    if N not in SIZES:
        raise DCTError(f"N must be one of {', '.join(map(str, SIZES))}, not {N}")
    suf = "_transposed" if inverse else ""
    out = {"N": N, "inverse": inverse,
           "definition": "x(n) = (2/N) Σ_k e(k)·X(k)·cos((2n+1)kπ/2N)" if inverse else "X(k) = e(k) Σ_n x(n)·cos((2n+1)kπ/2N), e(0) = 1/√2, e(k) = 1 otherwise",
           "gains": data()["gains"], "note": data()["note"], "book": BOOK, "lean": data()["lean"],
           "structures": [{"structure": e["structure"], "name": e["name"], "formula": e["formula"], "book": e["book"], "lean": e["lean"],
                           "multipliers": e["mults" + suf], "adders": e["adds" + suf]} for e in entries(N)]}
    if structure:
        out["graph"] = architecture(N, structure, inverse)
    if x is not None:
        if len(x) != N:
            raise DCTError(f"x needs N = {N} values, not {len(x)}")
        out["x"], out["y"] = [float(v) for v in x], values([float(v) for v in x], inverse)
    return out


def map_options(graph: dict) -> dict:
    """What the mapping tool can do to this graph: its 3-multiplier blocks, and the structures if it is a DCT."""
    who = identify(graph)
    out = {"blocks": [{k: b[k] for k in ("id", "u", "v", "p", "q", "sign", "a", "b", "d", "gains", "rule")} for b in find_blocks(graph)],
           "dct": who, "structures": []}
    if who["ok"]:
        out["structures"] = view(who["N"], inverse=who["inverse"])["structures"]
    return out
