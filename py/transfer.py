"""Transfer matrix of a design, and the paths behind every entry.

A linear design computes y_o = Σ_i M[o][i]·x_i, where every entry of M is a sum over the paths from input i to output o:
the product of the gains along the path, times z^{−delays} (Lean: Arch.toMat with Arch.eval_eq for delay-free
architectures, SFG path sums for signal-flow graphs). Two designs with the same matrix give the same outputs for every
input (Arch.equiv_of_implements), whatever their inner structure. Everything here is exact: coefficients h, a, b stay
symbols, the cosines c<i> = cos(iπ/2N) of a DCT are computed in ℚ[x]/(x^{2N} + 1) (app/dct.py).

An entry is a list over the delay d (in clocks); each coefficient is a dict {(symbols, exponent of x): Fraction}.
"""
from __future__ import annotations

import math
import re
from collections import defaultdict
from fractions import Fraction as Fr

import dct as DCT
import graphs

MAX_TERMS = 8       # terms of an entry of a recursive design (its impulse response never ends)
MAX_PATHS = 60      # paths listed for one entry (all are counted)
MAX_PORTS = 64
ONE = {((), 0): Fr(1)}


class TransferError(ValueError):
    pass


# ------------------------------------------------------------------------------- exact coefficients
def _add(a: dict, b: dict, s: int = 1) -> dict:
    out = dict(a)
    for k, v in b.items():
        t = out.get(k, 0) + s * v
        if t:
            out[k] = t
        else:
            out.pop(k, None)
    return out


def _mul(a: dict, b: dict, N: int | None) -> dict:
    out: dict = {}
    for (s, i), u in a.items():
        for (t, j), v in b.items():
            k, w = i + j, u * v
            if N and k >= 2 * N:
                k, w = k - 2 * N, -w
            key = (tuple(sorted(s + t)), k)
            r = out.get(key, 0) + w
            if r:
                out[key] = r
            else:
                out.pop(key, None)
    return out


_TOK = re.compile(r"\s*(?:(\d+(?:\.\d+)?)|([a-zA-Z]+\d*)|([-+*/()])|([⁰¹²³⁴⁵⁶⁷⁸⁹]+))")


_UNSUP = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")


def gain(g, N: int | None) -> dict:
    """Exact value of a branch gain. With N, c<i> is cos(iπ/2N); without, every name is a symbol. A gain that divides by a
    name is one symbol of its own (without N)."""
    if isinstance(g, (int, float)) and not isinstance(g, bool):
        return {((), 0): Fr(g)} if g else {}
    s = str(g if g is not None else 1).replace("−", "-").replace("·", "*").strip()
    if N and re.search(r"c\d", s) and not re.search(r"[abdefghABDEFGH]\d*", s):
        try:
            return {((), e): v for e, v in DCT.gain_value(g, N).items()}
        except DCT.DCTError as e:
            raise TransferError(str(e)) from None
    toks, i = [], 0
    while i < len(s):
        m = _TOK.match(s, i)
        if not m:
            raise TransferError(f"cannot read the gain {g!r}")
        if m.group(4):          # a power, a1² = a1·a1
            if not toks or toks[-1][0] == "o":
                raise TransferError(f"cannot read the gain {g!r}")
            toks += [("o", "*"), toks[-1]] * (int(m.group(4).translate(_UNSUP)) - 1)
            i = m.end()
            continue
        toks.append(("n", Fr(m.group(1))) if m.group(1) else ("s", m.group(2)) if m.group(2) else ("o", m.group(3)))
        i = m.end()
    if any(t == ("o", "/") for t in toks) and any(t[0] == "s" for t in toks):
        return {((str(g).strip("()"),), 0): Fr(1)}
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else (None, None)

    def expr():
        nonlocal pos
        a = term()
        while peek() in (("o", "+"), ("o", "-")):
            k = 1 if peek()[1] == "+" else -1
            pos += 1
            a = _add(a, term(), k)
        return a

    def term():
        nonlocal pos
        a = factor()
        while True:
            t = peek()
            if t == ("o", "/"):
                pos += 1
                b = factor()
                if set(b) != {((), 0)}:
                    raise TransferError(f"cannot divide in the gain {g!r}")
                a = {k: v / b[((), 0)] for k, v in a.items()}
            elif t == ("o", "*"):
                pos += 1
                a = _mul(a, factor(), N)
            elif t[0] in ("n", "s") or t == ("o", "("):
                a = _mul(a, factor(), N)
            else:
                return a

    def factor():
        nonlocal pos
        k, v = peek()
        pos += 1
        if k == "n":
            return {((), 0): v} if v else {}
        if k == "s":
            if N and re.fullmatch(r"c\d+", v):
                return {((), e): q for e, q in DCT.cosine(N, int(v[1:])).items()}
            return {((v,), 0): Fr(1)}
        if (k, v) == ("o", "-"):
            return _add({}, factor(), -1)
        if (k, v) == ("o", "+"):
            return factor()
        if (k, v) == ("o", "("):
            a = expr()
            if peek() != ("o", ")"):
                raise TransferError(f"unbalanced parentheses in the gain {g!r}")
            pos += 1
            return a
        raise TransferError(f"cannot read the gain {g!r}")

    out = expr()
    if pos != len(toks):
        raise TransferError(f"cannot read the gain {g!r}")
    return out


def _num(v: Fr) -> str:
    return ("−" if v < 0 else "") + _FR.get(abs(v), str(abs(v)))


_FR = {Fr(1, 2): "½", Fr(1, 4): "¼", Fr(3, 4): "¾", Fr(1, 8): "⅛"}


def _sup(k: int) -> str:
    return "".join("⁰¹²³⁴⁵⁶⁷⁸⁹"[int(q)] for q in str(k))


def _terms(c: dict, N: int | None) -> list[tuple[str, Fr]]:
    """(name, coefficient) pairs; the powers of x are put back together to cosines (x^i + x^{−i} = 2c_i)."""
    out = []
    for (s, e), v in sorted(c.items(), key=lambda t: (t[0][0], t[0][1])):
        name = "·".join(q + ("" if s.count(q) == 1 else _sup(s.count(q))) for q in sorted(set(s)))
        if e:
            if not N or e >= N:
                continue            # the mirror image x^{2N−i} = −x^{−i} of a term already counted
            v, name = 2 * v, (name + "·" if name else "") + f"c{e}"
        out.append((name, v))
    return out


def text(c: dict, N: int | None = None) -> str:
    s = ""
    for name, v in _terms(c, N):
        a = abs(v)
        k = "" if a == 1 and name else _FR.get(a, str(a) if a.denominator == 1 else f"({a})" if name else str(a))
        s += (" − " if v < 0 else " + ") if s else ("−" if v < 0 else "")
        s += k + name
    return s or "0"


def number(c: dict, N: int | None) -> float | None:
    """Numeric value when no symbol is left."""
    if any(s for (s, _e) in c):
        return None
    return round(sum(float(v) * (math.cos(e * math.pi / (2 * N)) if e else 1.0) for (_s, e), v in c.items()), 12) + 0.0


def _z(d: int) -> str:
    return "" if d == 0 else "z⁻" + _sup(d)


def entry_text(ser: list[dict], N: int | None) -> str:
    parts = []
    for d, c in enumerate(ser):
        if not c:
            continue
        t, z = text(c, N), _z(d)
        if z:
            t = z if t == "1" else "−" + z if t == "−1" else (f"({t})" if len(_terms(c, N)) > 1 else t) + "·" + z
        parts.append(t)
    return " + ".join(parts).replace("+ −", "− ") or "0"


# ------------------------------------------------------------------------------- the matrix
class Net:
    def __init__(self, graph: dict, N: int | None, sources: list[str] | None = None, sinks: list[str] | None = None):
        if graph.get("kind") not in (None, "sfg"):
            raise TransferError("the transfer matrix is computed on a signal-flow graph (before folding)")
        _, nodes, edges = graphs._norm(graph)
        self.N, ids = N, {n["id"] for n in nodes}

        def num(v):       # x<i>_<j> = input i of phase j of an unfolded block transform: phases first
            if m := re.search(r"(\d+)_(\d+)$", v):
                return int(m.group(2)), int(m.group(1))
            return 0, int(m.group(1)) if (m := re.search(r"(\d+)$", v)) else 0
        self.ins = list(sources or sorted((n["id"] for n in nodes if n.get("op") == "input"), key=num))
        self.outs = list(sinks or sorted((n["id"] for n in nodes if n.get("op") == "output"), key=num))
        if missing := [v for v in self.ins + self.outs if v not in ids]:
            raise TransferError("not in this design: " + ", ".join(missing))
        if not self.ins or not self.outs or max(len(self.ins), len(self.outs)) > MAX_PORTS:
            raise TransferError(f"the design needs between 1 and {MAX_PORTS} inputs and outputs")
        memo: dict = {}
        self.into, self.out = defaultdict(list), defaultdict(list)
        for e in edges:
            g = str(e["gain"])
            if g not in memo:
                memo[g] = gain(e["gain"], N)
            t = (e["from"], e["to"], e["delay"], memo[g], e["gain"])
            self.into[e["to"]].append(t)
            self.out[e["from"]].append(t)
        self.nodes = [n["id"] for n in nodes]
        self.order = self._topo(zero_only=True)
        if self.order is None:
            raise TransferError("the design has a loop without a delay")
        full = self._topo(zero_only=False)
        self.recursive = full is None
        if full is None:
            self.terms = MAX_TERMS
        else:
            far = {v: 0 for v in self.nodes}
            for v in full:
                for _, t, d, _, _ in self.out[v]:
                    far[t] = max(far[t], far[v] + d)
            self.terms = 1 + max(far.values(), default=0)
        # a recursive design is compared over `terms` clocks, but only its first terms are written out: they grow quickly
        self.shown = self.terms if full is not None else 3 if len(self.ins) == 1 else 2

    def _topo(self, zero_only: bool) -> list[str] | None:
        deg = {v: sum(1 for e in self.into[v] if not (zero_only and e[2])) for v in self.nodes}
        todo, out = [v for v in self.nodes if not deg[v]], []
        while todo:
            v = todo.pop()
            out.append(v)
            for _, t, d, _, _ in self.out[v]:
                if not (zero_only and d):
                    deg[t] -= 1
                    if not deg[t]:
                        todo.append(t)
        return out if len(out) == len(self.nodes) else None

    def matrix(self) -> list[list[list[dict]]]:
        """M[o][i][d]: weight of input i, d clocks ago, in output o."""
        cols = []
        for i in self.ins:
            val: dict = {v: [{} for _ in range(self.terms)] for v in self.nodes}
            for d in range(self.terms):
                for v in self.order:
                    acc = dict(ONE) if v == i and d == 0 else {}
                    for u, _, w, g, _ in self.into[v]:
                        if d >= w and val[u][d - w]:
                            acc = _add(acc, _mul(val[u][d - w], g, self.N))
                    val[v][d] = acc
            cols.append([val[o] for o in self.outs])
        return [[cols[i][o] for i in range(len(self.ins))] for o in range(len(self.outs))]

    def counts(self) -> list[list[int]]:
        """How many paths lead from input i to output o."""
        cols = []
        for i in self.ins:
            val = {v: [0] * self.terms for v in self.nodes}
            for d in range(self.terms):
                for v in self.order:
                    val[v][d] = int(v == i and d == 0) + sum(val[u][d - w] for u, _, w, g, _ in self.into[v] if d >= w and g)
            cols.append([sum(val[o][:self.shown]) for o in self.outs])
        return [[c[o] for c in cols] for o in range(len(self.outs))]

    def paths(self, o: int, i: int) -> dict:
        """The paths from input i to output o. Their products add up to the entry."""
        src, dst = self.ins[i], self.outs[o]
        reach, todo = {dst}, [dst]
        while todo:
            for e in self.into[todo.pop()]:
                if e[0] not in reach:
                    reach.add(e[0])
                    todo.append(e[0])
        found, count, steps, parts = [], 0, 0, defaultdict(list)
        stack = [(src, [], 0, ONE)] if src in reach else []
        while stack:
            steps += 1
            if steps > 200_000:
                break
            v, way, d, p = stack.pop()
            if v == dst and (way or src == dst):
                count += 1
                for name, k in _terms(p, self.N):
                    parts[d, name].append(k)
                if len(found) < MAX_PATHS:
                    found.append({"nodes": [src] + [e[1] for e in way], "gains": [str(e[4]) for e in way if str(e[4]) not in ("1", "1.0")],
                                  "delay": d, "text": entry_text([{}] * d + [p], self.N), "value": number(p, self.N)})
            for e in reversed(self.out[v]):
                if e[1] in reach and d + e[2] < self.shown:
                    stack.append((e[1], way + [e], d + e[2], _mul(p, e[3], self.N)))
        found.sort(key=lambda q: q["delay"])
        # term by term: what the paths contribute to each symbol or cosine, and what is left of it
        tally = [{"term": name or "1", "delay": d, "parts": [_num(k) for k in ks[:MAX_PATHS]], "sum": _num(sum(ks)), "cancels": not sum(ks)}
                 for (d, name), ks in sorted(parts.items())]
        return {"count": count, "complete": steps <= 200_000 and count <= MAX_PATHS, "paths": found, "tally": tally}


def _cells(M: list, N: int | None, shown: int | None = None, counts: list | None = None) -> list[list[dict]]:
    """shown: number of clocks written out (recursive designs), None = all."""
    return [[{"text": entry_text(s[:shown], N) + (" + …" if shown and any(s[shown:]) else ""), "value": number(s[0], N) if s and not any(s[1:]) else None, **({"paths": counts[o][i]} if counts else {})}
             for i, s in enumerate(row)] for o, row in enumerate(M)]


def _expected(S: list, L: int, terms: int, t: int, cut: bool):
    """The start design seen with L samples per clock and t samples of latency: entry (o, i, q) is the weight of input
    sample i in output sample o + Lq − t. None where a cut-off series does not say."""
    p, K = len(S[0]), len(S[0][0])
    out = []
    for o in range(L):
        row = []
        for i in range(L):
            ser = []
            for q in range(terms):
                a = o + L * q - t
                d = a // p - i // p
                ser.append({} if d < 0 else S[a % p][i % p][d] if d < K else None if cut else {})
            row.append(ser)
        out.append(row)
    return out


def _same(A: list, B: list) -> list[list[int]]:
    return [[o, i] for o, (ra, rb) in enumerate(zip(A, B)) for i, (a, b) in enumerate(zip(ra, rb))
            if any(y is not None and x != y for x, y in zip(a, b))]


def view(graph: dict, start: dict | None = None, N: int | None = None, sources: list[str] | None = None,
         sinks: list[str] | None = None, cell: list[int] | None = None) -> dict:
    """The transfer matrix of `graph`; with `start`, the comparison with another design; with `cell` = [output, input], the
    paths behind that entry. sources/sinks select inner nodes instead of the terminals (to look at one block). N makes
    c<i> the cosine cos(iπ/2N); leave it out to keep the names as symbols."""
    if N is not None and N not in DCT.SIZES:
        raise TransferError(f"N must be one of {', '.join(map(str, DCT.SIZES))}, not {N}")
    import mulword
    graph, start = mulword.in_bits(graph), mulword.in_bits(start) if start else start        # Booth digits in the bits of b
    net = Net(graph, N, sources, sinks)
    M = net.matrix()
    L = len(net.ins)
    out = {"inputs": net.ins, "outputs": net.outs, "cells": _cells(M, N, net.shown if net.recursive else None, net.counts()), "recursive": net.recursive, "terms": net.terms, "shown": net.shown,
           "lean": ["Arch.eval_eq", "Arch.equiv_of_implements"], "start": None}
    snet = None
    if start is not None:
        snet = Net(start, N, sources, sinks)
        S = snet.matrix()
        p = len(snet.ins)
        inner = bool(sources or sinks)
        if inner or len(net.outs) != L or len(snet.outs) != p or L % p:
            if (len(snet.ins), len(snet.outs)) != (L, len(net.outs)):
                raise TransferError("the two designs have different numbers of inputs and outputs")
            best, lat = [[[c if c is not None else {} for c in (s + [{}] * net.terms)[:max(net.terms, snet.terms)]] for s in row] for row in S], 0
            A = [[s + [{}] * (max(net.terms, snet.terms) - net.terms) for s in row] for row in M]
            diff = _same(A, best)
        else:
            best, lat, diff = None, 0, None
            for t in range(max(1, net.terms) * L):
                E = _expected(S, L, net.terms, t, snet.recursive)
                D = _same(M, E)
                # terms of the start design that the shorter design would lose count as a difference
                if not D and not net.recursive and not snet.recursive and any(
                        x for row in _expected(S, L, net.terms + snet.terms + 1, t, False) for s in row for x in s[net.terms:]):
                    D = [[0, 0]]
                if diff is None or not D:
                    best, lat, diff = E, t, D
                if not D:
                    break
            best = [[[c or {} for c in s] for s in row] for row in best]
        out["start"] = {"cells": _cells(best, N, net.shown if net.recursive else None), "equal": not diff, "latency": lat, "different": diff, "samples_per_clock": p}
    if cell is not None:
        o, i = int(cell[0]), int(cell[1])
        if not (0 <= o < len(net.outs) and 0 <= i < L):
            raise TransferError("no such entry")
        out["cell"] = {"output": net.outs[o], "input": net.ins[i], "text": out["cells"][o][i]["text"], "value": out["cells"][o][i]["value"], **net.paths(o, i)}
        if snet is not None and len(snet.ins) == L and len(snet.outs) == len(net.outs):
            out["start"]["cell"] = {"output": snet.outs[o], "input": snet.ins[i], **snet.paths(o, i)}
    return out
