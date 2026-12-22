"""Look-ahead pipelining of recursive filters (Parhi §10.2–10.4) as a graph transformation.

A single-input single-output SFG whose loops all pass through one node has H(z) = N(z)/D(z), read off the graph exactly
(`transfer_function`, symbols stay symbols). Look-ahead multiplies N and D by the same P(z) with P(0) = 1, chosen so that
P·D has no terms z⁻¹ … z^{−(M−1)}: the loop then holds M registers, and retiming can move them into the loop's multiplier
and adder. The output is exactly the same (LookAheadPipe.lookahead_iff, any order, any commutative ring).

  clustered          P = first M terms of 1/D (10.30); any M; few multipliers; may add unstable poles for order ≥ 2
  scattered          P = D(−z)·D₂(−z²)·… (10.45), M a power of 2, one short section per doubling (§10.4.4)
  scattered_direct   the same P multiplied out into one section (10.36)

For a first-order filter the clustered and the scattered P are the same polynomial. The result is drawn as the direct form II
of N/(P·D), followed by the section(s) of P.
"""
from __future__ import annotations

import transfer as T

import graphs

METHODS = {"clustered": "clustered look-ahead", "scattered": "scattered look-ahead", "scattered_direct": "scattered look-ahead, one section"}
MAX_M, MAX_TERMS, MAX_ORDER = 16, 6, 8
BOOK = {"clustered": "§10.4.1, eq. 10.30, printed p. 327–328 [340–341]", "scattered": "§10.4.4, eq. 10.45, printed p. 333–335 [346–348]",
        "scattered_direct": "§10.4.3, eq. 10.36, printed p. 330–331 [343–344]"}

Poly = dict  # {delay: exact coefficient}


class LookAheadError(ValueError):
    pass


def _pmul(a: Poly, b: Poly, s: int = 1) -> Poly:
    out: Poly = {}
    for i, u in a.items():
        for j, v in b.items():
            out[i + j] = T._add(out.get(i + j, {}), T._mul(u, v, None), s)
    return {k: v for k, v in out.items() if v}


def _padd(a: Poly, b: Poly, s: int = 1) -> Poly:
    out = dict(a)
    for k, v in b.items():
        out[k] = T._add(out.get(k, {}), v, s)
    return {k: v for k, v in out.items() if v}


# ------------------------------------------------------------------------------- reading H(z) = N/D from a graph
def _order(ids: list[str], edges: list[tuple]) -> list[str] | None:
    deg = {v: 0 for v in ids}
    out: dict = {v: [] for v in ids}
    for u, v, _, _ in edges:
        deg[v] += 1
        out[u].append(v)
    todo, res = [v for v in ids if not deg[v]], []
    while todo:
        u = todo.pop()
        res.append(u)
        for v in out[u]:
            deg[v] -= 1
            if not deg[v]:
                todo.append(v)
    return res if len(res) == len(ids) else None


def transfer_function(graph: dict) -> tuple[Poly, Poly]:
    """(N, D) with D(0) = 1 and H = N/D, exactly. Raises LookAheadError when the graph is not of that shape."""
    kind, nodes, raw = graphs._norm(graph)
    if kind != "sfg":
        raise LookAheadError("look-ahead works on a signal-flow graph (before folding)")
    ins, outs = ([n["id"] for n in nodes if n.get("op") == o] for o in ("input", "output"))
    if len(ins) != 1 or len(outs) != 1:
        raise LookAheadError(f"look-ahead needs one input and one output; this design has {len(ins)} and {len(outs)}")
    try:
        edges = [(e["from"], e["to"], e["delay"], T.gain(e["gain"], None)) for e in raw]
    except T.TransferError as e:
        raise LookAheadError(str(e)) from None
    x, y, ids = ins[0], outs[0], [n["id"] for n in nodes]
    if _order(ids, edges) is not None:
        raise LookAheadError("this design has no feedback loop, so there is nothing to look ahead over; use Pipeline cut instead")
    w = order = None
    for v in ids:
        if v not in (x, y) and (order := _order(ids, [e for e in edges if e[0] != v])) is not None:
            w = v
            break
    if w is None:
        raise LookAheadError("the loops do not all pass through one node, so the filter cannot be read as one N(z)/D(z)")
    into: dict = {v: [] for v in ids}
    for u, v, d, g in edges:
        into[v].append((u, {d: g} if g else {}))

    def reach(src: str) -> dict:
        """Path sums from src to every node, without passing through w."""
        val: dict = {}
        for v in order:
            acc: Poly = {0: dict(T.ONE)} if v == src and src != w else {}
            for u, g in into[v]:
                if u == w:
                    if src == w:
                        acc = _padd(acc, g)
                elif val.get(u):
                    acc = _padd(acc, _pmul(val[u], g))
            val[v] = acc
        return val
    fx, fw = reach(x), reach(w)
    loop = fw[w]
    if 0 in loop:
        raise LookAheadError("the design has a loop without a delay")
    D = _padd({0: dict(T.ONE)}, loop, -1)
    return _padd(_pmul(fx[y], D), _pmul(fx[w], fw[y])), D


# ------------------------------------------------------------------------------- the look-ahead polynomial
def _flip(D: Poly, m: int) -> Poly:
    """D(−z^m) for a denominator in z^{−m} (LookAheadPipe.neg)."""
    return {k: v if (k // m) % 2 == 0 else T._add({}, v, -1) for k, v in D.items()}


def sections(D: Poly, method: str, M: int) -> list[tuple[int, Poly]]:
    """[(spacing, P_i)], with P = Π P_i."""
    if method == "clustered":
        r: Poly = {0: dict(T.ONE)}
        for j in range(1, M):
            acc: dict = {}
            for k, d in D.items():
                if 0 < k <= j and r.get(j - k):
                    acc = T._add(acc, T._mul(r[j - k], d, None), -1)
            if acc:
                r[j] = acc
        return [(1, r)]
    out, m, E = [], 1, D
    while m < M:
        P = _flip(E, m)
        out.append((m, P))
        E, m = _pmul(P, E), 2 * m
    if method == "scattered_direct" and len(out) > 1:
        P = out[0][1]
        for _, q in out[1:]:
            P = _pmul(P, q)
        out = [(1, P)]
    return out


def _number(c: dict, values: dict) -> float | None:
    tot = 0.0
    for (names, _), v in c.items():
        t = float(v)
        for s in names:
            if s not in values:
                return None
            t *= float(values[s])
        tot += t
    return tot


def stable(D: Poly, values: dict | None = None) -> bool | None:
    """Are all poles of 1/D inside the unit circle (Schur–Cohn recursion)? None if a coefficient has no value."""
    if any(_number(c, values or {}) is None for c in D.values()):
        return None
    a = [_number(D.get(k, {}), values or {}) for k in range(max(D) + 1)]
    while len(a) > 1:
        k = a[-1] / a[0]
        if abs(k) >= 1 - 1e-9:
            return False
        a = [a[i] - k * a[len(a) - 1 - i] for i in range(len(a) - 1)]
    return True


# ------------------------------------------------------------------------------- checks and the new graph
def plan(graph: dict, params: dict) -> tuple[list[dict], dict | None]:
    """The checks of the step and, if they hold, {N, D, sections, method, M}."""
    c: list[dict] = []
    try:
        N, D = transfer_function(graph)
    except LookAheadError as e:
        return [{"id": "recursive_siso", "ok": False, "detail": str(e)}], None
    order = max(D)
    c.append({"id": "recursive_siso", "ok": True, "detail": f"a recursive filter H(z) = N(z)/D(z) of order {order}, D(0) = 1, read exactly from the graph"})
    method, values = str(params.get("method", "scattered")), {str(k): v for k, v in (params.get("values") or {}).items()}
    try:
        M = int(params.get("M", 2))
    except (TypeError, ValueError):
        M = 0
    c.append({"id": "method", "ok": method in METHODS, "detail": f"method {method}" if method in METHODS else f"unknown method {method!r}; use one of {', '.join(METHODS)}"})
    pow2 = M >= 2 and M & (M - 1) == 0
    c.append({"id": "levels", "ok": 2 <= M <= MAX_M and (method == "clustered" or pow2),
              "detail": f"M = {M} registers in the loop" + ("" if method == "clustered" else " (scattered look-ahead doubles: M must be 2, 4, 8 or 16)") if M >= 2 else "M must be a whole number, at least 2"})
    c.append({"id": "order", "ok": order <= MAX_ORDER, "detail": f"order {order} (at most {MAX_ORDER} here)"})
    if not all(k["ok"] for k in c):
        return c, None
    S = sections(D, method, M)
    D2 = D
    for _, P in S:
        D2 = _pmul(P, D2)
    low = sorted(k for k in D2 if 0 < k < M)
    c.append({"id": "loop_cleared", "ok": not low and len(D2) > 1, "detail": f"P·D has no term {'z⁻¹' if M == 2 else f'z⁻¹ … {T._z(M - 1)}'}: every loop holds at least {M} registers"
              if not low else f"P·D still has terms at {low}"})
    longest = max(len(v) for p in [D2, *[P for _, P in S]] for v in p.values())
    c.append({"id": "coefficients", "ok": longest <= MAX_TERMS, "detail": f"the longest new coefficient is a sum of {longest} products" + (
        "" if longest <= MAX_TERMS else f"; more than {MAX_TERMS} cannot be drawn readably, choose a smaller M")})
    was, now = stable(D, values), stable(D2, values)
    if method != "clustered" or order == 1:
        txt, ok = "the added poles have the same radius as the original ones, so a stable filter stays stable (§10.4.3)", True
    elif now is None:
        txt, ok = "NOT CHECKED: clustered look-ahead can add unstable poles (Example 10.4.2); give the coefficient values to check it", True
    else:
        ok = now or not was
        txt = "all added poles are inside the unit circle for these coefficients" if now else \
            "for these coefficients clustered look-ahead adds poles outside the unit circle: rounding errors would grow without limit (Example 10.4.2). Use scattered look-ahead, or another M" if was else \
            "the filter was already unstable before this step"
    c.append({"id": "stable", "ok": ok, "detail": txt})
    return c, {"N": N, "D": D2, "sections": S, "method": method, "M": M, "order": order} if all(k["ok"] for k in c) else None


def _gain(c: dict) -> tuple[str | int, bool]:
    """(gain text, is a multiplier)."""
    n = T.number(c, None)
    if n is not None:
        return (int(n) if n == int(n) else n), n not in (1, -1)
    t = T.text(c)
    return (f"({t})" if len(c) > 1 else t), True


def build(p: dict, name: str = "") -> dict:
    """Direct form II of N/(P·D) (nodes w, d, s, v as in the Explorer's IIR filter), then the sections of P (p<i>d, p<i>v)."""
    nodes, edges = [{"id": "x", "op": "input"}, {"id": "w"}, {"id": "d0"}], []

    def e(a, b, d=0, g=1, m=False):
        edges.append({"from": a, "to": b, "delay": d, "gain": g, **({"multiplier": True} if m else {})})

    def taps(row: dict, coefs: Poly, src: str, dst: str, sign: int = 1) -> None:
        """src<k> —coef→ dst<k>, summed upwards into dst<first row>."""
        ks = sorted(k for k in coefs if k in row)
        for k in ks:
            g, m = _gain(T._add({}, coefs[k], sign))
            e(f"{src}{row[k]}", f"{dst}{row[k]}", 0, g, m)
        return ks
    N, D = p["N"], {k: v for k, v in p["D"].items() if k}
    at = [0, *sorted({k for k in [*N, *D] if k})]
    row = {k: i for i, k in enumerate(at)}
    e("x", "w")
    e("w", "d0")
    for i in range(1, len(at)):
        nodes.append({"id": f"d{i}"})
        e(f"d{i - 1}", f"d{i}", at[i] - at[i - 1])
    ks = taps(row, D, "d", "s", -1)
    nodes += [{"id": f"s{row[k]}"} for k in ks]
    e(f"s{row[ks[0]]}", "w")
    for a, b in zip(ks, ks[1:]):
        e(f"s{row[b]}", f"s{row[a]}")
    ks = taps(row, N, "d", "v")
    nodes += [{"id": f"v{row[k]}"} for k in ks]
    for a, b in zip(ks, ks[1:]):
        e(f"v{row[b]}", f"v{row[a]}")
    last = f"v{row[ks[0]]}"
    for i, (_, P) in enumerate(p["sections"], 1):
        at = sorted(P)
        row = {k: j for j, k in enumerate(at)}
        nodes += [{"id": f"p{i}d{j}"} for j in range(len(at))] + [{"id": f"p{i}v{j}"} for j in range(len(at))]
        e(last, f"p{i}d0")
        for j in range(1, len(at)):
            e(f"p{i}d{j - 1}", f"p{i}d{j}", at[j] - at[j - 1])
        taps(row, P, f"p{i}d", f"p{i}v")
        for j in range(1, len(at)):
            e(f"p{i}v{j}", f"p{i}v{j - 1}")
        last = f"p{i}v0"
    nodes.append({"id": "y", "op": "output"})
    e(last, "y")
    return {"kind": "sfg", "name": name or f"{METHODS[p['method']]}, M = {p['M']}", "nodes": nodes, "edges": edges}


def checks(graph: dict, params: dict) -> list[dict]:
    return plan(graph, params)[0]


def apply(graph: dict, params: dict) -> dict:
    return build(plan(graph, params)[1])


def options(graph: dict, values: dict | None = None) -> list[tuple[dict, str]]:
    """The systematic parameter choices for this design."""
    try:
        order = max(transfer_function(graph)[1])
    except LookAheadError:
        return []
    val = {"values": values} if values else {}
    out = [({"method": "clustered", "M": M, **val}, f"clustered, M = {M}") for M in (2, 3, 4)]
    if order > 1:
        out = [({"method": "scattered", "M": M}, f"scattered, M = {M}") for M in (2, 4)] + [({"method": "scattered_direct", "M": 4}, "scattered, M = 4, one section")] + out
    else:
        out += [({"method": "scattered", "M": M}, f"M = {M}, one short section per doubling") for M in (4, 8)]
    return out
