"""Fast convolution (Parhi Ch. 8) in bilinear normal form, mirroring lean/DspKb/FastConv.lean (namespace DSP.FastConv).

Normal form (eq. 8.19, s = C·H·D·x): s = C · diag(A h) · (D x). A is mults × N (coefficient pre-additions, computed once),
D is mults × L (data pre-additions), C is n × mults (post-additions). An algorithm is valid for the target τ iff the
finite trilinear identity Σᵢ C[k][i]·A[i][a]·D[i][b] = τ(k, a, b) holds (FC.Valid); FC.eval_correct then gives
s = target(h, x) for every h and x. Every algorithm returned here is checked by that identity in exact rationals.

* cook_toom(N, L, points)              Algorithm 8.2.1, L + N − 1 distinct points        (FastConv.cookToom_valid)
* cook_toom(..., modified=True)        Algorithm 8.2.2, L + N − 2 points + h_{N−1}x_{L−1} (FastConv.modCookToom_valid)
* winograd(N, L, moduli)               Algorithm 8.3.1: CRT over pairwise coprime moduli   (FastConv.RPoly.winograd_correct)
* winograd(..., modified=True)         Algorithm 8.3.2: deg m = N + L − 2                  (FastConv.RPoly.modWinograd_correct)
* cyclic(n, moduli)                    §8.5: product mod pⁿ − 1, default cyclotomic factors (FastConv.RPoly.crt_poly)
* nest(F1, F2, b)                      §8.4 iterated convolution                          (FastConv.nest_valid)

The construction functions reproduce the Lean definitions exactly (cookToom, modCookToom, FC.nest): tests/test_fastconv.py
compares them with app/static/api/fastconv.json, which `lake exe dspkb-rules fastconv` renders from the Lean values.
"""
from __future__ import annotations

import json
import re
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPORT = HERE / "static" / "api" / "fastconv.json"
MAX_SIZE = 32

BOOK = {"chapter": {"what": "Ch. 8 Fast convolution", "printed": 227, "pdf": 242},
        "cook_toom": {"what": "§8.2 Cook–Toom, Algorithm 8.2.1", "printed": 229, "pdf": 244},
        "modified_cook_toom": {"what": "Algorithm 8.2.2 modified Cook–Toom", "printed": 234, "pdf": 249},
        "crt": {"what": "Theorem 8.3.2 CRT for polynomials", "printed": 238, "pdf": 253},
        "winograd": {"what": "§8.3 Winograd, Algorithm 8.3.1", "printed": 240, "pdf": 255},
        "modified_winograd": {"what": "Algorithm 8.3.2 modified Winograd", "printed": 243, "pdf": 258},
        "iterated": {"what": "§8.4 iterated convolution", "printed": 244, "pdf": 259},
        "cyclic": {"what": "§8.5 cyclic convolution", "printed": 246, "pdf": 261},
        "inspection": {"what": "§8.6 design of fast convolution by inspection", "printed": 250, "pdf": 265}}

LEAN = {"cook_toom": "FastConv.cookToom_valid", "modified_cook_toom": "FastConv.modCookToom_valid",
        "winograd": "FastConv.RPoly.winograd_correct", "modified_winograd": "FastConv.RPoly.modWinograd_correct",
        "cyclic": "FastConv.RPoly.crt_poly", "iterated": "FastConv.nest_valid", "normal_form": "FastConv.FC.eval_correct"}


class FCError(ValueError):
    pass


# ------------------------------------------------------------------------------------------------ polynomials over ℚ
# coefficient lists, constant term first, no trailing zeros (zero polynomial = [])

def trim(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return f


def padd(f, g):
    n = max(len(f), len(g))
    return trim([(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)])


def pscale(c, f):
    return trim([c * a for a in f])


def psub(f, g):
    return padd(f, pscale(-1, g))


def pmul(f, g):
    if not f or not g:
        return []
    out = [Fr(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] += a * b
    return trim(out)


def pdivmod(f, g):
    g = trim(g)
    if not g:
        raise FCError("division by the zero polynomial")
    f, q = trim(f), [Fr(0)] * max(len(f) - len(g) + 1, 0)
    while len(f) >= len(g):
        c = Fr(f[-1]) / g[-1]
        k = len(f) - len(g)
        q[k] = c
        f = trim(psub(f, [Fr(0)] * k + pscale(c, g)))
    return trim(q), f


def pmod(f, g):
    return pdivmod(f, g)[1]


def egcd(f, g):
    """(d, u, v) with u·f + v·g = d = gcd(f, g)."""
    r0, r1, u0, u1, v0, v1 = trim(f), trim(g), [Fr(1)], [], [], [Fr(1)]
    while r1:
        q, r = pdivmod(r0, r1)
        r0, r1 = r1, r
        u0, u1 = u1, psub(u0, pmul(q, u1))
        v0, v1 = v1, psub(v0, pmul(q, v1))
    return r0, u0, v0


def deg(f):
    return len(trim(f)) - 1


def parse_poly(spec) -> list:
    """A polynomial as a coefficient list (constant first) or a string in p (or x): 'p', 'p - 1', 'p^2 + 1', '2p^3 - p/2'."""
    if isinstance(spec, (list, tuple)):
        try:
            return trim([Fr(c) for c in spec])
        except (ValueError, TypeError, ZeroDivisionError) as e:
            raise FCError(f"bad coefficient list {spec!r}: {e}")
    if not isinstance(spec, str):
        raise FCError(f"a polynomial is a coefficient list or a string like 'p^2 + 1', not {spec!r}")
    s = spec.replace(" ", "").replace("**", "^").replace("x", "p").replace("·", "").replace("*", "")
    if not s:
        raise FCError("empty polynomial")
    out: dict[int, Fr] = {}
    for sign, term in re.findall(r"([+-]?)([^+-]+)", s):
        m = re.fullmatch(r"(\d+(?:/\d+)?)?(p(?:\^(\d+))?)?(?:/(\d+))?", term)
        if not m or not (m.group(1) or m.group(2)):
            raise FCError(f"cannot read the term {term!r} of {spec!r}")
        c = Fr(m.group(1)) if m.group(1) else Fr(1)
        if m.group(4):
            c /= int(m.group(4))
        e = (int(m.group(3)) if m.group(3) else 1) if m.group(2) else 0
        out[e] = out.get(e, Fr(0)) + (-c if sign == "-" else c)
    return trim([out.get(i, Fr(0)) for i in range(max(out) + 1)])


def poly_str(f, var="p") -> str:
    f = trim(f)
    if not f:
        return "0"
    parts = []
    for e in range(len(f) - 1, -1, -1):
        c = f[e]
        if c == 0:
            continue
        mono = "" if e == 0 else var if e == 1 else f"{var}^{e}"
        a = abs(c)
        coef = str(a) if (a != 1 or e == 0) else ""
        if coef and mono:
            coef = f"({coef})" if "/" in coef else coef
        parts.append(("-" if c < 0 else "+") + coef + mono)
    s = " ".join(p[0] + " " + p[1:] for p in parts)
    return s[2:] if s.startswith("+ ") else "-" + s[2:]


# ------------------------------------------------------------------------------------------------ the normal form

def lin_t(k, a, b, n=None):
    return 1 if a + b == k else 0


def cyc_t(k, a, b, n):
    return 1 if (a + b) % n == k else 0


def neg_t(k, a, b, n):
    return 1 if a + b == k else -1 if a + b == k + n else 0


TARGETS = {"linear": lin_t, "cyclic": cyc_t, "negacyclic": neg_t}


def make(N, L, n, A, D, C, target="linear", **meta) -> dict:
    return {"N": N, "L": L, "n": n, "mults": len(A), "A": [[Fr(v) for v in r] for r in A],
            "D": [[Fr(v) for v in r] for r in D], "C": [[Fr(v) for v in r] for r in C], "target": target, **meta}


def tensor(F, k, a, b):
    return sum((F["C"][k][i] * F["A"][i][a] * F["D"][i][b] for i in range(F["mults"])), Fr(0))


def check(F) -> list[str]:
    """FC.Valid: the trilinear identity for every k < n, a < N, b < L. Returns the failing entries (empty = valid)."""
    tau = TARGETS[F["target"]]
    bad = []
    for k in range(F["n"]):
        for a in range(F["N"]):
            for b in range(F["L"]):
                t = tensor(F, k, a, b)
                if t != tau(k, a, b, F["n"]):
                    bad.append(f"s_{k}: coefficient of h_{a}·x_{b} is {t}, should be {tau(k, a, b, F['n'])}")
    return bad


def evaluate(F, h, x):
    H = [sum((F["A"][i][a] * Fr(h[a]) for a in range(F["N"])), Fr(0)) for i in range(F["mults"])]
    X = [sum((F["D"][i][b] * Fr(x[b]) for b in range(F["L"])), Fr(0)) for i in range(F["mults"])]
    return [sum((F["C"][k][i] * H[i] * X[i] for i in range(F["mults"])), Fr(0)) for k in range(F["n"])]


def reference(F, h, x):
    tau = TARGETS[F["target"]]
    return [sum((tau(k, a, b, F["n"]) * Fr(h[a]) * Fr(x[b]) for a in range(F["N"]) for b in range(F["L"])), Fr(0))
            for k in range(F["n"])]


def _nnz(row):
    return sum(1 for v in row if v != 0)


def costs(F) -> dict:
    """Multiplications (the book's count) and additions without sharing of common subexpressions: the pre-additions of D
    (per sample block), of A (once, for fixed coefficients) and the post-additions of C. The book's addition counts share
    terms and are lower; these are upper bounds for the given matrices. Multiplications by a constant (entries other than
    0, ±1) are counted separately because they become shifts for powers of 2."""
    pre_x = sum(max(_nnz(r) - 1, 0) for r in F["D"])
    pre_h = sum(max(_nnz(r) - 1, 0) for r in F["A"])
    post = sum(max(_nnz(r) - 1, 0) for r in F["C"])
    const = sum(1 for M in (F["D"], F["C"]) for r in M for v in r if v not in (0, 1, -1))
    return {"mults": F["mults"], "direct_mults": F["N"] * F["L"], "adds_data": pre_x, "adds_post": post,
            "adds_coeff_precomputed": pre_h, "const_mults_data_path": const}


# ------------------------------------------------------------------------------------------------ Cook–Toom (§8.2)

def default_points(k: int) -> list[Fr]:
    """0, 1, −1, 2, −2, 1/2, −1/2, 3, −3, … (the book's choice: small values keep the pre/post-additions cheap)."""
    pts, c = [Fr(0)], 1
    while len(pts) < k:
        for v in (Fr(c), Fr(-c), Fr(1, c + 1), Fr(-1, c + 1)) if c > 1 else (Fr(1), Fr(-1)):
            if v not in pts and len(pts) < k:
                pts.append(v)
        c += 1
    return pts[:k]


def lagrange(n, beta, i):
    """Coefficients of L_i(p) = Π_{l≠i} (p − β_l)/(β_i − β_l) (FastConv.lagr)."""
    f = [Fr(1)]
    for l in range(n):
        if l != i:
            f = pmul(f, [-beta[l], Fr(1)])
            f = pscale(1 / (beta[i] - beta[l]), f)
    return f


def _coef(f, k):
    return f[k] if k < len(f) else Fr(0)


def _points(points, k):
    beta = default_points(k) if points is None else [Fr(v) for v in points]
    if len(beta) != k:
        raise FCError(f"need exactly {k} points, got {len(beta)}")
    if len(set(beta)) != k:
        raise FCError("the points must be distinct (FastConv.Distinct)")
    return beta


def cook_toom(N: int, L: int, points=None, modified: bool = False) -> dict:
    _size(N, L)
    n = N + L - 1
    if not modified:
        beta = _points(points, n)
        lag = [lagrange(n, beta, i) for i in range(n)]
        F = make(N, L, n, [[b ** a for a in range(N)] for b in beta], [[b ** c for c in range(L)] for b in beta],
                 [[_coef(lag[i], k) for i in range(n)] for k in range(n)], method="cook_toom", points=beta)
    else:
        if n < 2:
            raise FCError("the modified Cook–Toom algorithm needs N + L ≥ 3")
        k = n - 1
        beta = _points(points, k)
        lag = [lagrange(k, beta, i) for i in range(k)]
        A = [[b ** a for a in range(N)] for b in beta] + [[Fr(1 if a == N - 1 else 0) for a in range(N)]]
        D = [[b ** c for c in range(L)] for b in beta] + [[Fr(1 if c == L - 1 else 0) for c in range(L)]]
        C = [[_coef(lag[i], r) for i in range(k)] +
             [Fr(1 if r == k else 0) - sum((_coef(lag[l], r) * beta[l] ** k for l in range(k)), Fr(0))] for r in range(n)]
        F = make(N, L, n, A, D, C, method="modified_cook_toom", points=beta)
    return F


def _size(N, L):
    if not (isinstance(N, int) and isinstance(L, int)) or N < 1 or L < 1 or N > MAX_SIZE or L > MAX_SIZE:
        raise FCError(f"N and L must be integers in 1..{MAX_SIZE}")


# ------------------------------------------------------------------------------------------------ Winograd (§8.3, §8.5)

def _small_product(d: int) -> dict:
    """A d × d linear convolution used for one residue product hᵢ(p)·xᵢ(p): one multiplication for d = 1, the modified
    Cook–Toom algorithm with points 0, −1, 1, … otherwise (3 multiplications for d = 2, as in Examples 8.3.3 and 8.5.1)."""
    if d == 1:
        return make(1, 1, 1, [[1]], [[1]], [[1]])
    pts = [Fr(0), Fr(-1)] + [v for v in default_points(2 * d + 2) if v not in (0, -1)]
    return cook_toom(d, d, pts[: 2 * d - 2], modified=True)


def residue_matrix(m, size):
    """Column a = coefficients of pᵃ mod m (deg m rows): the map h ↦ h mod m."""
    dm = deg(m)
    cols = [pmod([Fr(0)] * a + [Fr(1)], m) for a in range(size)]
    return [[_coef(cols[a], r) for a in range(size)] for r in range(dm)]


def crt_table(moduli) -> list[dict]:
    """mᵢ, Mᵢ = m/mᵢ and Nᵢ, nᵢ with Nᵢ·Mᵢ + nᵢ·mᵢ = 1 (8.37); Nᵢ of degree < deg mᵢ (unique)."""
    ms = [parse_poly(m) for m in moduli]
    if any(deg(m) < 1 for m in ms):
        raise FCError("every modulus must have degree ≥ 1")
    M = [Fr(1)]
    for m in ms:
        M = pmul(M, m)
    out = []
    for i, m in enumerate(ms):
        Mi = pdivmod(M, m)[0]
        g, u, v = egcd(Mi, m)
        if deg(g) != 0:
            raise FCError(f"the moduli are not pairwise coprime: {poly_str(m)} shares the factor {poly_str(g)}")
        u, v = pscale(1 / g[0], u), pscale(1 / g[0], v)
        Ni, ni = pmod(u, m), None
        # nᵢ = (1 − Nᵢ·Mᵢ)/mᵢ, exact
        q, r = pdivmod(psub([Fr(1)], pmul(Ni, Mi)), m)
        assert not r
        ni = q
        assert padd(pmul(Ni, Mi), pmul(ni, m)) == [Fr(1)]
        out.append({"m": m, "M": Mi, "N": Ni, "n": ni})
    return out


def winograd(N: int, L: int, moduli=None, modified: bool = False, target: str = "linear", n: int | None = None) -> dict:
    """CRT-based algorithm. target 'linear': deg m ≥ N + L − 1 (or = N + L − 2 with modified=True: s = r + h_{N−1}x_{L−1}·m);
    target 'cyclic': s = h·x mod m with m = pⁿ − 1 (pass n or moduli whose product is pⁿ − 1)."""
    _size(N, L)
    if moduli is None:
        need = N + L - 2 if modified else N + L - 1
        if target == "cyclic":
            moduli = cyclotomic_factors(n or max(N, L))
        else:
            moduli = [[-b, 1] for b in default_points(need)]
    tab = crt_table(moduli)
    Mfull = [Fr(1)]
    for t in tab:
        Mfull = pmul(Mfull, t["m"])
    dM = deg(Mfull)
    lead = Mfull[-1]
    if target == "cyclic":
        n_out = dM
        if n is not None and n != dM:
            raise FCError(f"the moduli multiply to degree {dM}, not n = {n}")
        if Mfull != trim([Fr(-1)] + [Fr(0)] * (dM - 1) + [Fr(1)]):
            raise FCError(f"for cyclic convolution the moduli must multiply to p^{dM} − 1, not {poly_str(Mfull)}")
        if N > dM or L > dM:
            raise FCError(f"N and L must be ≤ n = {dM}")
        modified = False
    elif target == "linear":
        n_out = N + L - 1
        if modified and dM != N + L - 2:
            raise FCError(f"modified Winograd needs deg m = N + L − 2 = {N + L - 2}, the moduli give {dM}")
        if not modified and dM < N + L - 1:
            raise FCError(f"Winograd needs deg m ≥ N + L − 1 = {N + L - 1} (or modified=True with N + L − 2); the moduli give {dM}")
    else:
        raise FCError("target must be 'linear' or 'cyclic'")
    A, D, cols = [], [], []  # cols: coefficient vector (length n_out) that product i contributes, per product
    parts = []
    for t in tab:
        d = deg(t["m"])
        S = _small_product(d)
        Rh, Rx = residue_matrix(t["m"], N), residue_matrix(t["m"], L)
        red = residue_matrix(t["m"], 2 * d - 1)              # (h_i x_i) mod m_i, from the 2d − 1 coefficients
        E = pmul(t["N"], t["M"])                             # e_i = N_i·M_i (idempotent mod m)
        # s_i coefficient j ↦ p^j·e_i mod m
        back = [pmod(pmul([Fr(0)] * j + [Fr(1)], E), Mfull) for j in range(d)]
        for i in range(S["mults"]):
            A.append([sum((S["A"][i][u] * Rh[u][a] for u in range(d)), Fr(0)) for a in range(N)])
            D.append([sum((S["D"][i][u] * Rx[u][b] for u in range(d)), Fr(0)) for b in range(L)])
            # contribution of product i to s_i (d coefficients), then to s
            si = [sum((red[r][c] * S["C"][c][i] for c in range(2 * d - 1)), Fr(0)) for r in range(d)]
            cols.append([sum((si[j] * _coef(back[j], k) for j in range(d)), Fr(0)) for k in range(n_out)])
        parts.append({"modulus": poly_str(t["m"]), "degree": d, "N_i": poly_str(t["N"]), "n_i": poly_str(t["n"]),
                      "M_i": poly_str(t["M"]), "mults": S["mults"]})
    if modified:
        A.append([Fr(1 if a == N - 1 else 0) for a in range(N)])
        D.append([Fr(1 if b == L - 1 else 0) for b in range(L)])
        cols.append([_coef(Mfull, k) / lead for k in range(n_out)])  # s = r + h_{N−1}x_{L−1}·m/lead(m)
    C = [[cols[i][k] for i in range(len(cols))] for k in range(n_out)]
    method = "cyclic" if target == "cyclic" else "modified_winograd" if modified else "winograd"
    return make(N, L, n_out, A, D, C, target, method=method, moduli=[poly_str(t["m"]) for t in tab], crt=parts,
                modulus=poly_str(Mfull))


def cyclotomic(k: int) -> list:
    """Φ_k(p) = (p^k − 1) / Π_{d | k, d < k} Φ_d(p)."""
    f = trim([Fr(-1)] + [Fr(0)] * (k - 1) + [Fr(1)])
    for d in range(1, k):
        if k % d == 0:
            f, r = pdivmod(f, cyclotomic(d))
            assert not r
    return f


def cyclotomic_factors(n: int) -> list:
    """pⁿ − 1 = Π_{d | n} Φ_d(p): the factorization over the rationals used in §8.5 (Example 8.5.1: n = 4)."""
    if n < 1 or n > MAX_SIZE:
        raise FCError(f"n must be in 1..{MAX_SIZE}")
    return [cyclotomic(d) for d in range(1, n + 1) if n % d == 0]


def cyclic(n: int, moduli=None) -> dict:
    return winograd(n, n, moduli, target="cyclic", n=n)


# ------------------------------------------------------------------------------------------------ iterated (§8.4)

def nest(F1: dict, F2: dict, b: int) -> dict:
    """FC.nest: an (N₁·b) × (L₁·b) linear convolution from F1 (outer, on blocks of b) and F2 (inner, b × b)."""
    if F1["target"] != "linear" or F2["target"] != "linear" or F2["N"] != b or F2["L"] != b:
        raise FCError("nesting needs two linear-convolution algorithms, the inner one b × b")
    m1, m2 = F1["mults"], F2["mults"]
    N, L, n = F1["N"] * b, F1["L"] * b, (F1["n"] - 1) * b + F2["n"]
    A = [[F1["A"][i // m2][a // b] * F2["A"][i % m2][a % b] for a in range(N)] for i in range(m1 * m2)]
    D = [[F1["D"][i // m2][c // b] * F2["D"][i % m2][c % b] for c in range(L)] for i in range(m1 * m2)]
    C = [[sum((F1["C"][w][i // m2] * F2["C"][r][i % m2] for w in range(F1["n"]) for r in range(F2["n"]) if w * b + r == k), Fr(0))
          for i in range(m1 * m2)] for k in range(n)]
    return make(N, L, n, A, D, C, method="iterated", outer=F1.get("method"), inner=F2.get("method"))


# ------------------------------------------------------------------------------------------------ export / API

def export() -> dict:
    return json.loads(EXPORT.read_text()) if EXPORT.exists() else {}


def from_export(j: dict) -> dict:
    return make(j["N"], j["L"], j["n"], [[Fr(v) for v in r] for r in j["A"]], [[Fr(v) for v in r] for r in j["D"]],
                [[Fr(v) for v in r] for r in j["C"]], j["target"], method=j.get("id"), name=j.get("name"),
                book=j.get("book"), lean_name=j.get("lean"))


def book_instance(iid: str) -> dict:
    for j in export().get("instances", []):
        if j["id"] == iid:
            return from_export(j)
    raise FCError(f"unknown book instance {iid!r}; known: " + ", ".join(j["id"] for j in export().get("instances", [])))


def fr(v) -> str:
    return str(Fr(v))


def render(F: dict) -> dict:
    out = {k: v for k, v in F.items() if k not in ("A", "D", "C", "points")}
    if "points" in F:
        out["points"] = [fr(p) for p in F["points"]]
    out.update({"A": [[fr(v) for v in r] for r in F["A"]], "D": [[fr(v) for v in r] for r in F["D"]],
                "C": [[fr(v) for v in r] for r in F["C"]]})
    return out


def fast_convolution(method: str = "cook_toom", N: int = 2, L: int = 2, points=None, moduli=None, n: int | None = None,
                     inner: str | None = None, block: int | None = None, instance: str | None = None, h=None, x=None) -> dict:
    """Build an algorithm in normal form, check it (FC.Valid) and optionally evaluate it on h, x."""
    method = (method or "cook_toom").replace("-", "_")
    if instance:
        F = book_instance(instance)
    elif method in ("cook_toom", "modified_cook_toom"):
        F = cook_toom(int(N), int(L), points, modified=method == "modified_cook_toom")
    elif method in ("winograd", "modified_winograd"):
        F = winograd(int(N), int(L), moduli, modified=method == "modified_winograd")
    elif method == "cyclic":
        F = cyclic(int(n or N), moduli)
    elif method == "iterated":
        b = int(block or 2)
        if int(N) % b or int(L) % b:
            raise FCError(f"N and L must be multiples of the block size {b}")
        inner_m = (inner or "modified_cook_toom").replace("-", "_")
        mk = (lambda NN, LL: cook_toom(NN, LL, None, modified=inner_m == "modified_cook_toom")) \
            if inner_m in ("cook_toom", "modified_cook_toom") else (lambda NN, LL: winograd(NN, LL, None, modified=inner_m == "modified_winograd"))
        F = nest(mk(int(N) // b, int(L) // b), mk(b, b), b)
    else:
        raise FCError("method must be cook_toom, modified_cook_toom, winograd, modified_winograd, cyclic or iterated (or give instance)")
    bad = check(F)
    out = {"algorithm": render(F), "valid": not bad, "failures": bad[:10], "costs": costs(F),
           "normal_form": "s = C · diag(A h) · (D x)", "lean": {"normal_form": LEAN["normal_form"],
                                                               "construction": LEAN.get(F.get("method") or "", F.get("lean_name"))},
           "book": BOOK.get(F.get("method") or "", BOOK["chapter"])}
    if h is not None or x is not None:
        if h is None or x is None or len(h) != F["N"] or len(x) != F["L"]:
            raise FCError(f"give h with {F['N']} and x with {F['L']} values")
        got, ref = evaluate(F, h, x), reference(F, h, x)
        out["evaluation"] = {"s": [fr(v) for v in got], "reference": [fr(v) for v in ref], "equal": got == ref}
    return out


# ------------------------------------------------------------------------------------------------ fast parallel FIR
# An L × L linear-convolution algorithm (n = 2L − 1) is an L-parallel FIR algorithm (FFA) on the polyphase components:
# output phase j collects s_j (this block) and s_{j+L} (the previous block, one block delay), so
# C_FFA[j][i][0] = C[j][i], C_FFA[j][i][1] = C[j + L][i]. FastFIR.FFA.Valid is then the same trilinear identity, and
# FastFIR.ffa_correct proves the filter for every number of taps. The Lean FFA tables are integers, so only algorithms
# with integer A, D, C are turned into filters here (FFA.check is mirrored by ffa_check).

def plain_coef(p, j, i, l, d):
    return 1 if (d == 0 and i + l == j) or (d == 1 and i + l == j + p) else 0


def ffa_check(T: dict) -> list[str]:
    """FastFIR.FFA.check: Σ_s A[s][i]·B[s][l]·C[j][s][d] = plainCoef p j i l d for all j, i, l < p, d < 2."""
    p, m, bad = T["p"], T["m"], []
    for j in range(p):
        for i in range(p):
            for l in range(p):
                for d in range(2):
                    t = sum(T["A"][s][i] * T["B"][s][l] * T["C"][j][s][d] for s in range(m))
                    if t != plain_coef(p, j, i, l, d):
                        bad.append(f"phase {j}, H{i}·X{l}·z^-{d}: {t} ≠ {plain_coef(p, j, i, l, d)}")
    return bad


def to_ffa(F: dict) -> tuple[dict | None, str]:
    """The FFA table of a square linear-convolution algorithm, or None with the reason."""
    if F["target"] != "linear" or F["N"] != F["L"]:
        return None, "needs an L × L linear-convolution algorithm (N = L)"
    L, m = F["L"], F["mults"]
    ent = [v for M in (F["A"], F["D"], F["C"]) for r in M for v in r]
    if any(Fr(v).denominator != 1 for v in ent):
        return None, ("the algorithm has fractions in A, D or C; the Lean fast-FIR theorem (FastFIR.ffa_correct) is stated for integer "
                      "tables, so fractional algorithms (e.g. Cook–Toom with ±1 and 2 as points) are proved as convolutions only")
    iv = lambda v: int(Fr(v))  # noqa: E731
    T = {"name": F.get("method") or "fastconv", "p": L, "m": m,
         "A": [[iv(F["A"][s][i]) for i in range(L)] for s in range(m)],
         "B": [[iv(F["D"][s][l]) for l in range(L)] for s in range(m)],
         "C": [[[iv(F["C"][j][s]), iv(F["C"][j + L][s]) if j + L < F["n"] else 0] for s in range(m)] for j in range(L)]}
    return T, ""


def algorithm_for(params: dict) -> dict:
    """The algorithm an Explorer step names: {method, L, points?, moduli?, instance?, block?, inner?}."""
    method = (params.get("method") or "modified_cook_toom").replace("-", "_")
    L = int(params.get("L", 2))
    if params.get("instance"):
        return book_instance(params["instance"])
    if method in ("cook_toom", "modified_cook_toom"):
        return cook_toom(L, L, params.get("points"), modified=method == "modified_cook_toom")
    if method in ("winograd", "modified_winograd"):
        return winograd(L, L, params.get("moduli"), modified=method == "modified_winograd")
    if method == "iterated":
        b = int(params.get("block", 2))
        if L % b:
            raise FCError(f"L = {L} must be a multiple of the inner block {b}")
        inner = (params.get("inner") or "modified_cook_toom").replace("-", "_")
        mk = lambda n: cook_toom(n, n, None, modified=inner == "modified_cook_toom") if inner in ("cook_toom", "modified_cook_toom") \
            else winograd(n, n, None, modified=inner == "modified_winograd")  # noqa: E731
        return nest(mk(L // b), mk(b), b)
    raise FCError("method must be cook_toom, modified_cook_toom, winograd, modified_winograd or iterated (or give instance)")
