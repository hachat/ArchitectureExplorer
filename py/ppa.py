"""Parametric PPA (power, performance, area) evaluator and Pareto filter: a transcription of lean/DspKb/PPA.lean.

Two stages (Lean DSP.PPA):
  intrinsic (default)  target-independent: the objectives are the graph's intrinsics (absObj): resources M, A, R, IO;
                       work per sample M/L, A/L, R/L, IO/L; critical-path operations per sample cpM/L, cpA/L. Pareto by
                       IntrDominates; Lean intrLe_sound: a design that is no worse here is no worse in area, energy,
                       power and sample period under EVERY later technology mapping.
  relative             still generic: P, T, A relative to a baseline design; only technology RATIOS enter
                       (T_M/T_A, C_M:C_A:C_R:C_IO, A_M:A_A:A_R:A_IO, V_t/V_0) and β = V/V_0. Lean relative_invariant:
                       these ratios are unchanged by any scaling of capacitance, area, delay or voltage.
  target (optional)    technology mapping Tech (delays, capacitances, areas, supply) -> P, T, A in physical units;
                       for later, at synthesis.

Every formula here is a definition of DSP.PPA (Lean); tests/test_ppa.py checks this module against the exact rationals
that `lake exe dspkb-rules ppa` prints (app/static/api/ppa.json, generated, never hand-edited). The only numeric step
not evaluated in Lean is the supply-scaling root β (bisection on the book's betaPoly, Lean DSP.LowPower.PowerFactor);
Lean proves (DSP.PPA.beta_meets_rate) that this root makes the critical path equal the clock L·T_s.

Intrinsics (per iteration = one clock): mults, adds, regs (memory), par (degree of parallelism L), io (words in + out),
cpM / cpA (multipliers / adders on the critical path).
"""
from __future__ import annotations

from fractions import Fraction as F
from typing import Any

import graphs as G

INTRINSIC_KEYS = ("mults", "adds", "regs", "par", "io", "cpM", "cpA")
TECH_KEYS = ("TM", "TA", "CM", "CA", "CR", "CIO", "AM", "AA", "AR", "AIO", "V0", "Vt")

TECH_DOC = {
    "TM": "multiplier delay at V0 (u.t.)", "TA": "adder delay at V0 (u.t.)",
    "CM": "switched capacitance per multiplier per iteration (activity included)", "CA": "… per adder",
    "CR": "… per delay element (register)", "CIO": "… per word transferred in/out",
    "AM": "area per multiplier", "AA": "area per adder", "AR": "area per delay element", "AIO": "area per I/O word port",
    "V0": "reference (maximum) supply voltage", "Vt": "threshold voltage",
}

FORMULAS = {
    "cp0": "cpM·T_M + cpA·T_A  (critical path at V0)",
    "delay_factor": "δ(V) = V(V0 − Vt)² / (V0(V − Vt)²)  (eq. 3.9 ratio)",
    "area": "A_M·mults + A_A·adds + A_R·regs + A_IO·io",
    "cap_iter": "C_M·mults + C_A·adds + C_R·regs + C_IO·io",
    "power": "C_iter·V² / (L·T_s)  (eq. 3.10, clock = L·T_s)",
    "energy_per_sample": "C_iter·V² / L",
    "data_rate": "io / (L·T_s) words per u.t. = (io/L)/T_s",
    "feasible": "cp0·δ(V) ≤ L·T_s (and data_rate ≤ max_data_rate if given)",
    "beta": "root of a(βV0 − Vt)² = β(V0 − Vt)², a = L·T_s/cp0 (eq. 3.15/3.23), V = βV0",
    "fastest": "T = cp0/L, P = C_iter·V0²/cp0: power at the design's own maximum rate, supply V0 (DSP.PPA.objFastest)",
    "cost": "J = w_P·P/P_ref + w_T·T/T_ref + w_A·A/A_ref  (DSP.PPA.costNorm)",
}

LEAN = ["DSP.PPA.Intrinsics", "DSP.PPA.absObj", "DSP.PPA.IntrLe", "DSP.PPA.IntrDominates", "DSP.PPA.intrLe_sound", "DSP.PPA.relative_invariant", "DSP.PPA.Tech.scale", "DSP.PPA.Tech", "DSP.PPA.powerAt", "DSP.PPA.objFastest", "DSP.PPA.power_eq_energy_rate",
        "DSP.PPA.dataRate_eq", "DSP.PPA.dataRate_block", "DSP.PPA.area_mono", "DSP.PPA.cap_mono", "DSP.PPA.feasible_iff",
        "DSP.PPA.replicate_area", "DSP.PPA.replicate_power", "DSP.PPA.replicate_slack", "DSP.PPA.pipeline_area",
        "DSP.PPA.pipeline_power", "DSP.PPA.scaled_power", "DSP.PPA.beta_meets_rate", "DSP.PPA.Dominates",
        "DSP.PPA.dominates_cost_lt", "DSP.PPA.weighted_min_pareto", "DSP.PPA.pareto_exists", "DSP.PPA.costNorm_eq"]


class PPAError(ValueError):
    pass


def q(v: Any) -> F:
    """Exact rational from int, float, 'a/b' or decimal string."""
    if isinstance(v, F):
        return v
    if isinstance(v, bool):
        raise PPAError("boolean is not a number")
    if isinstance(v, float):
        return F(str(v))
    try:
        return F(v)
    except (TypeError, ValueError, ZeroDivisionError) as e:
        raise PPAError(f"not a number: {v!r}") from e


def out(v: F | float | None) -> Any:
    """JSON number for a rational (float) plus nothing else; exact strings go in *_exact fields."""
    return None if v is None else float(v)


def exact(v: F) -> str:
    return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"


def tech_word(W: int = 16) -> dict[str, F]:
    """DSP.PPA.Tech.word W."""
    return {"TM": F(2), "TA": F(1), "CM": F(W * W), "CA": F(W), "CR": F(W), "CIO": F(0),
            "AM": F(W * W), "AA": F(W), "AR": F(W), "AIO": F(0), "V0": F(5), "Vt": F(3, 5)}


RATIO_KEYS = {"TM_TA": "T_M / T_A", "CM_CA": "C_M / C_A", "CR_CA": "C_R / C_A", "CIO_CA": "C_IO / C_A",
              "AM_AA": "A_M / A_A", "AR_AA": "A_R / A_A", "AIO_AA": "A_IO / A_A", "Vt_V0": "V_t / V_0"}


def tech_from_ratios(r: dict | None, word_bits: int = 16) -> dict[str, F]:
    """Dimensionless technology: T_A = C_A = A_A = V_0 = 1, the rest as ratios. Defaults: book T_M/T_A = 2, word-level
    C_M/C_A = A_M/A_A = W, registers like adders, I/O free, V_t/V_0 = 0.12 (Example 3.4.1)."""
    W = int(word_bits)
    d = {"TM_TA": F(2), "CM_CA": F(W), "CR_CA": F(1), "CIO_CA": F(0), "AM_AA": F(W), "AR_AA": F(1), "AIO_AA": F(0),
         "Vt_V0": F(3, 25)}
    for k, v in (r or {}).items():
        if k not in RATIO_KEYS:
            raise PPAError(f"unknown ratio {k!r}; known: {', '.join(RATIO_KEYS)}")
        d[k] = q(v)
    if not (0 <= d["Vt_V0"] < 1):
        raise PPAError("need 0 ≤ V_t/V_0 < 1")
    return {"TM": d["TM_TA"], "TA": F(1), "CM": d["CM_CA"], "CA": F(1), "CR": d["CR_CA"], "CIO": d["CIO_CA"],
            "AM": d["AM_AA"], "AA": F(1), "AR": d["AR_AA"], "AIO": d["AIO_AA"], "V0": F(1), "Vt": d["Vt_V0"]}, d


def tech_from(params: dict | None, word_bits: int = 16) -> dict[str, F]:
    t = tech_word(int(word_bits))
    for k, v in (params or {}).items():
        if k not in TECH_KEYS:
            raise PPAError(f"unknown technology parameter {k!r}; known: {', '.join(TECH_KEYS)}")
        t[k] = q(v)
    if t["V0"] <= t["Vt"]:
        raise PPAError("need V0 > Vt")
    return t


def intrinsics_from(d: dict) -> dict[str, int]:
    x = {}
    for k in INTRINSIC_KEYS:
        if k not in d:
            raise PPAError(f"intrinsics need {', '.join(INTRINSIC_KEYS)}; missing {k!r}")
        v = d[k]
        if not isinstance(v, int) or isinstance(v, bool) or v < 0:
            raise PPAError(f"intrinsic {k} must be a non-negative integer")
        x[k] = v
    if x["par"] == 0:
        raise PPAError("par (degree of parallelism L) must be ≥ 1")
    return x


def intrinsics_of_graph(graph: dict, t_mult: float = 2.0, t_add: float = 1.0, parallelism: int | None = None) -> dict:
    """Algorithmic intrinsics of an SFG/DFG, from analyze_graph (the critical path's composition included)."""
    r = G.analyze(graph, t_mult, t_add, 1.0, 16, parallelism)
    v, det = r["values"], r["details"]
    # count the operations on the path from the DFG the analyzer used: the path runs port to port or register to
    # register (p. 31-32), so it also holds I/O ports and plain branch nodes, which are neither × nor +
    dn = {n["id"]: n for n in G.to_dfg(graph, t_mult, t_add)["nodes"]}
    cpM = cpA = 0
    for n in det.get("critical_path_nodes") or []:
        d = dn.get(n, {})
        if d.get("op") in ("mult", "mult2") or str(n).startswith("×"):
            cpM += 1
        elif d.get("op") == "add":
            cpA += max(int(d.get("inputs", 2)) - 1, 1)
    x = {"mults": int(v["multipliers"]), "adds": int(v["adders"]), "regs": int(v["delays"]), "par": int(v["parallelism"]),
         "io": len(det.get("inputs", [])) + len(det.get("outputs", [])), "cpM": cpM, "cpA": cpA}
    note = None
    if abs(cpM * t_mult + cpA * t_add - float(v["critical_path"])) > 1e-9:
        note = (f"critical path {v['critical_path']} u.t. is not cpM·T_M + cpA·T_A (custom node times); "
                "cp0 is taken from the analyzer")
    return {"intrinsics": x, "critical_path": v["critical_path"], "note": note}


def cp0(x: dict, t: dict) -> F:
    return x["cpM"] * t["TM"] + x["cpA"] * t["TA"]


def delay_factor(t: dict, V: F) -> F:
    return V * (t["V0"] - t["Vt"]) ** 2 / (t["V0"] * (V - t["Vt"]) ** 2)


def area(x: dict, t: dict) -> F:
    return t["AM"] * x["mults"] + t["AA"] * x["adds"] + t["AR"] * x["regs"] + t["AIO"] * x["io"]


def cap_iter(x: dict, t: dict) -> F:
    return t["CM"] * x["mults"] + t["CA"] * x["adds"] + t["CR"] * x["regs"] + t["CIO"] * x["io"]


def power_at(x: dict, t: dict, V: F, Ts: F) -> F:
    return cap_iter(x, t) * V ** 2 * (1 / (x["par"] * Ts))


def energy_per_sample(x: dict, t: dict, V: F) -> F:
    return cap_iter(x, t) * V ** 2 / x["par"]


def data_rate(x: dict, Ts: F) -> F:
    return F(x["io"]) / (x["par"] * Ts)


def beta_root(a: float, V0: float, Vt: float, iters: int = 80) -> float | None:
    """Feasible root β ∈ (Vt/V0, 1] of betaPoly a V0 Vt β = a(βV0 − Vt)² − β(V0 − Vt)² = 0 (Lean PowerFactor.bisect)."""
    if a < 1:
        return None
    if a == 1:
        return 1.0
    f = lambda b: a * (b * V0 - Vt) ** 2 - b * (V0 - Vt) ** 2  # noqa: E731
    lo, hi = Vt / V0, 1.0  # f(lo) < 0, f(1) > 0 for a > 1 (Lean betaPoly_at_threshold, betaPoly_at_one)
    for _ in range(iters):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return hi


def evaluate(x: dict, t: dict, sample_period: Any = None, voltage_scaling: bool = False,
             max_data_rate: Any = None, cp_override: Any = None) -> dict:
    """PPA of one design. Without sample_period: the design at its own maximum rate (DSP.PPA.objFastest). With it: the
    design clocked at L·T_s, at supply V0, or at the lowest feasible supply βV0 if voltage_scaling."""
    c0 = q(cp_override) if cp_override is not None else cp0(x, t)
    A, C = area(x, t), cap_iter(x, t)
    res: dict[str, Any] = {"intrinsics": x, "cp0": out(c0), "area": out(A), "cap_iter": out(C),
                           "energy_per_sample_V0": out(energy_per_sample(x, t, t["V0"])),
                           "exact": {"cp0": exact(c0), "area": exact(A), "cap_iter": exact(C)}}
    if sample_period is None:
        if c0 == 0:
            raise PPAError("critical path is 0: give sample_period")
        Ts = c0 / x["par"]
        P = power_at(x, t, t["V0"], Ts)
        res.update({"mode": "fastest", "sample_period": out(Ts), "throughput": out(1 / Ts), "V": out(t["V0"]),
                    "beta": 1.0, "power": out(P), "data_rate": out(data_rate(x, Ts)), "feasible": True,
                    "objectives": {"P": out(P), "T": out(Ts), "A": out(A)}})
        res["exact"].update({"power": exact(P), "sample_period": exact(Ts), "data_rate": exact(data_rate(x, Ts))})
    else:
        Ts = q(sample_period)
        if Ts <= 0:
            raise PPAError("sample_period must be > 0")
        clock = x["par"] * Ts
        feasible = c0 <= clock
        V, beta, P = t["V0"], 1.0, power_at(x, t, t["V0"], Ts)
        if voltage_scaling and feasible and c0 > 0:
            b = beta_root(float(clock / c0), float(t["V0"]), float(t["Vt"]))
            if b is not None:
                beta = b
                V = None
                P = float(P) * b * b  # DSP.PPA.scaled_power
        dr = data_rate(x, Ts)
        reasons = [] if feasible else [f"critical path {float(c0)} > clock L·T_s = {float(clock)}"]
        if max_data_rate is not None and dr > q(max_data_rate):
            feasible = False
            reasons.append(f"data rate {float(dr)} > max_data_rate {float(q(max_data_rate))} words/u.t.")
        res.update({"mode": "rate", "sample_period": out(Ts), "throughput": out(1 / Ts), "clock_period": out(clock),
                    "slack": out(clock / c0) if c0 else None, "beta": beta,
                    "V": out(V) if V is not None else beta * float(t["V0"]), "power": out(P), "data_rate": out(dr),
                    "feasible": feasible, "infeasible_because": reasons,
                    "objectives": {"P": out(P), "T": out(Ts), "A": out(A)}})
        if not isinstance(P, float):
            res["exact"]["power"] = exact(P)
        res["exact"]["data_rate"] = exact(dr)
    return res


ABS_KEYS = ("mults", "adds", "regs", "io", "mults_per_sample", "adds_per_sample", "regs_per_sample", "io_per_sample",
            "cp_mults_per_sample", "cp_adds_per_sample")  # DSP.PPA.absNames, same order as absObj
ABS_GROUPS = {"area (resources)": ABS_KEYS[:4], "power (work per sample)": ABS_KEYS[4:8],
              "performance (critical-path operations per sample)": ABS_KEYS[8:]}


def abs_obj(x: dict) -> dict[str, F]:
    """DSP.PPA.absObj."""
    L = F(x["par"])
    return dict(zip(ABS_KEYS, [F(x["mults"]), F(x["adds"]), F(x["regs"]), F(x["io"]), x["mults"] / L, x["adds"] / L,
                               x["regs"] / L, x["io"] / L, x["cpM"] / L, x["cpA"] / L]))


def evaluate_intrinsic(x: dict) -> dict:
    o = abs_obj(x)
    return {"intrinsics": x, "mode": "intrinsic", "feasible": True,
            "objectives": {k: float(v) for k, v in o.items()}, "exact": {k: exact(v) for k, v in o.items()}}


def dominates_vec(a: dict, b: dict, keys) -> bool:
    """DSP.PPA.IntrDominates (keys = ABS_KEYS) / Dominates (keys = P, T, A)."""
    return all(a[k] <= b[k] for k in keys) and any(a[k] < b[k] for k in keys)


def dominates(a: dict, b: dict) -> bool:
    """DSP.PPA.Dominates on objective dicts {P, T, A}."""
    le = all(a[k] <= b[k] for k in "PTA")
    return le and any(a[k] < b[k] for k in "PTA")


def cost(o: dict, w: dict, ref: dict | None) -> float:
    """DSP.PPA.costNorm (ref = None: DSP.PPA.cost)."""
    r = ref or {"P": 1.0, "T": 1.0, "A": 1.0}
    return w["P"] * o["P"] / r["P"] + w["T"] * o["T"] / r["T"] + w["A"] * o["A"] / r["A"]


def wcost(o: dict, w: dict, ref: dict | None) -> float:
    """Weighted cost Σ w_k·o_k/ref_k (DSP.PPA.costNorm for keys P, T, A); a zero reference counts as 1."""
    return sum(wk * o[k] / ((ref or {}).get(k) or 1.0) for k, wk in w.items())


def pareto(cands: list[dict], weights: dict | None = None, ref: Any = "first", budgets: dict | None = None,
           keys: tuple = ("P", "T", "A")) -> dict:
    """Pareto filter + weighted ranking over evaluated candidates [{name, objectives, feasible}]. Infeasible designs and
    designs over a budget ({key: max}) are excluded first (ε-constraint); Lean: weighted_min_pareto, pareto_exists."""
    keys = tuple(keys)
    unknown = [k for k in list((weights or {})) + list((budgets or {})) if k not in keys]
    if unknown:
        raise PPAError(f"unknown objective(s) {unknown}; objectives here: {', '.join(keys)}")
    w = {k: 1.0 for k in keys} if not weights else {k: float(v) for k, v in weights.items()}
    if any(v <= 0 for v in w.values()):
        raise PPAError("weights must be positive (DSP.PPA.Weights.Pos) for the minimiser to be Pareto-optimal")
    budgets = {k: float(v) for k, v in (budgets or {}).items()}
    keep = [c for c in cands if c.get("feasible", True) and all(c["objectives"][k] <= v for k, v in budgets.items())]
    if ref == "first":
        refo = keep[0]["objectives"] if keep else None
    elif isinstance(ref, dict):
        refo = {k: float(v) for k, v in ref.items()}
    else:
        refo = None
    for c in cands:
        c["admissible"] = c in keep
        c["pareto"] = c in keep and not any(dominates_vec(d["objectives"], c["objectives"], keys) for d in keep)
        c["cost"] = wcost(c["objectives"], w, refo) if c in keep else None
    ranked = sorted((c for c in keep), key=lambda c: c["cost"])
    return {"objective_keys": list(keys), "weights": w, "reference": refo, "budgets": budgets, "candidates": cands,
            "front": [c["name"] for c in cands if c["pareto"]], "best": ranked[0]["name"] if ranked else None,
            "ranking": [c["name"] for c in ranked]}


def model() -> dict:
    return {"ratios": RATIO_KEYS, "stages": {"relative": "generic: P, T, A relative to a baseline design, using only technology ratios (relative_invariant)", "intrinsic": "default, target-independent: objectives = absObj of the generic graph (" + ", ".join(ABS_KEYS) + "); Pareto by IntrDominates; sound for every later technology (intrLe_sound)",
                       "target": "optional, for synthesis: technology mapping Tech -> P, T, A (formulas below)"},
            "intrinsic_objectives": ABS_GROUPS,
            "intrinsics": {"mults": "(1) multipliers per iteration", "adds": "(1) two-input adders per iteration",
                           "regs": "(2) memory: delay elements (words)", "par": "(3) degree of parallelism L (samples/iteration)",
                           "io": "(4) data transfer: words in + out per iteration", "cpM": "multipliers on the critical path",
                           "cpA": "adders on the critical path"},
            "technology": TECH_DOC, "target_stage_default_technology": {k: exact(v) for k, v in tech_word(16).items()},
            "default_technology_name": "DSP.PPA.Tech.word 16 (W² multipliers, W adders/registers, T_M = 2, T_A = 1, V0 = 5, Vt = 0.6)",
            "formulas": FORMULAS, "objectives": "minimise P (power), T (sample period = 1/throughput), A (area)",
            "lean": LEAN, "lean_file": "lean/DspKb/PPA.lean",
            "book": "Parhi §3.4 eqs. 3.9, 3.10, 3.15, 3.23, 3.24 (printed p. 74–79 [91–96])"}


def run(body: dict) -> dict:
    """POST /api/ppa and MCP ppa_evaluate: {candidates: [{name, intrinsics | graph}], technology?, word_bits?,
    sample_period?, voltage_scaling?, max_data_rate?, weights?, reference?, budgets?, t_mult?, t_add?}."""
    mode = body.get("mode") or ("target" if body.get("technology") else "relative" if body.get("ratios") or body.get("sample_period") is not None else "intrinsic")
    if mode not in ("intrinsic", "relative", "target"):
        raise PPAError("mode must be 'intrinsic' (target-independent, default), 'relative' (technology ratios only) or 'target'")
    ratios = None
    if mode == "relative":
        t, ratios = tech_from_ratios(body.get("ratios"), body.get("word_bits", 16))
    else:
        t = tech_from(body.get("technology"), body.get("word_bits", 16))
    cands = body.get("candidates")
    if not isinstance(cands, list) or not cands:
        raise PPAError("need a non-empty list 'candidates' of {name, intrinsics} or {name, graph}")
    res = []
    for i, c in enumerate(cands):
        name = str(c.get("name", f"design {i + 1}"))
        cp_over, note = None, None
        if "intrinsics" in c:
            x = intrinsics_from(c["intrinsics"])
        elif "graph" in c:
            gi = intrinsics_of_graph(c["graph"], float(t["TM"]) if mode == "target" else 2.0,
                                     float(t["TA"]) if mode == "target" else 1.0, c.get("parallelism"))
            x, note = gi["intrinsics"], gi["note"]
            if note:
                cp_over = gi["critical_path"]
        else:
            raise PPAError(f"candidate {name}: give 'intrinsics' or 'graph'")
        if mode == "intrinsic":
            e = evaluate_intrinsic(x)
            note = None if not note else note + " (intrinsic mode uses the critical path's operation counts)"
        else:
            e = evaluate(x, t, body.get("sample_period"), bool(body.get("voltage_scaling", False)), body.get("max_data_rate"), cp_over)
        e["name"] = name
        if "group" in c:
            e["group"] = c["group"]
        if note:
            e["note"] = note
        res.append(e)
    keys = ABS_KEYS if mode == "intrinsic" else ("P", "T", "A")
    if mode == "relative":
        bname = body.get("baseline")
        base = next((c for c in res if c["name"] == bname), None) if bname else res[0]
        if base is None:
            raise PPAError(f"baseline {bname!r} is not a candidate name")
        bo = dict(base["objectives"])
        for c in res:
            c["absolute_in_ratio_units"] = c["objectives"]
            c["objectives"] = {k: (c["objectives"][k] / bo[k] if bo[k] else None) for k in keys}
        if any(v is None for c in res for v in c["objectives"].values()):
            raise PPAError("baseline has a zero objective; choose another baseline")
    p = pareto(res, body.get("weights"), None if mode == "relative" else body.get("reference", "first"), body.get("budgets"), keys)
    if mode == "relative":
        p["baseline"] = base["name"]
        p["ratios"] = {k: exact(v) for k, v in ratios.items()}
    p["mode"] = mode
    if mode == "target":
        p["technology"] = {k: exact(v) for k, v in t.items()}
    p["units"] = {"intrinsic": "operation counts", "relative": "ratios to the baseline design (dimensionless)",
                  "target": "technology units"}[mode]
    p["lean"] = LEAN
    return p
