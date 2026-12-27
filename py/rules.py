"""Rewrite rules for design-space exploration.

Local rules (e-graph saturation) are NOT defined here: they are Lean values (lean/DspKb/Rules.lean), each carrying
its soundness proof, exported by `lake exe dspkb-rules` into static/api/rules.json and static/api/rules.egg
(tools/rules_export.py). This module only
  * verifies the export (content hash, and source hash against the deployed Lean sources),
  * runs the Lean certificate checker when its binary is available,
  * lists the global graph operators (cutset pipelining, unfolding, transposition, retiming) with executable
    validity checks for OpenEvolve-style mutations. Their status, Lean names and metric formulas are read from the
    catalogue (transformations.json, itself checked against Lean by catalog.py); the graph code is app/graphs.py.
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
from collections import defaultdict
from pathlib import Path

import graphs

HERE = Path(__file__).resolve().parent
API = HERE / "static" / "api"
RULES_JSON = API / "rules.json"
RULES_EGG = API / "rules.egg"
FIG318_JSON = API / "fig318.json"
PPA_JSON = API / "ppa.json"
FASTCONV_JSON = API / "fastconv.json"
DCT_JSON = API / "dct.json"
CATALOG = HERE / "static" / "transformations.json"
LEAN_DIR = Path(os.environ.get("LEAN_DIR", HERE.parent / "lean"))
HASH_KEYS = ("source_sha256", "content_sha256")


# ----------------------------------------------------------------------------------------------- export integrity
def source_hash(lean_dir: Path = LEAN_DIR) -> str | None:
    """sha256 over the Lean sources the export is generated from (every DspKb module + lakefile + toolchain)."""
    files = sorted((lean_dir / "DspKb").glob("*.lean")) + [lean_dir / "DspKb.lean", lean_dir / "lakefile.toml",
                                                           lean_dir / "lean-toolchain"]
    if not all(f.exists() for f in files):
        return None
    h = hashlib.sha256()
    for f in files:
        h.update(str(f.relative_to(lean_dir)).encode() + b"\n" + f.read_bytes() + b"\n")
    return h.hexdigest()


def _content_hash(data: dict, egg_body: str) -> str:
    core = {k: v for k, v in data.items() if k not in HASH_KEYS}
    return hashlib.sha256((json.dumps(core, sort_keys=True, ensure_ascii=False) + "\n" + egg_body).encode()).hexdigest()


def _egg_body(egg: str) -> str:
    return "\n".join(l for l in egg.splitlines() if not l.startswith(";; source_sha256")) + "\n"


def stamp(data: dict, egg: str, src: str | None) -> tuple[str, str]:
    """Attach the hashes to a fresh export; returns (rules.json text, rules.egg text)."""
    body = _egg_body(egg)
    data = {**data, "source_sha256": src, "content_sha256": _content_hash(data, body)}
    head = f";; source_sha256 {src}  content_sha256 {data['content_sha256']}\n"
    return json.dumps(data, ensure_ascii=False, indent=1) + "\n", head + body


def load() -> dict:
    return json.loads(RULES_JSON.read_text())


def egglog_text() -> str:
    return RULES_EGG.read_text()


def check_export(lean_dir: Path = LEAN_DIR) -> list[str]:
    """Used by /healthz and CI: the served export is exactly what Lean generated from the deployed sources."""
    errs = []
    if not RULES_JSON.exists() or not RULES_EGG.exists():
        return ["rules export missing: run python tools/rules_export.py --write"]
    data = load()
    egg = egglog_text()
    if _content_hash(data, _egg_body(egg)) != data.get("content_sha256"):
        errs.append("rules.json / rules.egg were edited by hand (content hash mismatch): regenerate from Lean")
    if f"content_sha256 {data.get('content_sha256')}" not in egg.splitlines()[0]:
        errs.append("rules.egg and rules.json come from different exports")
    src = source_hash(lean_dir)
    if src is not None and src != data.get("source_sha256"):
        errs.append("Lean sources changed since the rules export: run python tools/rules_export.py --write")
    if FIG318_JSON.exists() and src is not None and json.loads(FIG318_JSON.read_text()).get("source_sha256") != src:
        errs.append("fig318.json is older than the Lean sources: run python tools/rules_export.py --write")
    if PPA_JSON.exists() and src is not None and json.loads(PPA_JSON.read_text()).get("source_sha256") != src:
        errs.append("ppa.json is older than the Lean sources: run python tools/rules_export.py --write")
    if FASTCONV_JSON.exists() and src is not None and json.loads(FASTCONV_JSON.read_text()).get("source_sha256") != src:
        errs.append("fastconv.json is older than the Lean sources: run python tools/rules_export.py --write")
    if DCT_JSON.exists() and src is not None and json.loads(DCT_JSON.read_text()).get("source_sha256") != src:
        errs.append("dct.json is older than the Lean sources: run python tools/rules_export.py --write")
    ids = [r["id"] for r in data.get("rules", [])]
    if len(set(ids)) != len(ids):
        errs.append("duplicate rule ids in the export")
    return errs


def rules_view(kind: str = "", safe_only: bool = False) -> dict:
    data = load()
    rs = [r for r in data["rules"] if (not kind or r["kind"] == kind) and (not safe_only or r["safe"])]
    out = {k: v for k, v in data.items() if k != "rules"}
    out.update({"count": len(rs), "rules": rs, "global_operators": global_ops(),
                "kinds": sorted({r["kind"] for r in data["rules"]})})
    return out


# ----------------------------------------------------------------------------------------------- certificates
def _exe() -> Path | None:
    p = Path(os.environ.get("DSPKB_RULES_EXE", LEAN_DIR / ".lake" / "build" / "bin" / "dspkb-rules"))
    return p if p.exists() else None


def certifier_available() -> bool:
    return _exe() is not None


def certify(cert: dict) -> dict:
    """Replay a rewrite certificate with the Lean checker (DSP.Rules.replay)."""
    exe = _exe()
    if exe is None:
        return {"ok": False, "equivalent": None, "unavailable": True,
                "error": "the Lean certificate checker is not installed on this server; run "
                         "`cd lean && lake build dspkb-rules && .lake/build/bin/dspkb-rules check cert.json` locally"}
    r = subprocess.run([str(exe), "check", "-"], input=json.dumps(cert), capture_output=True, text=True, timeout=60)
    try:
        return json.loads(r.stdout)
    except json.JSONDecodeError:
        return {"ok": False, "equivalent": None, "error": (r.stdout + r.stderr)[:2000]}


# ----------------------------------------------------------------------------------------------- global operators
# Graph-level transformations for OpenEvolve mutations. Each has an `apply` op of graphs.transform and executable
# precondition checks. status / lean / metrics come from the catalogue entry `catalogue`.
GLOBAL_OPS = [
    {"id": "pipeline", "catalogue": "pipeline", "apply": "pipeline", "relation": "same output delayed by k samples",
     "params": {"edges": "list of [from, to] edges forming a feed-forward cutset", "k": "delays added per cut edge (default 1)",
                "gain": "multiplier 'before' (default) or 'after' the new registers on a cut multiplier branch"},
     "function_metric": "latency"},
    {"id": "unfold", "catalogue": "unfold", "apply": "unfold", "relation": "J-parallel structure, behaviours correspond one-to-one",
     "params": {"J": "unfolding factor ≥ 1"}, "function_metric": "latency"},
    {"id": "transpose", "catalogue": "transpose", "apply": "transpose", "relation": "same response (SISO linear SFG)",
     "params": {}, "function_metric": "latency"},
    {"id": "retime", "catalogue": "retime", "apply": "retime",
     "relation": "same response delayed by r(output) samples (inputs keep r = 0; SFG.retime_iirResponse)",
     "params": {"r": "node id → integer retiming value (inputs must stay 0)"}, "function_metric": "latency"},
    {"id": "nodesplit", "catalogue": "nodesplit", "apply": None, "relation": "same behaviour (split_sol)",
     "params": {}, "function_metric": "latency"},
    {"id": "split", "catalogue": "nodesplit", "apply": "split",
     "relation": "same response: each selected multiplier becomes two stages f₂ ∘ f₁ with m1 + m2 = T_M (node split, GDFG.split_sol); "
                 "a pipelining cut through the first-stage edges then latches between the stages (fine-grain pipelining, Fig. 3.8)",
     "params": {"edges": "multiplier branches [from, to] to split", "m1": "time of the first stage, 0 < m1 < T_M"}, "function_metric": "latency"},
    {"id": "fold", "catalogue": "fold", "apply": "fold",
     "relation": "folded architecture: the same outputs, one sample every N clocks, delayed by r(output) samples (Fold.Folding.folded_correct, retiming for folding)",
     "params": {"N": "folding factor ≥ 1", "sets": "optional {op node: [unit, order]}", "pipelined": "pipelined units (default true)"},
     "function_metric": "latency"},
    {"id": "parallel", "catalogue": "parallel", "apply": "parallel",
     "relation": "L-parallel block filter (plainFFA p, Fig. 3.18(b)): output j of block k is y(pk + j)",
     "params": {"ffa": "plain2 … plain8 (p-parallel); applies to an N-tap direct-form FIR with p | N"}, "function_metric": "function"},
    {"id": "fastfir", "catalogue": "fastfir", "apply": "fastfir",
     "relation": "fast parallel FIR (FFA, Fig. 3.18(c)): output j of block k is y(pk + j)",
     "params": {"ffa": "2 | 3 | 2d (2-FFA, 3-FFA, 2-FFA with H₀ − H₁); applies to an N-tap direct-form FIR with p | N",
                "transposed": "true: the transposed fast filter (DSP.PFA.transpose_valid), default false"}, "function_metric": "function"},
    {"id": "fastconv", "catalogue": "fastfir", "apply": "fastconv",
     "relation": "L-parallel FIR from an L × L fast convolution algorithm (Cook–Toom, Winograd, iterated; FastConv) used as an FFA: "
                 "output j of block k is y(Lk + j) (FastFIR.ffa_correct)",
     "params": {"method": "modified_cook_toom | cook_toom | winograd | modified_winograd | iterated", "L": "block size",
                "points": "optional Cook–Toom points", "moduli": "optional Winograd moduli", "instance": "or a book instance (ex823, ex861, ex841)",
                "block": "inner block size for iterated"}, "function_metric": "function"},
    {"id": "systolic", "catalogue": "systolic", "apply": "systolic",
     "relation": "systolic array of the FIR DG (Ch. 7): the same outputs, a fixed number of samples later (DG.firArray_correct)",
     "params": {"design": "B1 | F | W2 | dualW2 (weights stay, HUE 1)", "d": "or projection vector", "p": "processor vector", "s": "scheduling vector"},
     "function_metric": "array_function"},
    {"id": "archmap", "catalogue": "archmap", "apply": "archmap",
     "relation": "same outputs for every input: a block, or the whole transform, is replaced by an equivalent architecture (Arch.Ctx.replace, Arch.equiv_of_implements)",
     "params": {"rule": "three_mult (any SFG: 4-multiplier 2 × 2 blocks → 3 multipliers, Fig. 9.13(a)) | structure (a DCT or inverse DCT graph, recognised by its exact matrix)",
                "blocks": "three_mult: list of block ids u,v>p,q (default: every block found)",
                "structure": "structure: direct | evenodd | rotators | fig914 | fast"}, "function_metric": "function"},
    {"id": "lookahead", "catalogue": "lookahead", "apply": "lookahead",
     "relation": "same output for every input (exact arithmetic): numerator and denominator multiplied by the same P(z), so the loop holds M registers "
                 "(LookAheadPipe.lookahead_iff); follow with retiming to use them",
     "params": {"method": "clustered (any M) | scattered (M = 2, 4, 8, 16; one section per doubling) | scattered_direct (one section)",
                "M": "registers wanted in the loop, ≥ 2", "values": "optional {a1: 0.5, …}: checks that clustered look-ahead adds no unstable pole"},
     "function_metric": "function"},
    {"id": "expand", "catalogue": "bit_level", "apply": "expand",
     "relation": "same product: every row of the signal-flow graph drawn as its bits, every row adder as full and half adders (Mul.multiplier_correct)",
     "params": {"tree": "array | wallace | dadda (default: array for a chain of rows, wallace for a tree)", "adder": "final adder: ripple | fast"}, "function_metric": "function"},
    {"id": "reduce", "catalogue": "tree_reduce", "apply": "reduce",
     "relation": "same product: the same rows or dots added in another order (rows: Mul.SumTree.multiplies, Mul.horner_correct; dots: Mul.swaps_connect, Mul.conserve)",
     "params": {"tree": "design in full adders: array | wallace | dadda (default: keep)", "adder": "its final adder: ripple | fast (default: keep)",
                "form": "signal-flow graph of rows: chain | horner | tree"}, "function_metric": "function"},
    {"id": "rewire", "catalogue": "wire_swap", "apply": "rewire",
     "relation": "same product: only wires of equal weight changed places (Mul.swaps_connect, Mul.conserve)",
     "params": {"swaps": "list of [wire, wire]; a wire is A<k>.s or A<k>.c (sum or carry of adder A<k>) or the id of a dot",
                "idle": "list of wires that get an idle adder", "remove": "list of idle adders to take out, or \"all\"",
                "goal": "or \"fastest\": the same adders wired for the earliest arrival"}, "function_metric": "function"},
    {"id": "recode", "catalogue": "booth_recode", "apply": "recode",
     "relation": "same product from other partial products; the adder tree is rebuilt for them",
     "params": {"rows": "booth (radix-4 Booth) | and (one row per multiplier bit)"}, "function_metric": "function"},
]
MUL_OPS = ("expand", "reduce", "rewire", "recode")          # binary multipliers (multiplier.py)


def _catalogue() -> dict:
    return {t["id"]: t for t in json.loads(CATALOG.read_text())["transformations"]}


def global_ops() -> list[dict]:
    cat = _catalogue()
    out = []
    for g in GLOBAL_OPS:
        t = cat[g["catalogue"]]
        fm = t.get("metrics", {}).get(g["function_metric"] or "", {})
        proved = t["status"] == "proved" and fm.get("status") == "proved-general"
        out.append({
            "id": g["id"], "scope": "global", "name": t["name"], "status": t["status"],
            "function_status": fm.get("status", "open"), "function_lean": fm.get("lean") or [],
            "apply": g["apply"], "relation": g["relation"], "params": g["params"],
            "preconditions": t.get("precondition"), "lean": t.get("lean", []),
            "metrics": {k: {"formula": m["formula"], "status": m["status"]} for k, m in t.get("metrics", {}).items()},
            "safe": bool(proved and g["apply"]),
            "why_not_safe": None if proved and g["apply"] else (
                "no graph operator on the server (use the term rules)" if not g["apply"] else
                f"behaviour preservation is {fm.get('status', 'not proved')} in Lean (catalogue status {t['status']})"),
        })
    return out


def _checks(op: str, graph: dict, params: dict, t_mult: float = 2.0, t_add: float = 1.0) -> list[dict]:
    if graph.get("kind") == "folded":
        return [{"id": "not_folded", "ok": False, "detail": "a folded architecture is final here; go back to the design before folding"}]
    import multiplier
    import mulword
    if op in MUL_OPS:
        if op == "expand" or mulword.is_word(graph):
            return mulword.checks(op, graph, params)
        return multiplier.checks(op, graph, params)
    if op == "fold":
        if multiplier.is_bitlevel(graph):
            return [{"id": "bit_cells", "ok": False, "detail": "folding shares word-level multipliers and adders; sharing the full adders of a bit-level multiplier is not available yet"}]
        import folding
        p = folding.plan(graph, int(params.get("N", 2)), params.get("sets"), bool(params.get("pipelined", True)), t_mult, t_add)
        return p["checks"]
    kind, nodes, edges = graphs._norm(graph)
    ins = [n["id"] for n in nodes if n.get("op") == "input"]
    outs = [n["id"] for n in nodes if n.get("op") == "output"]
    c = []
    if op == "transpose":
        c.append({"id": "sfg", "ok": kind == "sfg", "detail": f"kind is {kind}; transposition is proved for SFGs"})
        c.append({"id": "siso", "ok": len(ins) == 1 and len(outs) == 1,
                  "detail": f"{len(ins)} input(s), {len(outs)} output(s); SFG.transpose_response needs one of each"})
        into_in = [f"{e['from']}→{e['to']}" for e in edges if e["to"] in ins]
        out_of_out = [f"{e['from']}→{e['to']}" for e in edges if e["from"] in outs]
        c.append({"id": "source", "ok": not into_in, "detail": "no branch enters the input node (hsrc)" + (f": {into_in}" if into_in else "")})
        c.append({"id": "sink", "ok": not out_of_out, "detail": "no branch leaves the output node (hsink)" + (f": {out_of_out}" if out_of_out else "")})
    elif op == "pipeline":
        cut = {(str(a), str(b)) for a, b in (params.get("edges") or [])}
        found = {(e["from"], e["to"]) for e in edges}
        c.append({"id": "cut_given", "ok": bool(cut), "detail": f"{len(cut)} cut edge(s)"})
        missing = sorted(cut - found)
        c.append({"id": "edges_exist", "ok": not missing, "detail": "all cut edges are graph edges" + (f"; missing {missing}" if missing else "")})
        S, err = graphs.cutset_side(nodes, edges, cut & found)
        c.append({"id": "feed_forward", "ok": bool(cut) and not missing and err is None,
                  "detail": err or "removing the cut separates a tail side S from the heads; every edge leaving S is cut, none comes back (FeedForward S)"})
        bad_in = [v for v in ins if v not in S]
        bad_out = [v for v in outs if v in S]
        c.append({"id": "io_sides", "ok": not bad_in and not bad_out,
                  "detail": "inputs on the tail side, outputs on the head side (hin, hout of SFG.pipeline_response)" +
                            (f"; inputs not in S: {bad_in}" if bad_in else "") + (f"; outputs in S: {bad_out}" if bad_out else "")})
        k = int(params.get("k", 1))
        c.append({"id": "k_positive", "ok": k >= 1, "detail": f"k = {k}"})
        g = params.get("gain", "before")
        c.append({"id": "gain_position", "ok": g in ("before", "after"),
                  "detail": f"multipliers on cut branches {g} the new registers (gain·z⁻ᵏ = z⁻ᵏ·gain, DSP.gain_delay_comm: same function, only the timing differs)"})
    elif op == "split":
        sel = [(str(a), str(b)) for a, b in (params.get("edges") or [])]
        by = {(e["from"], e["to"]): e for e in edges}
        c.append({"id": "edges_given", "ok": bool(sel), "detail": f"{len(sel)} multiplier branch(es) selected"})
        missing = [f"{a}→{b}" for a, b in sel if (a, b) not in by]
        c.append({"id": "edges_exist", "ok": not missing, "detail": "all selected branches are graph edges" + (f"; missing {missing}" if missing else "")})
        notm = [f"{a}→{b}" for a, b in sel if (a, b) in by and (by[(a, b)].get("stage") or not (
            by[(a, b)]["multiplier"] if isinstance(by[(a, b)].get("multiplier"), bool) else not graphs._is_unit_gain(by[(a, b)]["gain"])))]
        c.append({"id": "multipliers", "ok": not notm, "detail": "every selected branch is a multiplier that is not split yet" + (f"; not: {notm}" if notm else "")})
        m1 = float(params.get("m1", t_mult / 2))
        c.append({"id": "stage_times", "ok": 0 < m1 < t_mult,
                  "detail": f"T₁ + T₂ = T_M with both stages > 0: {m1:g} + {t_mult - m1:g} = {t_mult:g} u.t. (precondition of GDFG.split, timing)"})
    elif op == "unfold":
        J = int(params.get("J", 2))
        c.append({"id": "J_positive", "ok": J >= 1, "detail": f"J = {J}"})
    elif op in ("fastfir", "parallel"):
        taps = graphs.fir_taps(graph)
        c.append({"id": "fir_direct", "ok": taps is not None, "detail": "the graph is an N-tap FIR in direct form (DSP.firDirectSFG)"})
        F = str(params.get("ffa", "2" if op == "fastfir" else "plain2"))
        if op == "parallel" and not F.startswith("plain"):
            F = f"plain{F}"
        tab = graphs.ffa_tables().get(F)
        c.append({"id": "ffa_valid", "ok": tab is not None, "detail": f"FFA {F}: table checked by Lean FFA.check (fig318.json)"})
        if taps is not None and tab is not None:
            c.append({"id": "block_divides", "ok": len(taps) % tab["p"] == 0, "detail": f"p = {tab['p']} divides N = {len(taps)}"})
    elif op == "fastconv":
        import fastconv
        taps = graphs.fir_taps(graph)
        c.append({"id": "fir_direct", "ok": taps is not None, "detail": "the graph is an N-tap FIR in direct form (DSP.firDirectSFG)"})
        try:
            F = fastconv.algorithm_for(params)
        except (fastconv.FCError, ValueError, TypeError) as e:
            c.append({"id": "algorithm", "ok": False, "detail": str(e)})
            return c
        bad = fastconv.check(F)
        c.append({"id": "algorithm_valid", "ok": not bad, "detail": f"{F.get('method')} {F['N']} × {F['L']}, {F['mults']} multiplications: "
                  + ("trilinear identity FC.Valid holds (FastConv)" if not bad else "; ".join(bad[:3]))})
        T, why = fastconv.to_ffa(F)
        c.append({"id": "integer_table", "ok": T is not None, "detail": why or "integer pre- and post-additions: an FFA table"})
        if T is not None:
            fb = fastconv.ffa_check(T)
            c.append({"id": "ffa_valid", "ok": not fb, "detail": "FFA.check holds (FastFIR.ffa_correct applies)" if not fb else "; ".join(fb[:3])})
            if taps is not None:
                c.append({"id": "block_divides", "ok": len(taps) % T["p"] == 0, "detail": f"L = {T['p']} divides N = {len(taps)}"})
    elif op == "systolic":
        import dependence
        taps = graphs.fir_taps(graph)
        c.append({"id": "fir_direct", "ok": taps is not None, "detail": "the graph is an N-tap FIR in direct form (its DG is Fig. 7.2)"})
        try:
            ck, _ = dependence.array_checks(len(taps or []), params.get("design") or None, params.get("d"), params.get("p"), params.get("s"))
        except (dependence.DGError, ValueError, TypeError) as e:
            ck = [{"id": "mapping", "ok": False, "detail": str(e)}]
        c += ck
    elif op == "archmap":
        import dct
        c += dct.checks(graph, params)
    elif op == "lookahead":
        import lookahead
        c += lookahead.checks(graph, params)
    elif op == "retime":
        r = {str(k): int(v) for k, v in (params.get("r") or {}).items()}
        ids = {n["id"] for n in nodes}
        c.append({"id": "nodes_exist", "ok": set(r) <= ids, "detail": "every retimed node exists"})
        bad = [f"{e['from']}→{e['to']}" for e in edges if e["delay"] + r.get(e["to"], 0) - r.get(e["from"], 0) < 0]
        c.append({"id": "legal", "ok": not bad, "detail": "w_r(e) = w(e) + r(V) − r(U) ≥ 0 on every edge" + (f"; negative on {bad[:8]}" if bad else "")})
        ins = [n["id"] for n in nodes if n.get("op") == "input"]
        moved = [v for v in ins if r.get(v, 0) != 0]
        c.append({"id": "inputs_fixed", "ok": not moved, "detail": "r(input) = 0 (hypothesis of SFG.retime_iirResponse; the output is then delayed by r(output))" + (f"; moved inputs: {moved}" if moved else "")})
    if op in ("pipeline", "retime") and multiplier.is_bitlevel(graph) and (up := multiplier.startup_check(graph)):
        c.append(up)
    return c


def _apply_algorithm(op: str, graph: dict, params: dict) -> dict:
    """The graphs of the Ch. 7 / Ch. 8 steps (preconditions already checked by _checks)."""
    if op == "archmap":
        import dct
        return dct.apply(graph, params)
    if op == "lookahead":
        import lookahead
        return lookahead.apply(graph, params)
    if op in MUL_OPS:
        import multiplier
        import mulword
        return (mulword if mulword.is_word(graph) else multiplier).apply(op, graph, params)
    taps = graphs.fir_taps(graph)
    if op == "fastconv":
        import fastconv
        F = fastconv.algorithm_for(params)
        T, _ = fastconv.to_ffa(F)
        label = params.get("instance") or f"{F.get('method')} {T['p']} × {T['p']}"
        return graphs.ffa_graph(T, len(taps) // T["p"], f"fast FIR from {label} ({T['m']} sub-filters, {len(taps)} taps)", taps)
    import dependence
    _, (d, p, s) = dependence.array_checks(len(taps), params.get("design") or None, params.get("d"), params.get("p"), params.get("s"))
    name = f"systolic array {params.get('design')}" if params.get("design") else ""
    return dependence.systolic_fir_graph(taps, d, p, s, (name + f" ({len(taps)} taps)") if name else "")


def apply_global(op: str, graph: dict, params: dict | None = None, analyze: bool = True,
                 t_mult: float = 2.0, t_add: float = 1.0) -> dict:
    params = params or {}
    import mulword
    if mulword.is_word(graph):
        t_mult = 0.0            # a "multiplier" is a row of AND gates here, whose time the book leaves out (p. 494)
    meta = next((g for g in global_ops() if g["id"] == op), None)
    if meta is None:
        return {"error": f"unknown global operator {op!r}; use one of " + ", ".join(g["id"] for g in GLOBAL_OPS)}
    if not meta["apply"]:
        return {"op": op, "valid": False, "safe": False, "checks": [], "error": meta["why_not_safe"]}
    try:
        checks = _checks(op, graph, params, t_mult, t_add)
    except graphs.GraphError as e:
        return {"op": op, "valid": False, "safe": meta["safe"], "checks": [], "error": str(e)}
    valid = all(c["ok"] for c in checks)
    out = {"op": op, "valid": valid, "safe": meta["safe"] and valid, "status": meta["status"],
           "function_status": meta["function_status"], "lean": meta["function_lean"], "relation": meta["relation"],
           "checks": checks, "metrics": meta["metrics"]}
    if valid:
        try:
            g2 = _apply_algorithm(op, graph, params) if op in ("fastconv", "systolic", "archmap", "lookahead", *MUL_OPS) else \
                graphs.transform(graph, meta["apply"], **({**params, "t_mult": t_mult} if op == "split" else {**params, "t_mult": t_mult, "t_add": t_add} if op == "fold" else params))
        except graphs.GraphError as e:
            return {**out, "valid": False, "safe": False, "error": str(e)}
        out["graph"] = g2
        if analyze:
            out["before"] = graphs.analyze(graph, t_mult, t_add)["values"]
            out["after"] = graphs.analyze(g2, t_mult, t_add)["values"]
    return out


def _arrivals(graph: dict, t_mult: float, t_add: float) -> dict:
    """Latest zero-delay arrival time at every node (the quantity whose maximum is the critical path, Parhi §2.3)."""
    d = graphs.to_dfg(graph, t_mult, t_add)
    t = {n["id"]: float(n.get("time", 0)) for n in d["nodes"]}
    preds: dict = {n["id"]: [] for n in d["nodes"]}
    first: dict = {}
    for e in d["edges"]:
        if not e.get("delay"):
            preds[e["to"]].append((e["from"], float(e.get("wait", 0) or 0)))
        elif e.get("wait"):
            first[e["to"]] = max(first.get(e["to"], 0.0), float(e["wait"]))
    arr: dict = {}

    def go(v, depth=0):
        if v in arr:
            return arr[v]
        if depth > 5000:
            raise graphs.GraphError("zero-delay loop")
        arr[v] = t[v] + max([first.get(v, 0.0), *(go(u, depth + 1) + wait for u, wait in preds[v])])
        return arr[v]
    for v in t:
        go(v)
    return arr


def arrival_cuts(graph: dict, t_mult: float = 2.0, t_add: float = 1.0) -> list[tuple[str, dict, str]]:
    """The arrival-time cutsets S = {v : arrival(v) <= tau}, one per distinct arrival time, as pipeline steps.
    A bit-level multiplier is cut between its reduction stages instead."""
    import multiplier
    if multiplier.is_bitlevel(graph):
        return multiplier.stage_cuts(graph)
    kind, nodes, edges = graphs._norm(graph)
    try:
        arr = _arrivals(graph, t_mult, t_add)
    except graphs.GraphError:
        return []
    ids, cands, seen = [n["id"] for n in nodes], [], set()
    outs = {n["id"] for n in nodes if n.get("op") == "output"}
    for tau in sorted({arr[v] for v in ids if v not in outs and arr.get(v, 0) > 0}):
        S = {v for v in ids if arr.get(v, 0) <= tau}
        cut = tuple(sorted({(e["from"], e["to"]) for e in edges if e["from"] in S and e["to"] not in S}))
        if cut and cut not in seen:
            seen.add(cut)
            cands.append(("pipeline", {"edges": [list(c) for c in cut], "k": 1}, f"pipeline cut after t = {tau:g} u.t. ({len(cut)} edges)"))
    return cands


def neighbours(graph: dict, t_mult: float = 2.0, t_add: float = 1.0, max_nodes: int = 600) -> dict:
    """Systematic one-step exploration: every global operator with a systematic set of parameters, applied to `graph`
    with the same validity checks as apply_global (so each valid result carries its Lean theorems), plus its metrics.
    Pipeline cuts are the arrival-time cutsets S = {v : arrival(v) <= tau} (one per distinct arrival time), the
    systematic family that splits the critical path (Parhi §3.2); retiming for the shortest clock is §4.4.2 (retiming.py)."""
    if graph.get("kind") == "folded":
        raise graphs.GraphError("a folded architecture is final here; explore from the design before folding")
    before = graphs.analyze(graph, t_mult, t_add)["values"]
    import multiplier
    bitlevel = multiplier.is_bitlevel(graph)
    cands: list[tuple[str, dict, str]] = [] if bitlevel else [("transpose", {}, "transpose")]
    if bitlevel:
        cands += multiplier.options(graph)
    import mulword
    cands += mulword.options(graph)
    nm = before.get("multipliers") or 0
    for N in () if bitlevel else sorted({2, 4, nm} - {0, 1}):
        cands.append(("fold", {"N": N}, f"fold N = {N} (folding sets in ASAP order)"))
    for J in (2, 3, 4):
        cands.append(("unfold", {"J": J}, f"unfold J = {J}"))
    if graphs.fir_taps(graph) is not None:
        for L in (2, 3, 4):
            cands.append(("parallel", {"ffa": f"plain{L}"}, f"{L}-parallel (plain block)"))
        for f in ("2", "3"):
            cands.append(("fastfir", {"ffa": f}, f"fast FIR {f}-parallel (FFA)"))
    import dct
    if dct.find_blocks(graph):
        cands.append(("archmap", {"rule": "three_mult"}, "3-multiplier form of every 2 × 2 block (Fig. 9.13(a))"))
    who = dct.identify(graph)
    if who["ok"]:
        for e in dct.entries(who["N"]):
            cands.append(("archmap", {"rule": "structure", "structure": e["structure"]}, f"map to: {e['name']}"))
    import lookahead        # scattered only: it never adds an unstable pole, whatever the coefficients
    cands += [("lookahead", p, f"look-ahead: {label}") for p, label in lookahead.options(graph) if p["method"] == "scattered"]
    import retiming
    clock = before.get("critical_path") or 0
    for k in (0, 1, 2):
        s = retiming.shortest_clock(graph, t_mult, t_add, k)
        if s and s[1] and s[0] < clock - 1e-9:
            clock = s[0]
            cands.append(("retime", {"r": s[1]}, "retime for the shortest clock" + (f", output {k} sample{'s' if k > 1 else ''} later" if k else "")))
    cands += arrival_cuts(graph, t_mult, t_add)
    out = []
    for op, params, label in cands:
        r = apply_global(op, graph, params, False, t_mult, t_add)
        item = {"op": op, "params": params, "label": label, "valid": bool(r.get("valid")), "safe": bool(r.get("safe")),
                "checks": r.get("checks", []), "lean": r.get("lean", []), "relation": r.get("relation"), "error": r.get("error")}
        g2 = r.get("graph")
        if item["valid"] and g2 is not None:
            if len(g2["nodes"]) > max_nodes:
                item.update(valid=False, error=f"result has {len(g2['nodes'])} nodes (limit {max_nodes})")
            else:
                item["graph"] = g2
                item["after"] = graphs.analyze(g2, t_mult, t_add)["values"]
        out.append(item)
    return {"before": before, "candidates": out}
