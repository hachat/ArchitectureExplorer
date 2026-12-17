"""Toy evolutionary DSE search over the KB's own global operators, writing the dspkb-run 1.x format (Lean tab X15).

Only for demonstrating the run viewer: real experiments run in the DSE project and call the KB. Mutations are the global
operators of the rule set (rules.apply_global, the same validity checks and Lean names as MCP apply_global_rewrite);
fitness = ppa.run in intrinsic mode (target-independent). Deterministic for a given seed.
Used by tools/demo_run.py (the checked-in demo runs) and POST /api/runs/demo (any N from the viewer).
"""
from __future__ import annotations

import json
import random
from datetime import date

import api_contract
import graphs as G
import ppa as PPA
import rules as RULES

FORMAT_VERSION = "1.0"
LIMITS = {"taps": 64, "generations": 20, "population": 10}


def topo(g: dict) -> list[str]:
    ids = [n["id"] for n in g["nodes"]]
    indeg = {i: 0 for i in ids}
    for e in g["edges"]:
        indeg[e["to"]] += 1
    order, ready = [], [i for i in ids if indeg[i] == 0]
    while ready:
        v = ready.pop(0)
        order.append(v)
        for e in g["edges"]:
            if e["from"] == v:
                indeg[e["to"]] -= 1
                if indeg[e["to"]] == 0:
                    ready.append(e["to"])
    return order if len(order) == len(ids) else []


def mutations(g: dict, rnd: random.Random) -> list[tuple[str, dict]]:
    ms: list[tuple[str, dict]] = [("transpose", {})]
    order = topo(g)
    if order:
        for _ in range(4):
            cut = rnd.randint(1, len(order) - 1)
            S = set(order[:cut])
            edges = [[e["from"], e["to"]] for e in g["edges"] if e["from"] in S and e["to"] not in S]
            if edges:
                ms.append(("pipeline", {"edges": edges, "k": 1}))
    inputs = [n for n in g["nodes"] if n.get("op") == "input"]
    if len(inputs) == 1:
        ms += [("unfold", {"J": 2}), ("unfold", {"J": 3})]
    taps = G.fir_taps(g)
    if taps:  # fast FIR / plain block-parallel restructuring of a direct-form FIR (Lean FastFIR.ffa_correct)
        for f in ("2", "3"):
            if len(taps) % int(f) == 0:
                ms += [("fastfir", {"ffa": f})] * 2
        for p in (2, 3, 4):
            if len(taps) % p == 0:
                ms.append(("parallel", {"ffa": f"plain{p}"}))
    inner = [n["id"] for n in g["nodes"] if n.get("op") not in ("input", "output")]
    for _ in range(3):
        if inner:
            ms.append(("retime", {"r": {rnd.choice(inner): rnd.choice([-1, 1])}}))
    return ms


def run(taps: list, generations: int = 10, pop: int = 6, seed: int = 7, max_nodes: int = 400,
        generator: str = "tools/demo_run.py (toy search for the viewer demo)") -> dict:
    rnd = random.Random(seed)
    g0 = G.fir_sfg(taps, "direct")
    archive: list[dict] = []
    seen: set[str] = set()

    def key(g: dict) -> str:
        return json.dumps(sorted((e["from"], e["to"], e.get("delay", 0), str(e.get("gain", 1))) for e in g["edges"]))

    def add(g: dict, gen: int, parent: str | None, op: str | None, params: dict | None, lean: list[str], relation: str | None):
        k = key(g)
        if k in seen:
            return None
        seen.add(k)
        an = G.analyze(g)
        c = {"id": f"c{len(archive)}", "gen": gen, "parent": parent, "op": op, "params": params or {}, "lean": lean,
             "relation": relation, "graph": g, "intrinsics": PPA.intrinsics_of_graph(g)["intrinsics"],
             "analysis": {"critical_path_nodes": an["details"]["critical_path_nodes"], "critical_path_ut": an["values"]["critical_path"],
                          "inputs": an["details"]["inputs"], "outputs": an["details"]["outputs"]}}
        archive.append(c)
        return c

    add(g0, 0, None, None, None, ["DSP.firDirectSFG_correct"], "the specification (direct form)")
    gens = []
    for gen in range(generations + 1):
        if gen > 0:
            front = [c for c in archive if c.get("pareto_at", {}).get(str(gen - 1))]
            parents = front + rnd.sample(archive, min(2, len(archive)))
            made = 0
            tries = 0
            while made < pop and tries < 60:
                tries += 1
                p = rnd.choice(parents)
                op, params = rnd.choice(mutations(p["graph"], rnd))
                out = RULES.apply_global(op, p["graph"], params, True)
                if not out.get("valid") or "graph" not in out:
                    continue
                if len(out["graph"]["nodes"]) > max_nodes:
                    continue
                c = add(out["graph"], gen, p["id"], op, params, out.get("lean", []), out.get("relation"))
                if c:
                    c["safe"] = out.get("safe")
                    c["checks"] = [{"id": k["id"], "ok": k["ok"], "detail": k["detail"]} for k in out.get("checks", [])]
                    made += 1
        # evaluate the whole archive so far (intrinsic, target-independent) and mark the front of this generation
        res = PPA.run({"candidates": [{"name": c["id"], "intrinsics": c["intrinsics"]} for c in archive]})
        for c, r in zip(archive, res["candidates"]):
            c["objectives"] = r["objectives"]
            c.setdefault("pareto_at", {})[str(gen)] = r["pareto"]
            c.setdefault("cost_at", {})[str(gen)] = r["cost"]
        gens.append({"gen": gen, "evaluated": len(archive), "front": res["front"], "best": res["best"]})
    best = gens[-1]["best"]
    lineage, cur = [], next(c for c in archive if c["id"] == best)
    while cur:
        lineage.append(cur["id"])
        cur = next((c for c in archive if c["id"] == cur["parent"]), None)
    # every candidate keeps its graph: the viewer links, draws and re-verifies each design
    return {
        "format": "dspkb-run", "format_version": FORMAT_VERSION,
        "created": date.today().isoformat(), "generator": generator,
        "kb": {"api_version": api_contract.API_VERSION, "rules_source_sha256": RULES.load().get("source_sha256"),
               "operators": sorted({c["op"] for c in archive if c["op"]})},
        "problem": {"name": f"{len(taps)}-tap FIR" + (f", h = {taps}" if all(isinstance(t, (int, float)) for t in taps) else " (symbolic taps h0…h" + str(len(taps) - 1) + ")"), "function": f"{len(taps)}-tap FIR", "start": "c0"},
        "objective": {"mode": "intrinsic", "keys": list(PPA.ABS_KEYS), "weights": {k: 1.0 for k in PPA.ABS_KEYS}, "reference": "first",
                      "reference_values": archive[0]["objectives"],
                      "lean": ["DSP.PPA.absObj", "DSP.PPA.IntrDominates", "DSP.PPA.intrLe_sound", "DSP.PPA.weighted_min_pareto"]},
        "generations": gens,
        "candidates": archive,
        "winner": {"id": best, "lineage": list(reversed(lineage)), "certified": None,
                   "note": "behaviour of every step is covered by the Lean theorems listed per candidate (apply_global_rewrite checks); "
                           "certify_rewrites replays term-level rewrites when the DSE uses the rule IR"},
    }




def demo(body: dict) -> dict:
    """POST /api/runs/demo: {taps: N or [h0, h1, ...], generations?, population?, seed?} -> a dspkb-run file."""
    t = body.get("taps", 8)
    if isinstance(t, list):
        taps = t
    else:
        n = int(t)
        if not 1 <= n <= LIMITS["taps"]:
            raise ValueError(f"taps must be 1..{LIMITS['taps']}")
        taps = [f"h{i}" for i in range(n)]
    if not 1 <= len(taps) <= LIMITS["taps"]:
        raise ValueError(f"1..{LIMITS['taps']} taps")
    gens = int(body.get("generations", 12)); pop = int(body.get("population", 8)); seed = int(body.get("seed", 7))
    if not 1 <= gens <= LIMITS["generations"] or not 1 <= pop <= LIMITS["population"]:
        raise ValueError(f"generations 1..{LIMITS['generations']}, population 1..{LIMITS['population']}")
    return run(taps, gens, pop, seed, generator=f"POST /api/runs/demo (toy search, seed {seed}, run on request)")
