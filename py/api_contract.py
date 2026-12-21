"""The versioned API contract of the DSP knowledge base: REST (/api/*), MCP tools, and the JSON data files.

This module is the single source for
  app/static/api/openapi.json          OpenAPI 3.1 spec of every HTTP route (served at /api/openapi.json)
  app/static/api/mcp-tools.json        MCP tool reference: name, description, input and output JSON Schemas
  app/static/api/schemas/*.schema.json JSON Schemas of transformations.json, errata.json, ontology.json, graph JSON
Regenerate with `python tools/api_check.py --write`; `python tools/api_check.py` (CI) fails when the files are stale,
when a route or tool exists without a spec entry (or the reverse), or when a data file does not match its schema.

Versioning (semantic, see docs/API.md):
  MAJOR  a field, route, tool or parameter is removed or renamed, or its meaning/type changes
  MINOR  something is added (field, route, tool, optional parameter, enum value)
  PATCH  fixes and data updates that keep every shape
Deprecated items stay for at least one MINOR release, are listed in DEPRECATIONS with their replacement and
removal version, and are only removed in the next MAJOR.
"""
from __future__ import annotations

API_VERSION = "2.7.0"

CHANGELOG = [
    {"version": "2.7.0", "date": "2026-12-21",
     "changes": ["MCP `dependence_graph` / POST /api/dg: dependence graphs (Parhi §1.4.4, Ch. 7; lean/DspKb/Dependence.lean). "
                 "{taps, samples} → the regular FIR DG (Fig. 7.2); with design (B1, B2, F, R1, R2, dualR2, W1, W2, dualW2, ex741) or "
                 "d, p, s → the linear systolic mapping (feasibility 7.2/7.3, HUE, edge mapping with reversal, processors, times, array); "
                 "{graph, iterations} → the DG of any SFG/DFG unrolled over iterations with an ASAP schedule. Additive."]},
    {"version": "2.6.0", "date": "2026-12-21",
     "changes": ["pipeline (global op and /api/graph/transform) takes an optional param gain: 'before' (default, unchanged behaviour) or "
                 "'after': on a cut multiplier branch the multiplier comes before or after the new registers; the branch records it in "
                 "the optional edge field delay_first (registers before the multiplier). Same function (DSP.gain_delay_comm), different "
                 "critical path. Transposition flips delay_first. Additive."]},
    {"version": "2.5.0", "date": "2026-12-17",
     "changes": ["global operator and transformation `fold` (POST /api/rules/global op `fold`, params {N, sets?, pipelined?}; "
                 "/api/graph/transform op `fold`): folding (Parhi Ch. 6, Fold.Folding.folded_correct) with retiming for folding "
                 "(6.5) by Bellman–Ford; returns a graph of kind 'folded' (units, folded edges with D_F registers and switch times, "
                 "latency, unit and minimum registers); /api/graph/analyze accepts it (metric folding_factor). Additive."]},
    {"version": "2.4.0", "date": "2026-12-17",
     "changes": ["Global operator split (MCP apply_global_rewrite / POST /api/rules/global op 'split', params {edges, m1}): splits "
                 "multiplier branches into two stages with m1 + m2 = T_M (node split, GDFG.split_sol), the first step of fine-grain "
                 "pipelining; graphs carry optional edge fields time and stage, and the analyzer counts a split multiplier once. Additive."]},
    {"version": "2.3.0", "date": "2026-12-17",
     "changes": ["MCP explore_rewrites / POST /api/rules/neighbours {graph, t_mult?, t_add?}: systematic one-step exploration "
                 "(every global operator with a systematic parameter set, incl. pipelining at every arrival-time cutset), each "
                 "result checked like apply_global_rewrite and returned with its metrics and graph. Additive."]},
    {"version": "2.2.0", "date": "2026-12-17",
     "changes": ["POST /api/runs/demo {taps: N | [h...], generations?, population?, seed?}: runs the toy demo search on request "
                 "and returns a dspkb-run file (any N up to 64), so the run viewer is not limited to the checked-in runs. "
                 "Demo runs for 8 and 12 taps added. Additive."]},
    {"version": "2.1.0", "date": "2026-12-17",
     "changes": ["DSE run file format dspkb-run 1.x (schema run.schema.json): what a DSE tool writes so the KB's run viewer "
                 "(Lean tab X15) can replay it; demo run at /static/runs/demo-fir4.json, list at /static/runs/index.json. Additive."]},
    {"version": "2.0.0", "date": "2026-12-17",
     "changes": ["BREAKING (ppa_evaluate, POST /api/ppa, released 1.4.0 the same day): the default is now mode 'intrinsic', "
                 "target-independent: objectives are the graph's intrinsics (mults, adds, regs, io, *_per_sample, "
                 "cp_*_per_sample; Lean DSP.PPA.absObj), Pareto by DSP.PPA.IntrDominates, weights/budgets keyed by those names. "
                 "New mode 'relative': P, T, A relative to a baseline candidate from technology ratios only "
                 "(ratios {TM_TA, CM_CA, CR_CA, CIO_CA, AM_AA, AR_AA, AIO_AA, Vt_V0}, baseline; Lean relative_invariant); chosen "
                 "automatically when ratios or sample_period is given. The absolute technology model of 1.4.0 is mode 'target' "
                 "(chosen when technology is given). Responses gain mode, objective_keys and units; technology only in target mode, "
                 "baseline and ratios in relative mode."]},
    {"version": "1.4.0", "date": "2026-12-17",
     "changes": ["PPA cost model (Lean DSP.PPA, lean/DspKb/PPA.lean): POST /api/ppa evaluates candidate designs (algorithmic "
                 "intrinsics or SFG/DFG graphs) for power, sample period and area under a parametric technology, optional "
                 "fixed sample period with supply-voltage scaling, data-rate limit, budgets, and returns the Pareto front plus "
                 "the weighted-cost ranking; GET /api/ppa/model gives intrinsics, parameters, formulas and Lean names; MCP "
                 "tools ppa_evaluate and ppa_model; app/static/api/ppa.json is generated from Lean (rules_export) and /healthz "
                 "checks it. Additive."]},
    {"version": "1.3.0", "date": "2026-12-17",
     "changes": ["Transformation catalogue: new optional field iir = {verdict: valid | valid-restricted | invalid | not-applicable | open, "
                 "note, lean} per transformation (validity on recursive/IIR graphs, Lean IIR.lean); retime is now status proved "
                 "(Retiming.lean) with metrics delays, path_delays, loop_delays, iteration_bound, critical_path, multipliers. Additive."]},
    {"version": "1.2.0", "date": "2026-12-16",
     "changes": ["Area metric: analyze_graph returns values.area = A_M·multipliers + A_A·adders + A_R·delays (Lean DSP.Area.area), "
                 "new optional parameters area_mult, area_add, area_reg (defaults W², W, W) and parameters.area_model; rules export gains "
                 "area_delta per rule; catalogue gains area metrics (fastfir, parallel, pipeline, transpose). Additive."]},
    {"version": "1.1.0", "date": "2026-12-16",
     "changes": ["Rewrite rules for e-graph / OpenEvolve DSE, generated from Lean (lean/DspKb/Rules.lean, `lake exe dspkb-rules`): "
                 "GET /api/rules (?format=egglog, ?kind=, ?safe_only=1), POST /api/rules/certify (Lean replay of a rewrite "
                 "certificate), POST /api/rules/global (global graph operators with validity checks); MCP tools list_rewrite_rules, "
                 "certify_rewrites, apply_global_rewrite; schemas rules and certificate; /healthz also fails when the rules export "
                 "does not match the deployed Lean sources. Fix: pipeline (transform_graph) now rejects a cut that does not separate the graph. "
                 "Otherwise additive."]},
    {"version": "1.0.0", "date": "2026-12-16",
     "changes": ["First versioned contract: OpenAPI spec, MCP tool reference, JSON Schemas for the catalogue, errata and "
                 "ontology, /api/version, X-KB-API-Version header; analyze_graph gains evidence + min_status, transform_graph gains "
                 "evidence + catalogue (additive). Existing fields unchanged."]},
]

# Items scheduled for removal: {"item": ..., "since": "1.x.0", "removal": "2.0.0", "use_instead": ...}
DEPRECATIONS: list[dict] = []

# ---------------------------------------------------------------- JSON Schemas of the data files

_BOOKREF = {"type": "object", "required": ["printed", "pdf"],
            "properties": {"printed": {"type": "integer"}, "pdf": {"type": "integer", "description": "page of the scanned PDF"},
                           "what": {"type": "string"}, "section": {"type": "string"}, "quote": {"type": "string"}}}
_LEAN_NAMES = {"type": "array", "items": {"type": "string"},
               "description": "Lean 4 names relative to namespace DSP (e.g. FastFIR.ffa_correct); every one is checked to exist"}
_STATUS_LEVEL = {"enum": ["proved-general", "proved-FIR", "proved-example", "construction", "book", "tested", "open"]}

METRIC_SCHEMA = {
    "type": "object", "required": ["formula", "status"],
    "properties": {
        "formula": {"type": "string", "description": "delta or value as a formula in input-graph parameters"},
        "status": _STATUS_LEVEL, "lean": _LEAN_NAMES, "note": {"type": "string"},
        "fir": {"type": "object", "required": ["formula", "status"],
                "properties": {"formula": {"type": "string"}, "status": _STATUS_LEVEL, "lean": _LEAN_NAMES}},
        "example": {"type": "object", "required": ["value"],
                    "properties": {"value": {"type": "string", "description": "one book instance, never a general claim"},
                                   "lean": _LEAN_NAMES}},
    },
}

TRANSFORMATION_SCHEMA = {
    "type": "object",
    "required": ["id", "name", "onto", "status", "level", "parameters", "precondition", "preserves", "lean", "book", "techniques", "metrics"],
    "properties": {
        "id": {"type": "string", "pattern": "^[a-z0-9_]+$", "description": "stable key"},
        "name": {"type": "string"}, "onto": {"type": "string", "description": "ontology concept id"},
        "status": {"enum": ["proved", "partial", "planned"]},
        "level": {"type": "array", "items": {"type": "string"}},
        "parameters": {"type": "array", "items": {"type": "object", "required": ["name", "meaning"],
                                                    "properties": {"name": {"type": "string"}, "meaning": {"type": "string"}}}},
        "precondition": {"type": "string"},
        "preserves": {"type": "object", "required": ["function"]},
        "lean": _LEAN_NAMES,
        "book": {"type": "array", "items": _BOOKREF},
        "techniques": {"type": "array", "items": {"type": "string", "pattern": "^T[0-9]{3}$"}},
        "examples": {"type": "array", "items": {"type": "string"}},
        "variants": {"type": "array", "items": {"type": "object", "required": ["system", "lean", "hardware"]}},
        "metrics": {"type": "object", "additionalProperties": METRIC_SCHEMA},
        "pending": {"type": "string"},
        "iir": {"type": "object", "required": ["verdict", "note", "lean"],
                "description": "validity on recursive (IIR) graphs, backed by Lean (IIR.lean, Retiming.lean)",
                "properties": {"verdict": {"enum": ["valid", "valid-restricted", "invalid", "not-applicable", "open"]},
                               "note": {"type": "string"}, "lean": _LEAN_NAMES}},
    },
}

TRANSFORMATIONS_FILE_SCHEMA = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "schemas/transformations.schema.json", "title": "Structure-to-structure transformation catalogue",
    "type": "object", "required": ["about", "parameters", "status_levels", "transformations"],
    "properties": {"about": {"type": "string"},
                   "parameters": {"type": "object", "additionalProperties": {"type": "string"}},
                   "status_levels": {"type": "object", "additionalProperties": {"type": "string"}},
                   "transformations": {"type": "array", "items": TRANSFORMATION_SCHEMA}},
}

ERRATUM_SCHEMA = {
    "type": "object", "required": ["id", "title", "kind", "status", "book", "claim", "concern", "resolution", "evidence", "concepts"],
    "properties": {
        "id": {"type": "string", "pattern": "^E[0-9]{2,}$"}, "title": {"type": "string"},
        "kind": {"enum": ["erratum", "rounding", "assumption", "ambiguity", "pending", "source-defect"]},
        "status": {"enum": ["resolved-in-kb", "open"]},
        "book": {"type": "array", "items": {**_BOOKREF, "required": ["printed", "pdf", "quote"]}},
        "claim": {"type": "string"}, "concern": {"type": "string"}, "resolution": {"type": "string"},
        "evidence": {"type": "array", "items": {"type": "object", "required": ["lean", "what"],
                                                 "properties": {"lean": {"type": "string"}, "what": {"type": "string"}}}},
        "concepts": {"type": "array", "items": {"type": "string"}},
    },
}

ERRATA_FILE_SCHEMA = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "schemas/errata.schema.json", "title": "Errata and open concerns",
    "type": "object", "required": ["about", "kinds", "statuses", "errata"],
    "properties": {"about": {"type": "string"},
                   "kinds": {"type": "object", "additionalProperties": {"type": "string"}},
                   "statuses": {"type": "object", "additionalProperties": {"type": "string"}},
                   "errata": {"type": "array", "items": ERRATUM_SCHEMA}},
}

CONCEPT_SCHEMA = {
    "type": "object", "required": ["id", "label", "kind", "status"],
    "properties": {
        "id": {"type": "string"}, "label": {"type": "string"}, "kind": {"type": "string"},
        "status": {"enum": ["proved", "checked", "defined", "partial", "planned"]},
        "book": {"type": "string"}, "pdf_page": {"type": "integer"},
        "lean": {"type": "string", "description": "comma-separated fully qualified Lean names"},
        "definition": {"type": "string"}, "aliases": {"type": "array", "items": {"type": "string"}},
        "facts": {"type": "array", "items": {"type": "string"}},
        "techniques": {"type": "array", "items": {"type": "string"}},
    },
}

ONTOLOGY_FILE_SCHEMA = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "schemas/ontology.schema.json", "title": "Ontology of formalized DSP concepts",
    "type": "object", "required": ["about", "kinds", "nodes", "edges"],
    "properties": {"about": {"type": "string"},
                   "kinds": {"type": "object", "additionalProperties": {"type": "string"}},
                   "nodes": {"type": "array", "items": CONCEPT_SCHEMA},
                   "edges": {"type": "array", "items": {"type": "object", "required": ["from", "to", "rel"],
                                                         "properties": {"from": {"type": "string"}, "to": {"type": "string"},
                                                                        "rel": {"type": "string"}}}}},
}

GRAPH_SCHEMA = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "schemas/graph.schema.json", "title": "SFG / DFG graph JSON (analyze_graph, transform_graph)",
    "type": "object", "required": ["nodes", "edges"],
    "properties": {
        "kind": {"enum": ["sfg", "dfg"], "default": "sfg"},
        "nodes": {"type": "array", "items": {"type": "object", "required": ["id"],
                  "properties": {"id": {"type": ["string", "integer"]},
                                 "op": {"enum": ["input", "output", "add", "mult", "node"]},
                                 "time": {"type": "number", "description": "execution time in u.t. (DFG)"}}}},
        "edges": {"type": "array", "items": {"type": "object", "required": ["from", "to"],
                  "properties": {"from": {"type": ["string", "integer"]}, "to": {"type": ["string", "integer"]},
                                 "delay": {"type": "integer", "minimum": 0, "default": 0},
                                 "gain": {"type": ["number", "string"], "description": "SFG branch gain"},
                                 "delay_first": {"type": "boolean", "default": False,
                                                 "description": "multiplier branch: its delays come before the multiplier (default: after it)"}}}},
    },
}


RULE_SCHEMA = {
    "type": "object",
    "required": ["id", "name", "kind", "scope", "lhs", "rhs", "vars", "guards", "egglog", "cost_delta", "lean", "proof", "status", "safe"],
    "properties": {
        "id": {"type": "string"}, "name": {"type": "string"},
        "kind": {"enum": ["structural", "algebraic", "retiming", "multirate", "fast-fir"]},
        "scope": {"const": "local"},
        "lhs": {"type": "string", "description": "s-expression pattern; lowercase symbols are variables"},
        "rhs": {"type": "string"},
        "vars": {"type": "array", "items": {"type": "object", "required": ["name", "sort"]}},
        "guards": {"type": "array", "items": {"type": "object", "required": ["egglog", "text"]}},
        "egglog": {"type": "array", "items": {"type": "object", "required": ["direction", "rule"],
                   "properties": {"direction": {"enum": ["lhs→rhs", "rhs→lhs"]}, "rule": {"type": "string"}}}},
        "cost_delta": {"type": "object", "required": ["mults", "adds", "delays"],
                       "additionalProperties": {"type": "string", "description": "rhs cost − lhs cost, formula in the pattern variables"}},
        "lean": {"type": "array", "items": {"type": "string"}},
        "proof": {"type": "string"}, "status": {"const": "proved-general"}, "safe": {"type": "boolean"}, "note": {"type": "string"}}}

RULES_FILE_SCHEMA = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "schemas/rules.schema.json", "title": "Rewrite rules generated from Lean (static/api/rules.json, GET /api/rules)",
    "type": "object", "required": ["generated_by", "lean_version", "ir", "soundness", "count", "rules", "source_sha256", "content_sha256"],
    "properties": {"generated_by": {"type": "string"}, "lean_version": {"type": "string"}, "ir": {"type": "object"},
                   "soundness": {"type": "string"}, "certificates": {"type": "string"}, "count": {"type": "integer"},
                   "source_sha256": {"type": ["string", "null"]}, "content_sha256": {"type": "string"},
                   "rules": {"type": "array", "items": RULE_SCHEMA}}}

CERTIFICATE_SCHEMA = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "schemas/certificate.schema.json", "title": "Rewrite certificate (POST /api/rules/certify, MCP certify_rewrites)",
    "type": "object", "required": ["start", "steps"],
    "properties": {
        "start": {"type": "string", "description": "term s-expression, e.g. (Seq (Gain 3) (Delay 2))"},
        "steps": {"type": "array", "items": {"type": "object", "required": ["rule"], "properties": {
            "rule": {"type": "string", "description": "rule id from /api/rules"},
            "dir": {"enum": ["fwd", "bwd"], "default": "fwd"},
            "path": {"type": "array", "items": {"enum": [0, 1]}, "description": "child indices from the root (Seq/Par: 0 = first, 1 = second); omit to use the first match"},
            "subst": {"type": "object", "description": "values for variables the matched side does not determine: Sys vars as term strings, Nat/Int numbers, Taps arrays, FfaList strings"}}}},
        "expect": {"type": "string", "description": "optional: the term the search claims to have reached"}}}

RUN_CANDIDATE = {
    "type": "object", "required": ["id", "gen", "parent", "op", "intrinsics", "objectives", "pareto_at"],
    "properties": {
        "id": {"type": "string"}, "gen": {"type": "integer", "minimum": 0, "description": "generation that created it"},
        "parent": {"type": ["string", "null"]}, "op": {"type": ["string", "null"], "description": "operator id (catalogue / global operator / rule id); null for the start"},
        "params": {"type": "object"}, "rules": {"type": "array", "description": "optional rewrite steps (certificate steps) when the DSE works on the rule IR"},
        "lean": {"type": "array", "items": {"type": "string"}, "description": "Lean theorems covering this step"},
        "relation": {"type": ["string", "null"], "description": "behaviour relation to the parent, e.g. 'same output delayed by k samples'"},
        "safe": {"type": ["boolean", "null"]},
        "intrinsics": {"type": "object", "required": ["mults", "adds", "regs", "par", "io", "cpM", "cpA"]},
        "objectives": {"type": "object", "additionalProperties": {"type": ["number", "null"]}},
        "pareto_at": {"type": "object", "additionalProperties": {"type": "boolean"}, "description": "generation -> on the front of the archive then"},
        "cost_at": {"type": "object", "additionalProperties": {"type": ["number", "null"]}},
        "graph": {"description": "optional SFG/DFG (kept at least for the final front and the best lineage)"},
        "certificate": {"description": "optional rewrite certificate (certify_rewrites) and its result"},
    },
}

RUN_SCHEMA = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "schemas/run.schema.json", "title": "DSE run (format dspkb-run): replayed by the run viewer, written by a DSE tool",
    "type": "object", "required": ["format", "format_version", "kb", "problem", "objective", "generations", "candidates", "winner"],
    "properties": {
        "format": {"const": "dspkb-run"},
        "format_version": {"type": "string", "pattern": "^1\\.[0-9]+$", "description": "1.x: readers ignore unknown fields (forward compatible)"},
        "created": {"type": "string"}, "generator": {"type": "string"},
        "kb": {"type": "object", "required": ["api_version"], "properties": {
            "api_version": {"type": "string"}, "rules_source_sha256": {"type": ["string", "null"]},
            "operators": {"type": "array", "items": {"type": "string"}}}},
        "problem": {"type": "object", "required": ["name"], "properties": {"name": {"type": "string"}, "function": {"type": "string"}, "start": {"type": "string"}}},
        "objective": {"type": "object", "required": ["mode"], "properties": {
            "mode": {"enum": ["intrinsic", "relative", "target"]}, "keys": {"type": "array", "items": {"type": "string"}},
            "weights": {"type": ["object", "null"]}, "reference": {}, "lean": {"type": "array", "items": {"type": "string"}}}},
        "generations": {"type": "array", "minItems": 1, "items": {"type": "object", "required": ["gen", "front", "best"], "properties": {
            "gen": {"type": "integer"}, "evaluated": {"type": "integer"}, "front": {"type": "array", "items": {"type": "string"}},
            "best": {"type": ["string", "null"]}}}},
        "candidates": {"type": "array", "items": RUN_CANDIDATE},
        "winner": {"type": "object", "required": ["id"], "properties": {"id": {"type": "string"}, "lineage": {"type": "array"},
                                                                       "certified": {"type": ["boolean", "null"]}, "note": {"type": "string"}}},
    },
}

SCHEMAS = {"transformations": TRANSFORMATIONS_FILE_SCHEMA, "errata": ERRATA_FILE_SCHEMA,
           "ontology": ONTOLOGY_FILE_SCHEMA, "graph": GRAPH_SCHEMA, "rules": RULES_FILE_SCHEMA,
           "certificate": CERTIFICATE_SCHEMA, "run": RUN_SCHEMA}
# data file validated against each schema (relative to app/static)
SCHEMA_FILES = {"transformations": "transformations.json", "errata": "errata.json", "ontology": "ontology.json",
                "rules": "api/rules.json", "run": "runs/demo-fir4.json"}

# ---------------------------------------------------------------- evidence of the analyzer's metrics
# How far each analyze_graph value can be trusted. Levels (strongest first):
#   tested   computed by app/graphs.py; the metric is defined in Lean and the Python value is checked against Lean-proved /
#            book values in tests (tests/test_graphs_book.py, tests/test_transpose_metrics.py)
#   book     computed by the book's formula; not formalized in Lean yet
#   derived  arithmetic on other metrics or a KB convention, not a book definition
METRIC_LEVELS = {"tested": "Lean-defined metric; implementation checked against Lean-proved and book values",
                 "book": "book formula, not formalized in Lean",
                 "derived": "derived from other metrics (not a book definition)"}
METRIC_EVIDENCE: dict[str, dict] = {
    "multipliers": {"status": "tested", "lean": ["SFG.multiplierCount", "SFG.multiplierCount_transpose", "SFG.latchCut_multiplierCount"]},
    "adders": {"status": "tested", "lean": ["SFG.adderCount", "SFG.adderCount_formula", "SFG.latchCut_adderCount"]},
    "macs": {"status": "derived", "lean": [], "note": "multipliers / L"},
    "ops_per_sample": {"status": "derived", "lean": [], "note": "(multipliers + adders) / L"},
    "delays": {"status": "tested", "lean": ["SFG.delayCount", "DFG.delayCount", "SFG.latchCut_delayCount", "GDFG.unfold_delayCount"]},
    "registers": {"status": "tested", "lean": ["SFG.fanoutRegisters_le_delayCount"], "note": "fan-out rule; Lean proves registers ≤ delays"},
    "critical_path": {"status": "tested", "lean": ["DFG.CriticalPath", "DFG.CriticalPath.min_clock", "DFG.latchCut_criticalPath_le"]},
    "iteration_bound": {"status": "book", "lean": [], "note": "eq. 2.1 (max loop time / loop delays); not formalized yet"},
    "parallelism": {"status": "derived", "lean": [], "note": "number of input nodes unless given"},
    "clock_period": {"status": "tested", "lean": ["DFG.ClockFeasible", "DFG.CriticalPath.feasible_iff"]},
    "sample_period": {"status": "tested", "lean": ["DFG.SupportsSamplePeriod", "DFG.supportsSamplePeriod_iff", "DFG.EffectiveCriticalPath.supports_iff"]},
    "throughput": {"status": "derived", "lean": [], "note": "1 / T_sample in samples/s"},
    "data_rate": {"status": "derived", "lean": [], "note": "throughput × W per port; not a book definition"},
    "concurrency": {"status": "derived", "lean": [], "note": "not a book definition"},
    "area": {"status": "derived", "lean": ["Area.area", "Area.fig318_area", "Area.ffa2_vs_plain2"],
             "note": "A_M·multipliers + A_A·adders + A_R·delays over tested counts; the area model is a parameter (default W², W, W)"},
}

# analyze_graph/transform_graph op → transformation catalogue id
TRANSFORM_CATALOG = {"transpose": "transpose", "retime": "retime", "unfold": "unfold", "pipeline": "pipeline", "split": "nodesplit", "fold": "fold"}

# ---------------------------------------------------------------- MCP tool outputs (inputs come from the server)

_OBJ = {"type": "object"}
_ERR = {"type": "object", "required": ["error"], "properties": {"error": {"type": "string"}}}


def _ref(name: str) -> dict:
    return {"$ref": f"schemas/{name}.schema.json"}


TOOL_OUTPUTS: dict[str, dict] = {
    "search_techniques": {"type": "object", "properties": {"count": {"type": "integer"}, "results": {"type": "array"}}},
    "get_technique": {"oneOf": [_OBJ, _ERR], "description": "technique record (id T001–T162) with sources and dependencies"},
    "get_outline": {"type": "object", "description": "book-order chapter → section → technique tree"},
    "get_ontology": _ref("ontology"),
    "search_concepts": {"type": "object", "properties": {"count": {"type": "integer"}, "concepts": {"type": "array"}}},
    "get_concept": {"oneOf": [{"type": "object", "description": "concept node + relations + lean_sources"}, _ERR]},
    "get_lean_source": {"type": "object", "properties": {"file": {"type": "string"}, "source": {"type": "string"}}},
    "list_transformations": {"type": "object", "required": ["about", "count", "transformations"],
                             "properties": {"about": {"type": "string"}, "count": {"type": "integer"},
                                            "transformations": {"type": "array", "items": {"$ref": "schemas/transformations.schema.json#/properties/transformations/items"}}}},
    "get_transformation": {"oneOf": [{"type": "object", "description": "one transformations.json entry + lean_sources [{name, file, code}]"}, _ERR]},
    "list_errata": {"type": "object", "required": ["count", "errata"],
                    "properties": {"about": {"type": "string"}, "kinds": _OBJ, "statuses": _OBJ, "count": {"type": "integer"},
                                   "errata": {"type": "array", "items": {"$ref": "schemas/errata.schema.json#/properties/errata/items"}}}},
    "get_erratum": {"oneOf": [{"type": "object", "description": "one errata.json entry + lean_sources"}, _ERR]},
    "list_facets": _OBJ,
    "search_book": {"type": "object", "properties": {"count": {"type": "integer"}, "results": {"type": "array"}}},
    "search_slides": {"type": "object", "properties": {"count": {"type": "integer"}, "results": {"type": "array"}}},
    "get_book_page": {"oneOf": [{"type": "object", "properties": {"pdf_page": {"type": "integer"}, "printed_page": {}, "text": {"type": "string"}}}, _ERR]},
    "get_book_section": _OBJ, "list_book_sections": _OBJ,
    "get_slide": {"oneOf": [_OBJ, _ERR]},
    "search_publications": {"type": "object", "properties": {"count": {"type": "integer"}, "results": {"type": "array"}}},
    "analyze_graph": {"oneOf": [{"type": "object", "required": ["values", "evidence"], "properties": {
        "kind": {"type": "string"}, "parameters": _OBJ,
        "values": {"type": "object", "additionalProperties": {"type": ["number", "null"]}},
        "evidence": {"type": "object", "additionalProperties": {"type": "object", "required": ["status", "lean"], "properties": {
            "status": {"enum": ["tested", "book", "derived"]}, "lean": {"type": "array", "items": {"type": "string"}}, "note": {"type": "string"}}}},
        "details": _OBJ, "notes": {"type": "array", "items": {"type": "string"}}, "definitions": _OBJ}}, _ERR]},
    "transform_graph": {"oneOf": [{"type": "object", "required": ["graph", "metrics_before", "metrics_after", "evidence"], "properties": {
        "graph": _ref("graph"), "metrics_before": _OBJ, "metrics_after": _OBJ, "evidence": _OBJ, "notes": {"type": "array"},
        "transformation": {"type": "object", "description": "analyzer definition of the op"},
        "catalogue": {"description": "the matching transformations.json entry: precondition, metric formulas with proof status, Lean names",
                      "$ref": "schemas/transformations.schema.json#/properties/transformations/items"}}}, _ERR]},
    "list_rewrite_rules": {"oneOf": [{"type": "object", "required": ["rules", "global_operators"], "properties": {
        "rules": {"type": "array", "items": {"$ref": "schemas/rules.schema.json#/properties/rules/items"}},
        "global_operators": {"type": "array"}, "ir": _OBJ, "count": {"type": "integer"}}},
        {"type": "object", "required": ["program"], "properties": {"format": {"const": "egglog"}, "program": {"type": "string"}}}]},
    "ppa_evaluate": {"oneOf": [{"type": "object", "required": ["candidates", "front", "ranking", "weights"], "properties": {
        "candidates": {"type": "array", "items": {"type": "object", "required": ["name", "intrinsics", "objectives", "feasible", "pareto"], "properties": {
            "name": {"type": "string"}, "intrinsics": _OBJ,
            "objectives": {"type": "object", "description": "intrinsic mode: the 10 absObj keys; relative mode: P, T, A / baseline; target mode: P, T, A"},
            "feasible": {"type": "boolean"}, "pareto": {"type": "boolean"}, "admissible": {"type": "boolean"},
            "cost": {"type": ["number", "null"]}, "mode": {"enum": ["intrinsic", "fastest", "rate"]}, "exact": _OBJ}}},
        "mode": {"enum": ["intrinsic", "relative", "target"]}, "baseline": {"type": "string"}, "ratios": _OBJ, "units": {"type": "string"}, "objective_keys": {"type": "array", "items": {"type": "string"}},
        "front": {"type": "array", "items": {"type": "string"}}, "best": {"type": ["string", "null"]},
        "ranking": {"type": "array", "items": {"type": "string"}}, "weights": _OBJ, "reference": {"type": ["object", "null"]},
        "budgets": _OBJ, "technology": _OBJ, "lean": {"type": "array", "items": {"type": "string"}}}}, _ERR]},
    "ppa_model": {"type": "object", "required": ["ratios", "stages", "intrinsic_objectives", "intrinsics", "technology", "formulas", "lean"]},
    "certify_rewrites": {"type": "object", "required": ["ok"], "properties": {
        "ok": {"type": "boolean"}, "equivalent": {"type": ["boolean", "null"]}, "start": _OBJ, "result": _OBJ,
        "trace": {"type": "array", "items": {"type": "string"}}, "error": {"type": "string"}, "unavailable": {"type": "boolean"}}},
    "explore_rewrites": {"type": "object", "required": ["before", "candidates"], "properties": {
        "before": _OBJ, "candidates": {"type": "array", "items": {"type": "object", "required": ["op", "params", "label", "valid", "checks"], "properties": {
            "op": {"type": "string"}, "params": _OBJ, "label": {"type": "string"}, "valid": {"type": "boolean"}, "safe": {"type": "boolean"},
            "checks": {"type": "array"}, "lean": {"type": "array", "items": {"type": "string"}}, "relation": {"type": ["string", "null"]},
            "error": {"type": ["string", "null"]}, "after": _OBJ, "graph": _OBJ}}}}},
    "apply_global_rewrite": {"oneOf": [{"type": "object", "required": ["op", "valid", "safe", "checks"], "properties": {
        "op": {"type": "string"}, "valid": {"type": "boolean"}, "safe": {"type": "boolean"}, "status": {"type": "string"},
        "function_status": {"type": "string"}, "lean": {"type": "array"}, "relation": {"type": "string"},
        "checks": {"type": "array", "items": {"type": "object", "required": ["id", "ok", "detail"]}},
        "metrics": _OBJ, "graph": _ref("graph"), "before": _OBJ, "after": _OBJ, "error": {"type": "string"}}}, _ERR]},
    "fir_sfg": {"type": "object", "description": "graph JSON of the direct or transposed FIR SFG", "properties": {"graph": _ref("graph")}},
    "graph_metric_definitions": _OBJ,
    "dependence_graph": {"oneOf": [{"type": "object", "properties": {
        "kind": {"const": "dg"}, "nodes": {"type": "array"}, "edges": {"type": "array"}, "mapping": _OBJ, "checks": {"type": "array"},
        "feasible": {"type": "boolean"}, "hue": {"type": "number"}, "dg": _OBJ, "array": _OBJ, "lean": {"type": "array"},
        "book": {"type": "array"}}}, _ERR]},
}

# ---------------------------------------------------------------- HTTP routes

_J = "application/json"


def _q(name: str, desc: str, typ: str = "string", enum: list | None = None) -> dict:
    s: dict = {"type": typ}
    if enum:
        s["enum"] = enum
    return {"name": name, "in": "query", "required": False, "description": desc, "schema": s}


def _p(name: str, desc: str, typ: str = "string") -> dict:
    return {"name": name, "in": "path", "required": True, "description": desc, "schema": {"type": typ}}


def _ok(schema: dict | None = None, desc: str = "OK") -> dict:
    return {"200": {"description": desc, "content": {_J: {"schema": schema or {"type": "object"}}}}}


_NF = {"404": {"description": "not found", "content": {_J: {"schema": _ERR}}}}

# path (Starlette spelling, ':int' allowed) → {method: operation}
ROUTES: dict[str, dict] = {
    "/healthz": {"get": {"summary": "Health: 'ok', or 500 with the list of catalogue/Lean/errata inconsistencies. No auth.",
                         "security": [], "responses": {"200": {"description": "ok", "content": {"text/plain": {"schema": {"type": "string"}}}},
                                                       "500": {"description": "inconsistent catalogue"}}}},
    "/api/version": {"get": {"summary": "API version, deployed commit, Lean version, schema list, changelog and deprecations",
                             "responses": _ok({"type": "object", "required": ["api_version"],
                                               "properties": {"api_version": {"type": "string"}, "deployed_rev": {"type": ["string", "null"]},
                                                              "lean_version": {"type": "string"}, "schemas": {"type": "object"},
                                                              "changelog": {"type": "array"}, "deprecations": {"type": "array"}}})}},
    "/api/openapi.json": {"get": {"summary": "This OpenAPI document", "responses": _ok()}},
    "/api/mcp-info": {"get": {"summary": "MCP endpoint URL, auth mode and tool names", "responses": _ok()}},
    "/api/facets": {"get": {"summary": "Filter values for techniques (MCP list_facets)", "responses": _ok()}},
    "/api/outline": {"get": {"summary": "Book-order technique tree (MCP get_outline)", "responses": _ok()}},
    "/api/ontology": {"get": {"summary": "The whole ontology (ontology.json)", "responses": _ok(_ref("ontology"))}},
    "/api/techniques": {"get": {"summary": "Search FIR techniques (MCP search_techniques)",
                                "parameters": [_q("q", "free text"), _q("level", "level filter"), _q("group", "group id G1–G21"),
                                               _q("relevance", "relevance class"), _q("tag", "characteristic tag"),
                                               _q("special_case", "special case"), _q("fir_only", "1 = FIR-applicable only", enum=["", "1"])],
                                "responses": _ok()}},
    "/api/techniques/{tid}": {"get": {"summary": "One technique (MCP get_technique)", "parameters": [_p("tid", "T001–T162")],
                                      "responses": {**_ok(), **_NF}}},
    "/api/search": {"get": {"summary": "Full-text search over book, slides, papers (MCP search_book)",
                            "parameters": [_q("q", "query"), _q("kind", "book | slides | paper"), _q("chapter", "chapter number", "integer"),
                                           _q("limit", "max results (≤ 100, default 30)", "integer")], "responses": _ok()}},
    "/api/book/page/{n:int}": {"get": {"summary": "One book page (MCP get_book_page)",
                                       "parameters": [_p("n", "page number", "integer"), _q("numbering", "pdf | printed", enum=["pdf", "printed"])],
                                       "responses": {**_ok(), **_NF}}},
    "/api/book/sections": {"get": {"summary": "Book section headings with pages", "responses": _ok({"type": "array"})}},
    "/api/slides/{deck}/{n:int}": {"get": {"summary": "One slide (MCP get_slide)",
                                           "parameters": [_p("deck", "deck id, e.g. chap3"), _p("n", "slide page", "integer")],
                                           "responses": {**_ok(), **_NF}}},
    "/api/publications": {"get": {"summary": "Parhi publication list (MCP search_publications)",
                                  "parameters": [_q("q", "query"), _q("section", "section"), _q("from", "year from", "integer"),
                                                 _q("to", "year to", "integer")], "responses": _ok()}},
    "/api/graph/definitions": {"get": {"summary": "Metric/transformation definitions and example graphs (MCP graph_metric_definitions)",
                                       "responses": _ok()}},
    "/api/graph/analyze": {"post": {"summary": "Analyze an SFG/DFG (MCP analyze_graph)",
                                    "requestBody": {"required": True, "content": {_J: {"schema": {"oneOf": [
                                        _ref("graph"),
                                        {"type": "object", "required": ["graph"], "properties": {
                                            "graph": _ref("graph"),
                                            "params": {"type": "object", "properties": {"t_mult": {"type": "number"}, "t_add": {"type": "number"},
                                                                                         "unit_ns": {"type": "number"}, "word_bits": {"type": "integer"},
                                                                                         "parallelism": {"type": "integer"},
                                                                                         "min_status": {"enum": ["", "tested", "book"]},
                                                                                         "area_mult": {"type": "number"}, "area_add": {"type": "number"},
                                                                                         "area_reg": {"type": "number"}}}}}]}}}},
                                    "responses": {**_ok(TOOL_OUTPUTS["analyze_graph"]), "400": {"description": "invalid graph", "content": {_J: {"schema": _ERR}}}}}},
    "/api/dg": {"post": {"summary": "Dependence graph: FIR DG, systolic mapping (d, p, s) or the DG of any graph (MCP dependence_graph)",
                         "requestBody": {"required": True, "content": {_J: {"schema": {"type": "object", "properties": {
                             "taps": {"type": "integer"}, "samples": {"type": "integer"},
                             "design": {"enum": ["", "B1", "B2", "F", "R1", "R2", "dualR2", "W1", "W2", "dualW2", "ex741"]},
                             "d": {"type": "array"}, "p": {"type": "array"}, "s": {"type": "array"},
                             "graph": _ref("graph"), "iterations": {"type": "integer"}, "t_mult": {"type": "number"}, "t_add": {"type": "number"}}}}}},
                         "responses": {**_ok(TOOL_OUTPUTS["dependence_graph"]), "400": {"description": "bad request", "content": {_J: {"schema": _ERR}}}}}},
    "/api/graph/transform": {"post": {"summary": "Apply a transformation to a graph (MCP transform_graph)",
                                      "requestBody": {"required": True, "content": {_J: {"schema": {"type": "object", "required": ["graph", "op"], "properties": {
                                          "graph": _ref("graph"), "op": {"type": "string", "description": "see /api/graph/definitions"},
                                          "params": {"type": "object"}}}}}},
                                      "responses": {**_ok(TOOL_OUTPUTS["transform_graph"]), "400": {"description": "illegal transformation", "content": {_J: {"schema": _ERR}}}}}},
    "/api/rules": {"get": {"summary": "Rewrite rules generated from Lean, plus global operators (MCP list_rewrite_rules)",
                           "parameters": [_q("format", "json (default) or egglog (the full egglog program as text)", enum=["", "json", "egglog"]),
                                          _q("kind", "structural | algebraic | retiming | multirate | fast-fir"),
                                          _q("safe_only", "1 = only rules safe for automatic use", enum=["", "1"])],
                           "responses": _ok(TOOL_OUTPUTS["list_rewrite_rules"])}},
    "/api/rules/certify": {"post": {"summary": "Replay a rewrite certificate in Lean (MCP certify_rewrites); 503 when the checker is not installed",
                                    "requestBody": {"required": True, "content": {_J: {"schema": _ref("certificate")}}},
                                    "responses": {**_ok(TOOL_OUTPUTS["certify_rewrites"]), "400": {"description": "not JSON"},
                                                  "503": {"description": "Lean checker not installed on this server"}}}},
    "/api/rules/global": {"post": {"summary": "Apply a global graph operator after validity checks (MCP apply_global_rewrite)",
                                   "requestBody": {"required": True, "content": {_J: {"schema": {"type": "object", "required": ["op", "graph"], "properties": {
                                       "op": {"enum": ["pipeline", "unfold", "transpose", "retime", "split", "fold", "parallel", "fastfir"]}, "graph": _ref("graph"),
                                       "params": {"type": "object"}, "t_mult": {"type": "number"}, "t_add": {"type": "number"}}}}}},
                                   "responses": {**_ok(TOOL_OUTPUTS["apply_global_rewrite"]), "400": {"description": "bad request", "content": {_J: {"schema": _ERR}}}}}},
    "/api/ppa": {"post": {"summary": "PPA evaluation, Pareto front and weighted-cost ranking of candidate designs (MCP ppa_evaluate)",
                          "requestBody": {"required": True, "content": {_J: {"schema": {"type": "object", "required": ["candidates"], "properties": {
                              "candidates": {"type": "array", "items": {"type": "object", "properties": {
                                  "name": {"type": "string"}, "group": {"type": "string"}, "graph": _ref("graph"), "parallelism": {"type": "integer"},
                                  "intrinsics": {"type": "object", "required": ["mults", "adds", "regs", "par", "io", "cpM", "cpA"]}}}},
                              "mode": {"enum": ["intrinsic", "relative", "target"], "description": "intrinsic (default): target-independent; relative: technology ratios only; target: absolute technology"},
                              "ratios": _OBJ, "baseline": {"type": "string"},
                              "technology": _OBJ, "word_bits": {"type": "integer"}, "sample_period": {"type": ["number", "string"]},
                              "voltage_scaling": {"type": "boolean"}, "max_data_rate": {"type": ["number", "string"]},
                              "weights": _OBJ, "reference": {}, "budgets": _OBJ}}}}},
                          "responses": {**_ok(TOOL_OUTPUTS["ppa_evaluate"]), "400": {"description": "bad request", "content": {_J: {"schema": _ERR}}}}}},
    "/api/rules/neighbours": {"post": {"summary": "Systematic one-step exploration of a graph (MCP explore_rewrites)",
                                       "requestBody": {"required": True, "content": {_J: {"schema": {"type": "object", "required": ["graph"], "properties": {
                                           "graph": _ref("graph"), "t_mult": {"type": "number"}, "t_add": {"type": "number"}}}}}},
                                       "responses": {**_ok(TOOL_OUTPUTS["explore_rewrites"]), "400": {"description": "bad request", "content": {_J: {"schema": _ERR}}}}}},
    "/api/runs/demo": {"post": {"summary": "Run the toy demo DSE search for an N-tap FIR and return the run (format dspkb-run, Lean tab X15)",
                                "requestBody": {"required": True, "content": {_J: {"schema": {"type": "object", "properties": {
                                    "taps": {"type": ["integer", "array"], "description": "N (1..64, symbolic taps h0..h(N-1)) or a list of tap values"},
                                    "generations": {"type": "integer"}, "population": {"type": "integer"}, "seed": {"type": "integer"}}}}}},
                                "responses": {**_ok(_ref("run")), "400": {"description": "bad request", "content": {_J: {"schema": _ERR}}}}}},
    "/api/ppa/model": {"get": {"summary": "The PPA model: intrinsics, technology parameters, formulas, Lean names (MCP ppa_model)",
                               "responses": _ok(TOOL_OUTPUTS["ppa_model"])}},
    "/api/concepts": {"get": {"summary": "Search ontology concepts (MCP search_concepts)",
                              "parameters": [_q("q", "name, alias or definition text"), _q("kind", "concept kind")], "responses": _ok()}},
    "/api/concepts/{cid}": {"get": {"summary": "One concept with relations and Lean sources (MCP get_concept)",
                                    "parameters": [_p("cid", "concept id")], "responses": {**_ok(), **_NF}}},
    "/api/transformations": {"get": {"summary": "Transformation catalogue (MCP list_transformations)",
                                     "parameters": [_q("status", "proved | partial | planned", enum=["", "proved", "partial", "planned"])],
                                     "responses": _ok(TOOL_OUTPUTS["list_transformations"])}},
    "/api/transformations/{xid}": {"get": {"summary": "One transformation with Lean sources (MCP get_transformation)",
                                           "parameters": [_p("xid", "transformation id, e.g. pipeline, fastfir")],
                                           "responses": _ok(TOOL_OUTPUTS["get_transformation"])}},
    "/api/errata": {"get": {"summary": "Errata and open concerns (MCP list_errata)",
                            "parameters": [_q("kind", "erratum kind"), _q("status", "resolved-in-kb | open", enum=["", "resolved-in-kb", "open"])],
                            "responses": _ok(TOOL_OUTPUTS["list_errata"])}},
    "/api/errata/{eid}": {"get": {"summary": "One erratum with Lean sources (MCP get_erratum)", "parameters": [_p("eid", "E01, E02, …")],
                                  "responses": {**_ok(), **_NF}}},
}

# Routes that are not part of the JSON API contract (UI and file mounts).
NON_API = {"/", "/mcp", "/static", "/lean-src", "/files"}


def openapi_path(p: str) -> str:
    return p.replace(":int", "")


def build_openapi() -> dict:
    return {
        "openapi": "3.1.0",
        "info": {"title": "Parhi VLSI DSP knowledge base API", "version": API_VERSION,
                 "description": "REST API of the DSP knowledge base. The same data is served as MCP tools at /mcp "
                                "(see /static/api/mcp-tools.json). Versioning and deprecation policy: docs/API.md. "
                                "Every response carries the header X-KB-API-Version."},
        "servers": [{"url": "{base}", "variables": {"base": {"default": "http://10.15.94.180:8080",
                                                             "description": "deployment base URL (configure per client, e.g. DSP_KB_URL)"}}}],
        "security": [{"bearer": []}],
        "components": {"securitySchemes": {"bearer": {"type": "http", "scheme": "bearer",
                                                      "description": "ACCESS_TOKEN of the server (env on the server, never in the repo)"}}},
        "paths": {openapi_path(p): ops for p, ops in ROUTES.items()},
    }
