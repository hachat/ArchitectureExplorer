"""The /api routes of the public static site, run in the browser by Pyodide.

The public site (GitHub Pages, built by tools/build_static.py) has no server: static/pyshim.js routes every /api call
to `handle` below. It uses the same pure-Python modules as the server (graphs, rules, ppa, dse_demo, api_contract),
so the checks and metrics are identical. Book text, slides, publications and MCP are not part of the public site.
tests/test_static_api.py checks that these handlers answer like the server's.
"""
from __future__ import annotations

import json
from urllib.parse import parse_qs

import api_contract
import dependence as DGM
import dct as DCTM
import multiplier as MUL
import transfer as TM
import xform as XF
import fastconv as FCM
import dse_demo
import graphs as G
import ppa as PPA
import rules as RULES

OFFLINE = ("This page is not part of the public version: the book text, slides, publications and the MCP endpoint "
           "are only on the internal server.")


def _evidence(r: dict) -> dict:
    r["evidence"] = {k: api_contract.METRIC_EVIDENCE.get(k, {"status": "derived", "lean": []}) for k in r["values"]}
    return r


def analyze(b: dict):
    graph = b.get("graph", b)
    p = b.get("params", {}) if "graph" in b else {}
    fa = lambda k: float(p[k]) if p.get(k) is not None else None  # noqa: E731
    try:
        r = G.analyze(graph, float(p.get("t_mult", 2)), float(p.get("t_add", 1)), float(p.get("unit_ns", 1)),
                      int(p.get("word_bits", 16)), p.get("parallelism") or None, fa("area_mult"), fa("area_add"), fa("area_reg"))
    except (G.GraphError, KeyError, TypeError) as e:
        return 400, {"error": str(e)}
    return 200, _evidence(r)


def transform(b: dict):
    graph, op = b.get("graph", {}), b.get("op", "")
    try:
        g2 = G.transform(graph, op, **(b.get("params") or {}))
        before = G.analyze(graph)["values"]
        after = G.analyze(g2)
    except (G.GraphError, KeyError, TypeError) as e:
        return 400, {"error": str(e)}
    xid = api_contract.TRANSFORM_CATALOG.get(op)
    cat = next((t for t in RULES._catalogue().values() if t["id"] == xid), None)
    return 200, {"graph": g2, "metrics_before": before, "metrics_after": after["values"], "notes": after["notes"],
                 "evidence": {k: api_contract.METRIC_EVIDENCE.get(k, {"status": "derived", "lean": []}) for k in after["values"]},
                 "transformation": next(t for t in G.TRANSFORM_DEFS if t["id"] == op), "catalogue": cat}


def route(method: str, path: str, query: dict, body):
    q = lambda k, d="": (query.get(k) or [d])[0]  # noqa: E731
    if path == "/api/graph/analyze":
        return analyze(body if isinstance(body, dict) else {})
    if path == "/api/dg":
        b = body if isinstance(body, dict) else {}
        try:
            return 200, DGM.dependence_graph(int(b.get("taps", 4)), int(b.get("samples", 6)), b.get("design") or None, b.get("d"),
                                             b.get("p"), b.get("s"), b.get("graph"), int(b.get("iterations", 4)),
                                             float(b.get("t_mult", 2)), float(b.get("t_add", 1)))
        except (DGM.DGError, G.GraphError, KeyError, TypeError, ValueError) as e:
            return 400, {"error": str(e)}
    if path == "/api/fastconv":
        b = body if isinstance(body, dict) else {}
        try:
            return 200, FCM.fast_convolution(b.get("method") or "cook_toom", int(b.get("N", 2)), int(b.get("L", 2)), b.get("points"),
                                             b.get("moduli"), b.get("n"), b.get("inner") or None, int(b.get("block", 2)),
                                             b.get("instance") or None, b.get("h"), b.get("x"))
        except (FCM.FCError, KeyError, TypeError, ValueError, ZeroDivisionError) as e:
            return 400, {"error": str(e)}
    if path == "/api/dct":
        b = body if isinstance(body, dict) else {}
        try:
            return 200, DCTM.view(int(b.get("N", 8)), b.get("structure") or "", bool(b.get("inverse", False)), b.get("x"))
        except (DCTM.DCTError, TypeError, ValueError) as e:
            return 400, {"error": str(e)}
    if path in ("/api/multiplier", "/api/multiplier/convert"):
        b = body if isinstance(body, dict) else {}
        try:
            if path.endswith("/convert"):
                return 200, MUL.conversion(b.get("graph") or {}, b.get("tree") or "", b.get("target"))
            return 200, MUL.view(b.get("N", 8), bool(b.get("signed", False)), b.get("rows") or "and", b.get("tree") or "array", b.get("adder") or "fast",
                                 b.get("a"), b.get("b"))
        except (G.GraphError, KeyError, TypeError, ValueError) as e:
            return 400, {"error": str(e)}
    if path == "/api/transfer":
        b = body if isinstance(body, dict) else {}
        try:
            return 200, TM.view(b.get("graph") or {}, b.get("start"), b.get("N"), b.get("sources"), b.get("sinks"), b.get("cell"))
        except (G.GraphError, KeyError, TypeError, ValueError) as e:
            return 400, {"error": str(e)}
    if path == "/api/archmap":
        try:
            return 200, DCTM.map_options(body["graph"])
        except (G.GraphError, KeyError, TypeError, ValueError) as e:
            return 400, {"error": str(e)}
    if path == "/api/systolic/matmul":
        b = body if isinstance(body, dict) else {}
        try:
            return 200, DGM.matmul(int(b.get("R", 3)), int(b.get("C", 3)), int(b.get("K", 3)), b.get("solution") or "sol1", b.get("d"),
                                   b.get("P"), b.get("s"), b.get("A"), b.get("B"))
        except (DGM.DGError, KeyError, TypeError, ValueError) as e:
            return 400, {"error": str(e)}
    if path == "/api/systolic/delays":
        b = body if isinstance(body, dict) else {}
        try:
            return 200, DGM.delay_schedule(b.get("d") or (0, 1), b.get("p") or (1, 0), b.get("s") or (1, 1), b.get("edges"),
                                           int(b.get("N1", 4)))
        except (DGM.DGError, KeyError, TypeError, ValueError) as e:
            return 400, {"error": str(e)}
    if path == "/api/graph/transform":
        return transform(body if isinstance(body, dict) else {})
    if path == "/api/graph/definitions":
        return 200, {"metrics": G.METRIC_DEFS, "transformations": G.TRANSFORM_DEFS, "examples": G.EXAMPLES, "book_pdf": None}
    if path == "/api/rules/global":
        try:
            out = RULES.apply_global(body["op"], body["graph"], body.get("params"), True,
                                     float(body.get("t_mult", 2.0)), float(body.get("t_add", 1.0)))
        except (KeyError, TypeError, ValueError) as e:
            return 400, {"error": f"need {{op, graph, params?}}: {e}"}
        return (400 if "error" in out and not out.get("checks") else 200), out
    if path in ("/api/moves", "/api/moves/apply"):
        try:
            tm, ta = float(body.get("t_mult", 2.0)), float(body.get("t_add", 1.0))
            if path.endswith("apply"):
                return 200, XF.apply_moves(body["graph"], body["steps"], tm, ta)
            return 200, XF.moves(body["graph"], str(body.get("transformation") or ""), tm, ta, body.get("values"))
        except (KeyError, TypeError, ValueError, G.GraphError) as e:
            return 400, {"error": f"{e}" if isinstance(e, XF.XformError) else f"need {{graph{', steps' if path.endswith('apply') else ''}}}: {e}"}
    if path == "/api/rules/neighbours":
        try:
            return 200, RULES.neighbours(body["graph"], float(body.get("t_mult", 2.0)), float(body.get("t_add", 1.0)))
        except (KeyError, TypeError, ValueError, G.GraphError) as e:
            return 400, {"error": f"need {{graph}}: {e}"}
    if path == "/api/rules":
        return 200, RULES.rules_view(q("kind"), q("safe_only") in ("1", "true"))
    if path == "/api/rules/certify":
        return 503, {"ok": False, "unavailable": True, "error": "the Lean certifier runs only on the server"}
    if path == "/api/ppa":
        try:
            return 200, PPA.run(body)
        except (PPA.PPAError, G.GraphError, KeyError, TypeError) as e:
            return 400, {"error": str(e)}
    if path == "/api/ppa/model":
        return 200, PPA.model()
    if path == "/api/runs/demo":
        try:
            return 200, dse_demo.demo(body)
        except (ValueError, TypeError, KeyError, G.GraphError) as e:
            return 400, {"error": str(e)}
    if path == "/api/transformations":
        X = RULES._catalogue()
        items = [t for t in X.values() if not q("status") or t["status"] == q("status")]
        return 200, {"count": len(items), "transformations": items}
    if path == "/api/version":
        R = RULES.load()
        return 200, {"api_version": api_contract.API_VERSION, "deployed_rev": "public static site", "lean_version": None,
                     "changelog": api_contract.CHANGELOG, "deprecations": api_contract.DEPRECATIONS,
                     "rules": {"source_sha256": R.get("source_sha256"), "content_sha256": R.get("content_sha256"),
                               "count": R.get("count"), "certifier": False}}
    return 404, {"error": OFFLINE, "offline": True}


def handle(method: str, path: str, search: str, body: str):
    """Called from JavaScript: returns [status, json text]."""
    try:
        b = json.loads(body) if body else {}
    except ValueError:
        return [400, json.dumps({"error": "body must be JSON"})]
    status, out = route(method, path, parse_qs(search.lstrip("?")), b)
    return [status, json.dumps(out)]
