"""Performance metrics and transformations for signal-flow graphs (SFG) and data-flow graphs (DFG).

Graph JSON (both kinds):

    {
      "kind": "sfg" | "dfg",
      "name": "optional",
      "nodes": [ {"id": "A", "op": "add" | "mult" | "input" | "output" | "node" | <any>, "time": 2}, ... ],
      "edges": [ {"from": "A", "to": "B", "delay": 0, "gain": 1}, ... ]
    }

SFG (Parhi §1.4.2): nodes are signals (sums of their incoming branches); a branch has a gain and a number of
delays. A branch with gain != 1 is a multiplier (override with "multiplier": true/false, e.g. a tap whose
coefficient happens to be 1 is still a multiplier in a programmable filter); a node with k > 1 incoming branches needs k - 1 two-input adders.
Nodes with "op": "input" are sources (the input ports), "output" are sinks.

DFG (Parhi §1.4.3, §2.2): nodes are operations with execution times ("time", in time units); edges carry delays.
"op" says what a node is ("mult", "add", "input", "output", anything else counts as a generic operation).

Every metric is documented in METRIC_DEFS with the book page it comes from.
"""
from __future__ import annotations

from collections import defaultdict
from math import floor
from typing import Any

BOOK = "vlsi-digital-signal-processing-keshab-k-parhi.pdf"

METRIC_DEFS: list[dict[str, Any]] = [
    {"id": "multipliers", "defined_on": "structural: block diagram, SFG or DFG", "name": "Multipliers", "unit": "per iteration",
     "definition": "Number of multiplications in one iteration of the algorithm. SFG: branches with a gain other than 1. "
                   "DFG: nodes with op 'mult'.",
     "refs": [{"label": "§1.4: an iteration of the 3-tap FIR filter completes 3 multiplications and 2 additions", "pdf_page": 48}]},
    {"id": "adders", "defined_on": "structural: block diagram, SFG or DFG", "name": "Adders / accumulators", "unit": "per iteration",
     "definition": "Number of two-input additions in one iteration. SFG: a node with k incoming branches needs k − 1 adders. "
                   "DFG: nodes with op 'add' (a k-input add node counts k − 1).",
     "refs": [{"label": "§1.4 iteration (3 mult., 2 add.)", "pdf_page": 48}, {"label": "§1.4.2 adders are nodes with multiple incoming edges", "pdf_page": 52}]},
    {"id": "macs", "defined_on": "structural + L", "name": "MACs per sample", "unit": "per sample",
     "definition": "Multiply-accumulate operations per input sample: multipliers / L. For an M-tap FIR filter it is M, "
                   "whatever the structure (direct, transposed, pipelined, parallel).",
     "refs": [{"label": "§1.2.3 FIR filter, eq. (1.7)", "pdf_page": 22}]},
    {"id": "ops_per_sample", "defined_on": "structural + L", "name": "Operations per sample", "unit": "per sample",
     "definition": "(multipliers + adders) / L: arithmetic operations needed for each input sample.",
     "refs": [{"label": "§1.4 iteration (3 mult., 2 add. per iteration of a 3-tap FIR)", "pdf_page": 48}]},
    {"id": "delays", "defined_on": "structural: block diagram, SFG or DFG", "name": "Delay elements", "unit": "z⁻¹",
     "definition": "Total number of delays on all edges, Σ w(e): the registers of a direct mapping to hardware.",
     "refs": [{"label": "§1.4.1 unit-delay elements are registers", "pdf_page": 50}]},
    {"id": "registers", "defined_on": "DFG (fan-out sharing, retiming)", "name": "Registers (fan-out shared)", "unit": "registers",
     "definition": "Registers when the delays leaving a node share one shift register: Σ_V max over edges V→? of w(e) "
                   "(the fan-out rule R_V = max w(e)).",
     "refs": [{"label": "§4.4.3 fan-out implementation with max(w) registers, Fig. 4.11", "pdf_page": 123}],
     "technique": "T025"},
    {"id": "critical_path", "defined_on": "DFG with node times, or SFG annotated with T_M, T_A", "name": "Critical path", "unit": "time units",
     "definition": "Longest delay-free path, with path length = computation time (p. 31-32): between inputs and "
                   "outputs in combinational logic, between storage elements (delays) in a sequential circuit; a "
                   "path starts at an input x(n) or a register output and ends at an output y(n) or a register "
                   "input. It is the minimum feasible clock period. SFG: each multiplier branch costs T_M, each adder T_A.",
     "refs": [{"label": "§1.4 definition of critical path (p. 31-32)", "pdf_page": 48}, {"label": "§3.2 critical path of FIR filters", "pdf_page": 81}],
     "technique": "T003"},
    {"id": "iteration_bound", "defined_on": "DFG (loops)", "name": "Iteration bound T∞", "unit": "time units",
     "definition": "T∞ = max over loops l of t_l / w_l (loop computation time over loop delays), eq. (2.1). The lower bound "
                   "on the iteration (sample) period of any implementation. 0 for a non-recursive (loop-free) graph.",
     "refs": [{"label": "§2.3 loop bound and iteration bound, eq. (2.1)", "pdf_page": 64}],
     "technique": "T004"},
    {"id": "parallelism", "defined_on": "parallel (e.g. J-unfolded) DFG / architecture", "name": "Degree of parallelism L", "unit": "samples / clock",
     "definition": "Block size: the number of input samples processed (and outputs produced) per clock cycle. Taken as the "
                   "number of input nodes, or given explicitly.",
     "refs": [{"label": "§3.3 parallel processing, block size", "pdf_page": 87}, {"label": "§3.1 sampling speed grows with the level of parallelism", "pdf_page": 80}, {"label": "§5.5.2 parallel processing by unfolding", "pdf_page": 147}],
     "technique": "T014"},
    {"id": "clock_period", "defined_on": "DFG timing", "name": "Clock period T_clk", "unit": "time units",
     "definition": "Minimum clock period = critical path (T_clk ≥ T_critical).",
     "refs": [{"label": "§1.4 critical path determines the minimum clock period", "pdf_page": 49}, {"label": "§3.3 T_clk ≥ T_critical", "pdf_page": 87}]},
    {"id": "sample_period", "defined_on": "DFG timing + L", "name": "Sample period T_sample", "unit": "time units",
     "definition": "T_sample = T_clk / L (an L-parallel system produces L samples per clock).",
     "refs": [{"label": "§3.3 parallel processing", "pdf_page": 88}]},
    {"id": "throughput", "defined_on": "DFG timing + L", "name": "Throughput (sample rate)", "unit": "samples/s",
     "definition": "Sampling rate = 1 / T_sample, with T_sample converted to seconds by the time unit.",
     "refs": [{"label": "§1.4 sampling rate (throughput)", "pdf_page": 48}]},
    {"id": "data_rate", "defined_on": "DFG timing + L + word length", "name": "Data transfer rate", "unit": "bit/s",
     "definition": "Not defined in the book; derived here: input (and output) bandwidth = throughput × word length W per port, i.e. L·W bits per clock.",
     "refs": [{"label": "§1.4 sampling rate", "pdf_page": 48}, {"label": "§3.3 L inputs per clock", "pdf_page": 87}]},
    {"id": "area", "defined_on": "structural + area model", "name": "Area (linear model)", "unit": "area units",
     "definition": "Area = A_M·multipliers + A_A·adders + A_R·delay elements (Lean DSP.Area.area). Default word-level model for W bits: "
                   "A_M = W², A_A = A_R = W (array multiplier ~ W², adder and register ~ W). The book counts multipliers only "
                   "(A_A = A_R = 0) when it calls Fig. 3.18(c) area-efficient; Area.fig318_area: (c) < (b) iff A_A < 2·A_M + A_R.",
     "refs": [{"label": "§3.4 Fig. 3.18(c) area-efficient: 6 multipliers as opposed to 8", "pdf_page": 97},
              {"label": "§8.2 an adder has much smaller area than a multiplier", "pdf_page": 244},
              {"label": "§12 multiplier complexity ∝ wordlength²", "pdf_page": 461}]},
    {"id": "concurrency", "defined_on": "DFG timing", "name": "Operation concurrency", "unit": "operations in flight",
     "definition": "Total computation time of one clock's work divided by the critical path: how many operations would have "
                   "to run in parallel on average. Derived measure, not a book definition.",
     "refs": []},
]


class GraphError(ValueError):
    pass


def _norm(graph: dict) -> tuple[str, list[dict], list[dict]]:
    kind = (graph.get("kind") or "dfg").lower()
    if kind not in ("sfg", "dfg"):
        raise GraphError("kind must be 'sfg' or 'dfg'")
    nodes = [dict(n) for n in graph.get("nodes", [])]
    ids = {str(n["id"]) for n in nodes}
    for n in nodes:
        n["id"] = str(n["id"])
    edges = []
    for e in graph.get("edges", []):
        e = dict(e)
        e["from"], e["to"] = str(e["from"]), str(e["to"])
        for end in ("from", "to"):
            if e[end] not in ids:
                nodes.append({"id": e[end], "op": "node"})
                ids.add(e[end])
        e["delay"] = int(e.get("delay", 0) or 0)
        if e["delay"] < 0:
            raise GraphError(f"negative delay on {e['from']}→{e['to']}")
        e["gain"] = e.get("gain", 1)
        edges.append(e)
    return kind, nodes, edges


def _wire_factor(gain) -> int | float:
    """The number a branch without a multiplier scales by: 1, −1 (subtracted) or a power of two (shifted wires)."""
    try:
        f = float(str(gain).replace("−", "-"))
    except ValueError:
        return 1
    return int(f) if f == int(f) else f


def _is_unit_gain(g: Any) -> bool:
    try:
        return float(g) == 1.0
    except (TypeError, ValueError):
        return str(g).strip() in ("", "1")


def _is_mult_edge(e: dict) -> bool:
    return (e["multiplier"] if isinstance(e.get("multiplier"), bool) else not _is_unit_gain(e.get("gain", 1))) and not e.get("stage")


def to_dfg(graph: dict, t_mult: float = 2.0, t_add: float = 1.0) -> dict:
    """Express an SFG as an equivalent DFG with operation nodes (adders, multipliers) and times.
    A DFG is returned unchanged (normalised)."""
    kind, nodes, edges = _norm(graph)
    if kind == "dfg":
        for n in nodes:
            op = n.get("op", "node")
            n.setdefault("time", t_mult if op == "mult" else t_add if op == "add" else 0)
        return {"kind": "dfg", "nodes": nodes, "edges": edges}
    indeg = defaultdict(int)
    for e in edges:
        indeg[e["to"]] += 1
    out_nodes, out_edges = [], []
    used = {n["id"] for n in nodes}
    for n in nodes:
        k = indeg[n["id"]]
        op = n.get("op")
        if op == "input" or (op == "output" and k <= 1):
            out_nodes.append({"id": n["id"], "op": op, "time": 0})
        elif op == "output":
            # an output node that sums several branches is also an adder (k inputs: k - 1 additions)
            out_nodes.append({"id": n["id"], "op": "add", "port": "output", "inputs": k, "time": t_add * (k - 1)})
        else:
            out_nodes.append({"id": n["id"], "op": "add" if k > 1 else "node", "inputs": k,
                              "time": t_add * (k - 1) if k > 1 else 0})
    for i, e in enumerate(edges):
        is_mult = e["multiplier"] if isinstance(e.get("multiplier"), bool) else not _is_unit_gain(e["gain"])
        if not is_mult:
            if e.get("stage") == 2:
                # second stage of a split multiplier (fine-grain pipelining, node split f = f₂ ∘ f₁): an operator of its own
                m = f"×₂({e['from']}→{e['to']})"
                out_nodes.append({"id": m, "op": "mult2", "time": float(e.get("time", 0))})
                out_edges.append({"from": e["from"], "to": m, "delay": 0})
                out_edges.append({"from": m, "to": e["to"], "delay": e["delay"]})
            else:
                # a subtracting branch (gain −1) or a shift (gain 2ᵏ) is no operation of its own, but its factor belongs to the function
                f = _wire_factor(e.get("gain", 1))
                out_edges.append({"from": e["from"], "to": e["to"], "delay": e["delay"], **({"sign": f} if f != 1 else {})})
        else:
            m = f"×({e['from']}→{e['to']})"
            if m in used:
                m += f"#{i}"
            used.add(m)
            out_nodes.append({"id": m, "op": "mult", "gain": e["gain"], "time": float(e["time"]) if e.get("time") is not None else t_mult})
            # by default the multiplier sits before the branch delays; "delay_first" puts the registers before it
            # (gain·z⁻ᵈ = z⁻ᵈ·gain, DSP.gain_delay_comm: same function, different timing)
            first = bool(e.get("delay_first"))
            out_edges.append({"from": e["from"], "to": m, "delay": e["delay"] if first else 0})
            out_edges.append({"from": m, "to": e["to"], "delay": 0 if first else e["delay"]})
    return {"kind": "dfg", "nodes": out_nodes, "edges": out_edges}


def _critical_path(nodes: list[dict], edges: list[dict]) -> tuple[float, list[str]]:
    """Longest delay-free path by computation time (sum of node times on the path), p. 31-32 [pdf 48-49].

    The book: in combinational logic the critical path runs between inputs and outputs; in a sequential
    circuit between storage elements. So a path starts at an input port or at a register output and ends at
    an output port or at a register input; the I/O ports count as path ends (an input is fed from, and an
    output feeds, the outside registers). Ports cost 0 u.t., so they never change the value, but the
    reported path must include them: among the paths of maximal time we take the one with the most nodes,
    which cannot be extended at either end, i.e. it runs from x(n) or a register to y(n) or a register.
    """
    t = {n["id"]: float(n.get("time", 0) or 0) for n in nodes}
    succ = defaultdict(list)
    indeg = {n["id"]: 0 for n in nodes}
    first = dict.fromkeys(indeg, 0.0)       # `wait`: extra time of a slow input pin (bit-level full adders, multiplier.py)
    for e in edges:
        if e["delay"] == 0:
            succ[e["from"]].append((e["to"], float(e.get("wait", 0) or 0)))
            indeg[e["to"]] += 1
        else:
            first[e["to"]] = max(first[e["to"]], float(e.get("wait", 0) or 0))
    order, stack = [], [v for v, d in indeg.items() if d == 0]
    while stack:
        v = stack.pop()
        order.append(v)
        for w, _ in succ[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    if len(order) != len(indeg):
        bad = [v for v, d in indeg.items() if d > 0]
        raise GraphError("delay-free loop through " + ", ".join(bad[:6]) + ": the graph is not computable")
    # key = (time, nodes): lexicographic, so ties in time prefer the longer (I/O-to-I/O) path
    best = {v: (first[v] + t[v], 1) for v in order}
    prev: dict[str, str | None] = {v: None for v in order}
    for v in order:
        for w, wait in succ[v]:
            cand = (best[v][0] + wait + t[w], best[v][1] + 1)
            if cand > best[w]:
                best[w], prev[w] = cand, v
    end = max(order, key=lambda v: best[v]) if order else None
    cp = best[end][0] if end is not None else 0.0
    path = []
    while end is not None:
        path.append(end)
        end = prev[end]
    return cp, path[::-1]


def _loops(nodes: list[dict], edges: list[dict], limit: int = 20000) -> tuple[list[list[int]], bool]:
    """Simple cycles as lists of edge indices (DFS from each start node over higher-indexed nodes)."""
    idx = {n["id"]: i for i, n in enumerate(nodes)}
    # nodes that no loop can pass (nothing left before or after them) are dropped first: a feed-forward graph needs no search
    live = [(idx[e["from"]], idx[e["to"]], k) for k, e in enumerate(edges)]
    while True:
        has_in, has_out = {w for _, w, _ in live}, {v for v, _, _ in live}
        kept = [x for x in live if x[0] in has_in and x[1] in has_out]
        if len(kept) == len(live):
            break
        live = kept
    out = defaultdict(list)
    for v, w, k in live:
        out[v].append((w, k))
    cycles: list[list[int]] = []
    capped = False
    for s in range(len(nodes)):
        stack = [(s, iter(out[s]), [])]
        on_path = {s}
        while stack:
            v, it, path = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                stack.pop()
                on_path.discard(v)
                continue
            w, k = nxt
            if w == s:
                cycles.append(path + [k])
                if len(cycles) >= limit:
                    return cycles, True
            elif w > s and w not in on_path:
                on_path.add(w)
                stack.append((w, iter(out[w]), path + [k]))
    return cycles, capped


def _iteration_bound(nodes: list[dict], edges: list[dict]) -> dict:
    t = {n["id"]: float(n.get("time", 0) or 0) for n in nodes}
    cycles, capped = _loops(nodes, edges)
    best = None
    for c in cycles:
        tl = sum(t[edges[k]["to"]] for k in c)
        wl = sum(edges[k]["delay"] for k in c)
        if wl == 0:
            raise GraphError("delay-free loop: the graph is not computable")
        b = tl / wl
        if best is None or b > best[0]:
            best = (b, tl, wl, [edges[k]["from"] for k in c])
    if best is None:
        return {"value": 0.0, "loops": 0, "critical_loop": None, "capped": capped}
    return {"value": best[0], "loops": len(cycles), "critical_loop": {"nodes": best[3], "time": best[1], "delays": best[2]},
            "capped": capped}


def area_model(word_bits: int = 16, area_mult: float | None = None, area_add: float | None = None,
               area_reg: float | None = None) -> dict:
    W = int(word_bits)
    return {"A_M": W * W if area_mult is None else area_mult, "A_A": W if area_add is None else area_add,
            "A_R": W if area_reg is None else area_reg}


def analyze(graph: dict, t_mult: float = 2.0, t_add: float = 1.0, unit_ns: float = 1.0, word_bits: int = 16,
            parallelism: int | None = None, area_mult: float | None = None, area_add: float | None = None,
            area_reg: float | None = None) -> dict:
    """Compute the metrics of METRIC_DEFS for an SFG or DFG (or a folded architecture, folding.metrics)."""
    if isinstance(graph, dict) and graph.get("kind") == "folded":
        import folding
        return folding.metrics(graph, unit_ns, word_bits, area_mult, area_add, area_reg)
    kind, nodes, edges = _norm(graph)
    dfg = to_dfg(graph, t_mult, t_add)
    dn, de = dfg["nodes"], dfg["edges"]
    mults = sum(1 for n in dn if n.get("op") == "mult")
    indeg = defaultdict(int)
    for e in de:
        indeg[e["to"]] += 1
    # SFG: a node with k inputs is k-1 adders; DFG: an add node is one adder, or k-1 for a k-input add
    adds = sum(max(indeg[n["id"]] - 1, 1) for n in dn if n.get("op") == "add")
    delays = sum(e["delay"] for e in edges)
    fan = defaultdict(int)
    for e in edges:
        fan[e["from"]] = max(fan[e["from"]], e["delay"])
    registers = sum(fan.values())
    cp, cp_path = _critical_path(dn, de)
    ib = _iteration_bound(dn, de)
    inputs = [n["id"] for n in nodes if n.get("op") == "input"]
    bits = any(n.get("op") in ("fa", "ha", "cpa") for n in nodes)
    # the operands a and b of a multiplier belong to one sample (field operand): they do not make it 2-parallel
    operands = {n["operand"] for n in nodes if n.get("op") == "input" and n.get("operand")}
    L = int(parallelism) if parallelism else max(len(inputs) // max(len(operands), 1), 1)
    t_clk = cp
    t_sample = t_clk / L if L else t_clk
    t_sample_s = t_sample * unit_ns * 1e-9
    throughput = (1.0 / t_sample_s) if t_sample_s > 0 else None
    work = sum(float(n.get("time", 0) or 0) for n in dn)
    values = {
        "multipliers": mults, "adders": adds, "macs": round(mults / L, 3), "ops_per_sample": round((mults + adds) / L, 3),
        "delays": delays, "registers": registers, "critical_path": cp, "iteration_bound": ib["value"],
        "parallelism": L, "clock_period": t_clk, "sample_period": t_sample,
        "throughput": throughput, "data_rate": throughput * word_bits if throughput else None,
        "concurrency": round(work / cp, 3) if cp else None,
    }
    if area_mult is None and (graph.get("mult") or {}).get("level") == "word":
        area_mult = word_bits               # a "multiplier" is one row of W AND gates (mulword.py), not a W × W array
    am = area_model(word_bits, area_mult, area_add, area_reg)
    values["area"] = am["A_M"] * mults + am["A_A"] * adds + am["A_R"] * delays
    if bits:                                # bit-level design: count its cells; the word-level area and rate models do not apply
        import multiplier
        values = {**values, "multipliers": None, "adders": None, "macs": None, "ops_per_sample": None, "area": None, "data_rate": None, **multiplier.values(graph)}
    notes = []
    # the iteration bound is per iteration of the graph drawn (L samples when it is unfolded or parallel), so it bounds the clock
    if ib["value"] and ib["value"] > t_clk:
        notes.append("Clock period is below the iteration bound: not achievable as drawn; check the graph or the parameters.")
    elif ib["value"] and cp > ib["value"]:
        notes.append(f"Critical path {cp:g} u.t. exceeds the iteration bound {ib['value']:g} u.t.: retiming/pipelining can shorten the clock.")
    if not ib["value"] and cp:
        notes.append("Non-recursive graph: pipelining (feed-forward cutsets) can reduce the critical path to one operation.")
    return {
        "kind": kind, "name": graph.get("name"),
        "parameters": {"T_M": t_mult, "T_A": t_add, "unit_ns": unit_ns, "word_bits": word_bits, "L": L, "area_model": am},
        "values": values,
        "details": {"critical_path_nodes": cp_path, "critical_loop": ib["critical_loop"], "loops_found": ib["loops"],
                    "loop_search_capped": ib["capped"], "inputs": inputs,
                    "outputs": [n["id"] for n in nodes if n.get("op") == "output"]},
        "notes": notes,
        "definitions": {d["id"]: {k: d[k] for k in ("name", "unit", "definition", "defined_on")} | {
            "refs": [r | {"link": f"/files/{BOOK}#page={r['pdf_page']}"} for r in d["refs"]],
            **({"technique": d["technique"]} if d.get("technique") else {})} for d in METRIC_DEFS},
    }


# --------------------------------------------------------------------------- transformations
TRANSFORM_DEFS = [
    {"id": "transpose", "name": "Transposition (flow-graph reversal)", "applies_to": "sfg",
     "definition": "Reverse every branch and exchange inputs and outputs; gains and delays unchanged. Same transfer function for SISO linear SFGs.",
     "refs": [{"label": "§1.4.2 flow graph reversal, Fig. 1.22", "pdf_page": 52}], "technique": "T002", "params": {}},
    {"id": "retime", "name": "Retiming", "applies_to": "sfg|dfg",
     "definition": "Given an integer r(V) per node, w_r(e) = w(e) + r(V) − r(U) for every edge U→V. Legal if all w_r(e) ≥ 0. "
                   "Keeps the loop delays (and so the iteration bound).",
     "refs": [{"label": "§4.2.1 quantitative description of retiming", "pdf_page": 109}], "technique": "T020",
     "params": {"r": "object: node id → integer retiming value (missing = 0)"}},
    {"id": "unfold", "name": "J-unfolding", "applies_to": "sfg|dfg",
     "definition": "Each node U becomes J copies U_0…U_{J−1}; each edge U→V with w delays becomes J edges U_i → V_{(i+w) mod J} "
                   "with ⌊(i+w)/J⌋ delays. Produces a J-parallel (block) structure.",
     "refs": [{"label": "§5.2 unfolding algorithm", "pdf_page": 137}], "technique": "T026",
     "params": {"J": "unfolding factor ≥ 1"}},
    {"id": "pipeline", "name": "Pipelining at a feed-forward cutset", "applies_to": "sfg|dfg",
     "definition": "Add k delays to every edge of a feed-forward cutset (all cut edges go in the same direction from the input "
                   "side to the output side). Shortens the critical path, adds latency; the outputs are delayed by k.",
     "refs": [{"label": "§3.2 cutset and feed-forward cutset definitions", "pdf_page": 83}, {"label": "§4.4.1 pipelining as cutset retiming", "pdf_page": 115}],
     "technique": "T011", "params": {"edges": "list of [from, to] pairs forming the cutset", "k": "delays to add (default 1)",
                                     "gain": "on a cut multiplier branch, the multiplier 'before' (default) or 'after' the new registers (edge field delay_first)"}},
    {"id": "split", "name": "Multiplier split (first step of fine-grain pipelining)", "applies_to": "sfg",
     "definition": "Each selected multiplier branch U→V becomes two stages U→N (the multiplier's first stage, time m1, with the gain) and "
                   "N→V (second stage, time T_M − m1, with the branch delays), N a new node: a node split f = f₂ ∘ f₁. Same response; "
                   "a pipelining cut through the U→N edges then latches between the stages (fine-grain pipelining, Fig. 3.8).",
     "refs": [{"label": "§3.2.2 fine-grain pipelining, multiplier broken into 6 + 4 u.t.", "pdf_page": 86}], "technique": "T013",
     "params": {"edges": "list of [from, to] multiplier branches", "m1": "time of the first stage (0 < m1 < T_M)", "t_mult": "T_M (default 2)"}},
    {"id": "fold", "name": "Folding (time-multiplexing onto N-way shared units)", "applies_to": "sfg|dfg",
     "definition": "Each operation U gets a unit H_U and a folding order u < N (folding sets); edge U→V with w delays becomes a path "
                   "H_U → H_V with D_F = N·w − P_U + v − u registers, switched into H_V at N·l + v (eq. 6.1). Negative D_F is removed "
                   "by retiming with r(U) − r(V) ≤ ⌊D_F/N⌋ (6.5). The result is a folded architecture (kind 'folded'): fewer units, "
                   "sample period N clocks, output delayed by r(output) samples.",
     "refs": [{"label": "§6.2 folding equation (6.1)", "pdf_page": 167}, {"label": "§6.2 retiming for folding (6.5), Table 6.2", "pdf_page": 170},
              {"label": "§6.3–6.4 lifetime analysis, register minimization", "pdf_page": 173}], "technique": "T032",
     "params": {"N": "folding factor ≥ 1", "sets": "optional {op node: [unit, order]} (units M0, M1, … for multiplications, A0, … for additions); "
                "default: ASAP order, N per unit", "pipelined": "units pipelined to a 1 u.t. clock (P = ⌈T⌉, default) or one clock of max(T_M, T_A)",
                "t_mult": "T_M", "t_add": "T_A"}},
]


def cutset_side(nodes: list[dict], edges: list[dict], cut: set[tuple[str, str]]) -> tuple[set[str], str | None]:
    """The tail side S of a cut, as in Lean's `FeedForward S` (Cutset.lean): S = the nodes connected to a cut edge's tail
    once the cut edges are removed (undirected). The cut is a feed-forward cutset iff no head lies in S; then every edge
    from S to the rest is a cut edge and no edge goes back. Pipelining keeps the response up to latency k iff, in addition,
    every input is in S and every output is not (hin, hout of SFG.pipeline_response)."""
    adj = defaultdict(set)
    for e in edges:
        if (e["from"], e["to"]) not in cut:
            adj[e["from"]].add(e["to"]); adj[e["to"]].add(e["from"])
    S, stack = {a for a, _ in cut}, [a for a, _ in cut]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in S:
                S.add(w); stack.append(w)
    heads = sorted({b for _, b in cut} & S)
    if heads:
        return S, ("not a feed-forward cutset: removing the cut edges leaves " + ", ".join(heads) +
                   " connected to the tail side (the cut does not separate the graph, or an edge goes back)")
    return S, None


def transform(graph: dict, op: str, **params) -> dict:
    g = _transform(graph, op, **params)
    return {**g, "mult": graph["mult"]} if isinstance(graph, dict) and graph.get("mult") and "mult" not in g else g


def _transform(graph: dict, op: str, **params) -> dict:
    kind, nodes, edges = _norm(graph)
    name = graph.get("name") or "graph"
    if op == "transpose":
        if kind != "sfg":
            raise GraphError("transposition is defined for signal-flow graphs (kind 'sfg')")
        new_nodes = []
        for n in nodes:
            n = dict(n)
            if n.get("op") == "input":
                n["op"] = "output"
            elif n.get("op") == "output":
                n["op"] = "input"
            new_nodes.append(n)
        # reversing a branch also reverses the order of its multiplier and registers
        new_edges = [{**e, "from": e["to"], "to": e["from"], **({"delay_first": not e["delay_first"]} if "delay_first" in e else {})} for e in edges]
        return {"kind": kind, "name": f"transpose({name})", "nodes": new_nodes, "edges": new_edges}
    if op == "retime":
        r = {str(k): int(v) for k, v in (params.get("r") or {}).items()}
        unknown = set(r) - {n["id"] for n in nodes}
        if unknown:
            raise GraphError("unknown node(s) in r: " + ", ".join(sorted(unknown)))
        new_edges, bad = [], []
        for e in edges:
            w = e["delay"] + r.get(e["to"], 0) - r.get(e["from"], 0)
            if w < 0:
                bad.append(f"{e['from']}→{e['to']} gets {w}")
            new_edges.append({**e, "delay": w})
        if bad:
            raise GraphError("illegal retiming (negative delays): " + "; ".join(bad[:8]))
        return {"kind": kind, "name": f"retime({name})", "nodes": nodes, "edges": new_edges}
    if op == "split":
        TM = float(params.get("t_mult", 2.0))
        m1 = float(params.get("m1", TM / 2))
        if not 0 < m1 < TM:
            raise GraphError(f"stage times must be positive: 0 < m1 = {m1:g} < T_M = {TM:g}")
        sel = [(str(a), str(b)) for a, b in (params.get("edges") or [])]
        ids = {n["id"] for n in nodes}
        new_nodes, new_edges, done = list(nodes), [], set()
        for e in edges:
            key = (e["from"], e["to"])
            if key not in sel or key in done:
                new_edges.append(e)
                continue
            is_mult = e["multiplier"] if isinstance(e.get("multiplier"), bool) else not _is_unit_gain(e["gain"])
            if not is_mult or e.get("stage"):
                raise GraphError(f"{key[0]}→{key[1]} is not an unsplit multiplier branch")
            nid = f"{key[0]}~{key[1]}"
            while nid in ids:
                nid += "'"
            ids.add(nid)
            done.add(key)
            new_nodes.append({"id": nid, "split_of": [key[0], key[1]]})
            new_edges.append({**e, "to": nid, "delay": 0, "multiplier": True, "time": m1, "stage": 1})
            new_edges.append({"from": nid, "to": key[1], "gain": 1, "delay": e["delay"], "multiplier": False, "time": TM - m1, "stage": 2})
        missing = [f"{a}→{b}" for a, b in sel if (a, b) not in done]
        if missing:
            raise GraphError("not branches of the graph: " + ", ".join(missing))
        return {"kind": kind, "name": f"split({name})", "nodes": new_nodes, "edges": new_edges}
    if graph.get("kind") == "folded" if isinstance(graph, dict) else False:
        raise GraphError("a folded architecture is final here: go back to the design before folding to transform it")
    if op == "fold":
        import folding
        return folding.fold(graph, int(params.get("N", 2)), params.get("sets"), bool(params.get("pipelined", True)),
                            float(params.get("t_mult", 2.0)), float(params.get("t_add", 1.0)))
    if op == "unfold":
        J = int(params.get("J", 2))
        if J < 1:
            raise GraphError("J must be ≥ 1")
        new_nodes = [{**n, "id": f"{n['id']}_{i}", "copy_of": n["id"], "copy": i} for n in nodes for i in range(J)]
        new_edges = []
        for e in edges:
            for i in range(J):
                w = e["delay"]
                new_edges.append({**e, "from": f"{e['from']}_{i}", "to": f"{e['to']}_{(i + w) % J}", "delay": floor((i + w) / J)})
        return {"kind": kind, "name": f"unfold{J}({name})", "nodes": new_nodes, "edges": new_edges}
    if op == "pipeline":
        k = int(params.get("k", 1))
        cut = {(str(a), str(b)) for a, b in (params.get("edges") or [])}
        if not cut:
            raise GraphError("give the cutset as a list of [from, to] edges")
        found = {(e["from"], e["to"]) for e in edges}
        missing = cut - found
        if missing:
            raise GraphError("edges not in the graph: " + ", ".join(f"{a}→{b}" for a, b in missing))
        S, err = cutset_side(nodes, edges, cut)
        if err:
            raise GraphError(err)
        # gain "before" (default): the new registers follow the multiplier on a cut multiplier branch; "after": they precede it
        gpos = params.get("gain", "before")
        if gpos not in ("before", "after"):
            raise GraphError("gain must be 'before' or 'after' the new registers")
        new_edges = [{**e, "delay": e["delay"] + k, **({"delay_first": True} if gpos == "after" and _is_mult_edge(e) else {})}
                     if (e["from"], e["to"]) in cut else e for e in edges]
        return {"kind": kind, "name": f"pipeline({name})", "nodes": nodes, "edges": new_edges}
    if op in ("fastfir", "parallel"):
        taps = fir_taps(graph)
        if taps is None:
            raise GraphError("FFA restructuring applies to an N-tap FIR in direct form (fir_sfg / DSP.firDirectSFG)")
        F = str(params.get("ffa", "2" if op == "fastfir" else "plain2"))
        if op == "parallel" and not F.startswith("plain"):
            F = f"plain{F}"
        tab = ffa_tables().get(F)
        if tab is None:
            raise GraphError(f"unknown FFA {F!r}; known: {', '.join(ffa_tables())}")
        if len(taps) % tab["p"]:
            raise GraphError(f"{len(taps)} taps are not a multiple of the block size p = {tab['p']}")
        g = ffa_graph(tab, len(taps) // tab["p"], f"{op} {F} ({len(taps)} taps)", taps)
        return transpose_block(g, tab["p"]) if op == "fastfir" and params.get("transposed") in (True, "true", 1) else g
    raise GraphError(f"unknown transformation {op!r}; use one of: " + ", ".join(t["id"] for t in TRANSFORM_DEFS))


# --------------------------------------------------------------------------- fast FIR (FFA) graphs
# Transcription of DSP.Rules.ffaGraph (lean/DspKb/RulesMain.lean), same ids and edge order; the FFA tables (A, B, C)
# are read from fig318.json, which `lake exe dspkb-rules fig318` generates from FastFIR.ffa2 / ffa3 / plainFFA p.
# tests/test_ffa_py.py checks the graphs against the Lean-generated ones.
_FFA_TABLES: dict | None = None


def ffa_tables() -> dict:
    global _FFA_TABLES
    if _FFA_TABLES is None:
        import json as _json
        from pathlib import Path as _P
        d = _json.loads((_P(__file__).resolve().parent / "static" / "api" / "fig318.json").read_text())
        _FFA_TABLES = {f["name"]: f for f in d["configurator"]["ffas"] if f.get("valid")}
    return _FFA_TABLES


def _tap_label(F: dict, s: int, k: int, taps: list | None):
    p = F["p"]
    if taps is None or all(isinstance(t, str) for t in taps):
        name = (lambda j: f"h{j}") if taps is None else (lambda j: taps[j])
        ts = []
        for i in range(p):
            c, h = F["A"][s][i], name(p * k + i)
            if c != 0:
                ts.append(h if c == 1 else "−" + h if c == -1 else f"{c}·{h}")
        return ts[0] if len(ts) == 1 else "(" + " + ".join(ts) + ")"
    return sum(F["A"][s][i] * taps[p * k + i] for i in range(p))


def ffa_graph(F: dict | str, N: int, name: str = "", taps: list | None = None) -> dict:
    """DSP.Rules.ffaGraph F N': one FFA level with m sub-filters of N' taps (direct form), block delays."""
    if isinstance(F, str):
        if F not in ffa_tables():
            raise GraphError(f"unknown FFA {F!r}; known: {', '.join(ffa_tables())}")
        F = ffa_tables()[F]
    p, m = F["p"], F["m"]
    nodes, edges = [], []
    node = lambda i, op=None: ({"id": i, "op": op} if op else {"id": i})  # noqa: E731
    edge = lambda a, b, g, d, mult: {"from": a, "to": b, "gain": g, "delay": d, "multiplier": mult}  # noqa: E731
    for l in range(p):
        nodes.append(node(f"x{l}", "input"))
    for si in range(m):
        srcs = [l for l in range(p) if F["B"][si][l] != 0]
        first = f"s{si}t0"
        for k in range(N):
            nodes.append(node(f"s{si}t{k}"))
            nodes.append(node(f"s{si}a{k}"))
        if len(srcs) == 1:
            l, b = srcs[0], F["B"][si][srcs[0]]
            edges.append(edge(f"x{l}", first, 1, 0, False) if b == 1 else edge(f"x{l}", first, b, 0, b != -1))
        else:
            nodes.append(node(f"u{si}"))
            for l in srcs:
                b = F["B"][si][l]
                edges.append(edge(f"x{l}", f"u{si}", b, 0, b not in (1, -1)))
            edges.append(edge(f"u{si}", first, 1, 0, False))
        for k in range(N):
            if k + 1 < N:
                edges.append(edge(f"s{si}t{k}", f"s{si}t{k + 1}", 1, 1, False))
            edges.append(edge(f"s{si}t{k}", f"s{si}a{k}", _tap_label(F, si, k, taps), 0, True))
            if k + 1 < N:
                edges.append(edge(f"s{si}a{k}", f"s{si}a{k + 1}", 1, 0, False))
    for j in range(p):
        nodes.append(node(f"y{j}", "output"))
        for si in range(m):
            for d in (0, 1):
                c = F["C"][j][si][d]
                if c != 0:
                    edges.append(edge(f"s{si}a{N - 1}", f"y{j}", c, d, c not in (1, -1)))
    return {"kind": "sfg", "name": name, "nodes": nodes, "edges": edges}


def transpose_block(g: dict, p: int) -> dict:
    """The transposed p-parallel filter (Parhi §9.2.2.2, (9.27)–(9.29), Fig. 9.5; DSP.PFA.transpose_valid): reverse every branch and
    flip the order of the block: old output y_j is input x_{p−1−j}, old input x_l is output y_{p−1−l}."""
    t = transform(g, "transpose")
    ren = {f"y{j}": f"x{p - 1 - j}" for j in range(p)} | {f"x{l}": f"y{p - 1 - l}" for l in range(p)}
    for n in t["nodes"]:
        n["id"] = ren.get(n["id"], n["id"])
    for e in t["edges"]:
        e["from"], e["to"] = ren.get(e["from"], e["from"]), ren.get(e["to"], e["to"])
    return {**t, "name": f"transposed {g.get('name')}"}


def fir_taps(graph: dict) -> list | None:
    """The taps if the graph is exactly fir_sfg(taps, 'direct') (DSP.firDirectSFG), else None."""
    ts = {e["to"]: e.get("gain", 1) for e in graph.get("edges", []) if str(e.get("from", "")).startswith("t") and str(e.get("to", "")).startswith("a")}
    M = len(ts)
    if M == 0:
        return None
    try:
        taps = [ts[f"a{k}"] for k in range(M)]
    except KeyError:
        return None
    ref = fir_sfg(taps, "direct")
    key = lambda g: (sorted((n["id"], n.get("op", "")) for n in g["nodes"]),  # noqa: E731
                     sorted((e["from"], e["to"], int(e.get("delay", 0)), str(e.get("gain", 1))) for e in g["edges"]))
    return taps if key(ref) == key(graph) else None


# --------------------------------------------------------------------------- generators (Parhi examples)
def fir_sfg(b: list[float], form: str = "direct") -> dict:
    """M-tap FIR SFG exactly as DSP.firDirectSFG in lean/DspKb/FIR.lean (Fig. 1.22(a)); form='transposed' gives Fig. 1.22(b)."""
    M = len(b)
    if M < 1:
        raise GraphError("need at least one coefficient")
    nodes = [{"id": "x", "op": "input"}] + [{"id": f"t{k}"} for k in range(M)] + [{"id": f"a{k}"} for k in range(M)] + [{"id": "y", "op": "output"}]
    edges = [{"from": "x", "to": "t0", "delay": 0, "gain": 1}]
    edges += [{"from": f"t{i}", "to": f"t{i + 1}", "delay": 1, "gain": 1} for i in range(M - 1)]
    edges += [{"from": f"t{k}", "to": f"a{k}", "delay": 0, "gain": c, "multiplier": True} for k, c in enumerate(b)]
    edges += [{"from": f"a{i}", "to": f"a{i + 1}", "delay": 0, "gain": 1} for i in range(M - 1)]
    edges += [{"from": f"a{M - 1}", "to": "y", "delay": 0, "gain": 1}]
    g = {"kind": "sfg", "name": f"{M}-tap FIR, direct form (Fig. 1.22a)", "nodes": nodes, "edges": edges}
    if form == "transposed":
        g = transform(g, "transpose")
        g["name"] = f"{M}-tap FIR, transposed / data-broadcast form (Fig. 1.22b)"
    return g


EXAMPLES = {
    "fir4_direct": fir_sfg([1, -2, 3, 4], "direct"),
    "fir4_transposed": fir_sfg([1, -2, 3, 4], "transposed"),
    "iir1_fig1_23": {
        "kind": "dfg", "name": "y(n) = a·y(n−1) + x(n), Fig. 1.23(b): A = adder 2 u.t., B = multiplier 4 u.t.",
        "nodes": [{"id": "x", "op": "input", "time": 0}, {"id": "A", "op": "add", "time": 2},
                  {"id": "B", "op": "mult", "time": 4}, {"id": "y", "op": "output", "time": 0}],
        "edges": [{"from": "x", "to": "A", "delay": 0}, {"from": "A", "to": "B", "delay": 1},
                  {"from": "B", "to": "A", "delay": 0}, {"from": "A", "to": "y", "delay": 0}],
    },
}
