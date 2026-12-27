"use strict";
/* Graph metrics and transformations for SFGs and DFGs. Same algorithms as app/graphs.py
   (the Python version serves the API and the MCP tools analyze_graph / transform_graph).
   Graph JSON: {kind:"sfg"|"dfg", nodes:[{id, op, time}], edges:[{from, to, delay, gain, multiplier}]} */
(function () {
  class GraphError extends Error {}

  function norm(graph) {
    const kind = String(graph.kind || "dfg").toLowerCase();
    if (kind !== "sfg" && kind !== "dfg") throw new GraphError("kind must be 'sfg' or 'dfg'");
    const nodes = (graph.nodes || []).map((n) => ({ ...n, id: String(n.id) }));
    const ids = new Set(nodes.map((n) => n.id));
    const edges = (graph.edges || []).map((e0) => {
      const e = { ...e0, from: String(e0.from), to: String(e0.to) };
      for (const end of [e.from, e.to]) if (!ids.has(end)) { nodes.push({ id: end, op: "node" }); ids.add(end); }
      e.delay = parseInt(e.delay || 0, 10);
      if (e.delay < 0) throw new GraphError(`negative delay on ${e.from}→${e.to}`);
      if (e.gain === undefined) e.gain = 1;
      return e;
    });
    return { kind, nodes, edges };
  }
  const unitGain = (g) => (typeof g === "number" ? g === 1 : String(g).trim() === "" || Number(g) === 1);

  function toDFG(graph, TM = 2, TA = 1) {
    const { kind, nodes, edges } = norm(graph);
    if (kind === "dfg") {
      nodes.forEach((n) => { if (n.time === undefined) n.time = n.op === "mult" ? TM : n.op === "add" ? TA : 0; });
      return { kind, nodes, edges };
    }
    const indeg = {};
    edges.forEach((e) => { indeg[e.to] = (indeg[e.to] || 0) + 1; });
    const N = [], E = [], used = new Set(nodes.map((n) => n.id));
    for (const n of nodes) {
      const k = indeg[n.id] || 0;
      if (n.op === "input" || (n.op === "output" && k <= 1)) N.push({ id: n.id, op: n.op, time: 0 });
      else if (n.op === "output") N.push({ id: n.id, op: "add", port: "output", inputs: k, time: TA * (k - 1) });
      else N.push({ id: n.id, op: k > 1 ? "add" : "node", inputs: k, time: k > 1 ? TA * (k - 1) : 0 });
    }
    edges.forEach((e, i) => {
      const isMult = typeof e.multiplier === "boolean" ? e.multiplier : !unitGain(e.gain);
      if (!isMult) {
        if (e.stage === 2) {   // second stage of a split multiplier (fine-grain pipelining): its own operator, as in graphs.py
          const m2 = `×₂(${e.from}→${e.to})`;
          N.push({ id: m2, op: "mult2", time: +e.time || 0 });
          E.push({ from: e.from, to: m2, delay: 0 }, { from: m2, to: e.to, delay: e.delay });
        } else E.push({ from: e.from, to: e.to, delay: e.delay, ...(wireFactor(e.gain) !== 1 ? { sign: wireFactor(e.gain) } : {}) });   // a subtracting or shifting branch keeps its factor
        return;
      }
      let m = `×(${e.from}→${e.to})`;
      if (used.has(m)) m += `#${i}`;
      used.add(m);
      N.push({ id: m, op: "mult", gain: e.gain, time: e.time !== undefined && e.time !== null ? +e.time : TM });
      const first = !!e.delay_first;   // registers before the multiplier (gain·z⁻ᵈ = z⁻ᵈ·gain), as in graphs.py
      E.push({ from: e.from, to: m, delay: first ? e.delay : 0 }, { from: m, to: e.to, delay: first ? 0 : e.delay });
    });
    return { kind: "dfg", nodes: N, edges: E };
  }

  /** The number a branch without a multiplier scales by: 1, −1 (subtracted) or a power of two (shifted wires). */
  const wireFactor = (g) => { const f = g === undefined || g === null || g === "" ? 1 : Number(String(g).replace("−", "-")); return Number.isFinite(f) ? f : 1; };

  function criticalPath(nodes, edges) {
    const t = {}, succ = {}, indeg = {}, first = {};   // e.wait: extra time of a slow input pin (bit-level full adders), as in graphs.py
    nodes.forEach((n) => { t[n.id] = +n.time || 0; succ[n.id] = []; indeg[n.id] = 0; first[n.id] = 0; });
    edges.forEach((e) => { const wt = +e.wait || 0; if (e.delay === 0) { succ[e.from].push([e.to, wt]); indeg[e.to]++; } else first[e.to] = Math.max(first[e.to], wt); });
    const order = [], stack = Object.keys(indeg).filter((v) => indeg[v] === 0);
    while (stack.length) {
      const v = stack.pop(); order.push(v);
      for (const [w] of succ[v]) if (--indeg[w] === 0) stack.push(w);
    }
    if (order.length !== nodes.length) {
      const bad = Object.keys(indeg).filter((v) => indeg[v] > 0);
      throw new GraphError(`delay-free loop through ${bad.slice(0, 6).join(", ")}: the graph is not computable`);
    }
    // p. 31-32: a path runs from an input x(n) or a register output to an output y(n) or a register input.
    // Ports cost 0 u.t.; key (time, nodes) compared lexicographically, so ties prefer the path that also
    // covers the I/O ends (a maximal path, which cannot be extended), as in graphs.py _critical_path.
    const best = {}, hops = {}, prev = {};
    const better = (a, n, b, m) => a > b || (a === b && n > m);
    order.forEach((v) => { best[v] = first[v] + t[v]; hops[v] = 1; prev[v] = null; });
    for (const v of order) for (const [w, wt] of succ[v]) if (better(best[v] + wt + t[w], hops[v] + 1, best[w], hops[w])) { best[w] = best[v] + wt + t[w]; hops[w] = hops[v] + 1; prev[w] = v; }
    let end = null, cp = 0;
    for (const v of order) if (end === null || better(best[v], hops[v], best[end], hops[end])) end = v;
    if (end !== null) cp = best[end];
    const path = [];
    while (end !== null) { path.unshift(end); end = prev[end]; }
    return { cp, path };
  }

  function loops(nodes, edges, limit = 20000) {
    const idx = {}; nodes.forEach((n, i) => { idx[n.id] = i; });
    const out = nodes.map(() => []);
    let live = edges.map((e, k) => [idx[e.from], idx[e.to], k]);   // nodes that no loop can pass are dropped first, as in graphs.py
    for (;;) { const i = new Set(live.map((x) => x[1])), o = new Set(live.map((x) => x[0])), kept = live.filter((x) => i.has(x[0]) && o.has(x[1])); if (kept.length === live.length) break; live = kept; }
    live.forEach(([v, w, k]) => out[v].push([w, k]));
    const cycles = [];
    for (let s = 0; s < nodes.length; s++) {
      const stack = [[s, 0, []]], onPath = new Set([s]);
      while (stack.length) {
        const top = stack[stack.length - 1];
        const [v, i, path] = top;
        if (i >= out[v].length) { stack.pop(); onPath.delete(v); continue; }
        top[1]++;
        const [w, k] = out[v][i];
        if (w === s) { cycles.push([...path, k]); if (cycles.length >= limit) return { cycles, capped: true }; }
        else if (w > s && !onPath.has(w)) { onPath.add(w); stack.push([w, 0, [...path, k]]); }
      }
    }
    return { cycles, capped: false };
  }

  function iterationBound(nodes, edges) {
    const t = {}; nodes.forEach((n) => { t[n.id] = +n.time || 0; });
    const { cycles, capped } = loops(nodes, edges);
    let best = null;
    for (const c of cycles) {
      const tl = c.reduce((a, k) => a + t[edges[k].to], 0), wl = c.reduce((a, k) => a + edges[k].delay, 0);
      if (wl === 0) throw new GraphError("delay-free loop: the graph is not computable");
      if (!best || tl / wl > best.value) best = { value: tl / wl, time: tl, delays: wl, nodes: c.map((k) => edges[k].from) };
    }
    return { value: best ? best.value : 0, loop: best, loops: cycles.length, capped };
  }

  function analyze(graph, p = {}) {
    const TM = p.t_mult ?? 2, TA = p.t_add ?? 1, ns = p.unit_ns ?? 1, W = p.word_bits ?? 16;
    const { kind, nodes, edges } = norm(graph);
    const d = toDFG(graph, TM, TA);
    const indeg = {}; d.edges.forEach((e) => { indeg[e.to] = (indeg[e.to] || 0) + 1; });
    const mults = d.nodes.filter((n) => n.op === "mult").length;
    const adds = d.nodes.filter((n) => n.op === "add").reduce((a, n) => a + Math.max((indeg[n.id] || 0) - 1, 1), 0);
    const delays = edges.reduce((a, e) => a + e.delay, 0);
    const fan = {}; edges.forEach((e) => { fan[e.from] = Math.max(fan[e.from] || 0, e.delay); });
    const registers = Object.values(fan).reduce((a, b) => a + b, 0);
    const { cp, path } = criticalPath(d.nodes, d.edges);
    const ib = iterationBound(d.nodes, d.edges);
    const inputs = nodes.filter((n) => n.op === "input").map((n) => n.id);
    const operands = new Set(nodes.filter((n) => n.op === "input" && n.operand).map((n) => n.operand));   // a and b of a multiplier are one sample
    const L = p.parallelism ? +p.parallelism : Math.max(Math.floor(inputs.length / Math.max(operands.size, 1)), 1);
    const Ts = cp / L, Tss = Ts * ns * 1e-9;
    const thr = Tss > 0 ? 1 / Tss : null;
    const work = d.nodes.reduce((a, n) => a + (+n.time || 0), 0);
    const values = {
      multipliers: mults, adders: adds, macs: Math.round((mults / L) * 1000) / 1000, ops_per_sample: Math.round(((mults + adds) / L) * 1000) / 1000,
      delays, registers, critical_path: cp, iteration_bound: ib.value, parallelism: L, clock_period: cp, sample_period: Ts,
      throughput: thr, data_rate: thr ? thr * W : null, concurrency: cp ? Math.round((work / cp) * 1000) / 1000 : null,
    };
    // Area = A_M·mults + A_A·adds + A_R·delays (Lean DSP.Area.area); default word model A_M = W², A_A = A_R = W
    values.area = (p.area_mult ?? (graph.mult && graph.mult.level === "word" ? W : W * W)) * mults + (p.area_add ?? W) * adds + (p.area_reg ?? W) * delays;
    const notes = [];
    if (ib.value && ib.value > cp) notes.push("Clock period is below the iteration bound: not achievable as drawn.");   // T∞ is per iteration (L samples), so it bounds T_clk
    else if (ib.value && cp > ib.value) notes.push(`Critical path ${cp} u.t. exceeds the iteration bound ${ib.value} u.t.: retiming/pipelining can shorten the clock.`);
    if (!ib.value && cp) notes.push("Non-recursive graph: pipelining (feed-forward cutsets) can reduce the critical path to one operation.");
    return { kind, values, details: { critical_path_nodes: path, critical_loop: ib.loop, loops_found: ib.loops, inputs }, notes };
  }

  function transform(graph, op, params = {}) {
    const { kind, nodes, edges } = norm(graph);
    const name = graph.name || "graph";
    if (op === "transpose") {
      if (kind !== "sfg") throw new GraphError("transposition is defined for signal-flow graphs (kind 'sfg')");
      return { kind, name: `transpose(${name})`,
        nodes: nodes.map((n) => ({ ...n, op: n.op === "input" ? "output" : n.op === "output" ? "input" : n.op })),
        edges: edges.map((e) => ({ ...e, from: e.to, to: e.from, ...("delay_first" in e ? { delay_first: !e.delay_first } : {}) })) };
    }
    if (op === "retime") {
      const r = params.r || {}, bad = [];
      const unknown = Object.keys(r).filter((k) => !nodes.some((n) => n.id === k));
      if (unknown.length) throw new GraphError("unknown node(s) in r: " + unknown.sort().join(", "));
      const E = edges.map((e) => {
        const w = e.delay + (+r[e.to] || 0) - (+r[e.from] || 0);
        if (w < 0) bad.push(`${e.from}→${e.to} gets ${w}`);
        return { ...e, delay: w };
      });
      if (bad.length) throw new GraphError("illegal retiming (negative delays): " + bad.slice(0, 8).join("; "));
      return { kind, name: `retime(${name})`, nodes, edges: E };
    }
    if (op === "unfold") {
      const J = parseInt(params.J ?? 2, 10);
      if (!(J >= 1)) throw new GraphError("J must be ≥ 1");
      const N = [], E = [];
      for (const n of nodes) for (let i = 0; i < J; i++) N.push({ ...n, id: `${n.id}_${i}`, copy_of: n.id, copy: i });
      for (const e of edges) for (let i = 0; i < J; i++)
        E.push({ ...e, from: `${e.from}_${i}`, to: `${e.to}_${(i + e.delay) % J}`, delay: Math.floor((i + e.delay) / J) });
      return { kind, name: `unfold${J}(${name})`, nodes: N, edges: E };
    }
    if (op === "pipeline") {
      const k = parseInt(params.k ?? 1, 10);
      const cut = new Set((params.edges || []).map(([a, b]) => `${a}\u0000${b}`));
      if (!cut.size) throw new GraphError("give the cutset as a list of [from, to] edges");
      const have = new Set(edges.map((e) => `${e.from}\u0000${e.to}`));
      const missing = [...cut].filter((c) => !have.has(c));
      if (missing.length) throw new GraphError("edges not in the graph: " + missing.map((c) => c.replace("\u0000", "→")).join(", "));
      const succ = {};
      edges.forEach((e) => { if (!cut.has(`${e.from}\u0000${e.to}`)) (succ[e.from] ||= []).push(e.to); });
      const heads = [...cut].map((c) => c.split("\u0000")[1]), tails = new Set([...cut].map((c) => c.split("\u0000")[0]));
      const seen = new Set(heads), st = [...heads];
      while (st.length) for (const w of succ[st.pop()] || []) if (!seen.has(w)) { seen.add(w); st.push(w); }
      if ([...tails].some((t) => seen.has(t))) throw new GraphError("not a feed-forward cutset: the head side reaches back to the tail side");
      return { kind, name: `pipeline(${name})`, nodes,
        edges: edges.map((e) => (cut.has(`${e.from}\u0000${e.to}`) ? { ...e, delay: e.delay + k } : e)) };
    }
    throw new GraphError(`unknown transformation '${op}'`);
  }

  /** Editor model (sfg.js, numeric node ids, Lean numbering) → graph JSON. */
  function fromEditor(g) {
    const name = (id) => { const n = g.nodes.find((x) => x.id === id); return n ? n.name.replace(/[₀-₉]/g, (c) => "₀₁₂₃₄₅₆₇₈₉".indexOf(c)) : String(id); };
    return {
      kind: "sfg", name: `${g.M}-tap FIR, ${g.form} form`,
      nodes: g.nodes.map((n) => ({ id: name(n.id), op: n.id === g.input ? "input" : n.id === g.output ? "output" : "node" })),
      edges: g.branches.map((b) => ({ from: name(b.src), to: name(b.dst), delay: b.delay, gain: b.gain,
        ...(b.group === "taps" ? { multiplier: true } : {}) })),
    };
  }

  // ---------------------------------------------------------------- definitions + status bar
  let DEFS = null;
  async function defs() {
    if (!DEFS) DEFS = await fetch("/api/graph/definitions").then((r) => r.json());
    return DEFS;
  }
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  const si = (v, unit) => {
    if (v === null || v === undefined || !isFinite(v)) return "—";
    const P = [[1e12, "T"], [1e9, "G"], [1e6, "M"], [1e3, "k"]];
    for (const [f, p] of P) if (Math.abs(v) >= f) return `${(v / f).toPrecision(3)} ${p}${unit}`;
    return `${+v.toPrecision(3)} ${unit}`;
  };
  const num = (v) => (v === null || v === undefined ? "—" : Number.isInteger(v) ? String(v) : (+v).toFixed(2).replace(/\.?0+$/, ""));
  const fmtVal = (id, v) => (id === "throughput" ? si(v, "S/s") : id === "data_rate" ? si(v, "bit/s")
    : ["critical_path", "iteration_bound", "clock_period", "sample_period"].includes(id) ? `${num(v)} u.t.` : num(v));
  const bookLink = (D, r) => `/#page/${r.pdf_page}`;   // in-app book viewer (OCR text + scan link), new tab

  /** Tooltip text + links for one metric. */
  function defHtml(D, id) {
    const m = D.metrics.find((x) => x.id === id);
    if (!m) return "";
    const refs = m.refs.map((r) => `<a href="${bookLink(D, r)}" target="_blank" title="open this book page in a new tab">${esc(r.label)} (pdf p. ${r.pdf_page})</a>`).join("; ");
    const tech = m.technique ? ` · technique <a href="#${m.technique}">${m.technique}</a>` : "";
    return `${esc(m.definition)}${m.defined_on ? `<br><span class="muted">defined on: ${esc(m.defined_on)}</span>` : ""}${refs ? `<br><span class="refs">${refs}</span>` : `<br><span class="refs muted">derived measure</span>`}${tech}`;
  }

  const BAR = [
    ["multipliers", "×", "Multipliers"], ["adders", "+", "Adders"], ["macs", "MAC", "MAC / sample"],
    ["delays", "z⁻¹", "Delays"], ["registers", "R", "Registers (shared)"], ["critical_path", "Tcp", "Critical path"],
    ["iteration_bound", "T∞", "Iteration bound"], ["parallelism", "L", "Parallelism"], ["sample_period", "Ts", "Sample period"],
    ["throughput", "fs", "Throughput"], ["data_rate", "BW", "Data rate (in)"], ["area", "A", "Area (W² mult, W add/reg)"],
  ];

  /** A status bar under an editor. getGraph() returns graph JSON for L = 1. */
  class StatusBar {
    constructor(host, getGraph, opts = {}) {
      this.host = host; this.getGraph = getGraph;
      this.p = { t_mult: 2, t_add: 1, unit_ns: 1, word_bits: 16, L: 1, ...opts };
      host.classList.add("statusbar");
      host.innerHTML = `<div class="sb-chips"></div>
        <div class="sb-params">
          <label title="Multiplier time T_M in time units">T<sub>M</sub> <input type="number" min="0" step="0.5" data-p="t_mult" value="${this.p.t_mult}"></label>
          <label title="Adder time T_A in time units">T<sub>A</sub> <input type="number" min="0" step="0.5" data-p="t_add" value="${this.p.t_add}"></label>
          <label title="Nanoseconds per time unit">ns/u.t. <input type="number" min="0.01" step="0.1" data-p="unit_ns" value="${this.p.unit_ns}"></label>
          <label title="Word length W in bits">W <input type="number" min="1" step="1" data-p="word_bits" value="${this.p.word_bits}"></label>
          <label title="Degree of parallelism: the metrics are computed on the L-unfolded graph (Parhi §5.2, block size L, §3.3); the drawing stays at L = 1">L
            <select data-p="L">${[1, 2, 3, 4, 8].map((l) => `<option ${l === this.p.L ? "selected" : ""}>${l}</option>`).join("")}</select></label>
          <a class="sb-more" href="#lean/graph-metrics" title="All definitions, graph input and transformations">definitions &amp; analyzer ›</a>
        </div>
        <div class="sb-def"></div>`;
      host.querySelectorAll("[data-p]").forEach((i) => i.addEventListener("input", (e) => {
        this.p[e.target.dataset.p] = Number(e.target.value); this.update();
      }));
      defs().then(() => this.update());
    }
    update() {
      if (!DEFS) return;
      const C = this.host.querySelector(".sb-chips");
      let r, g = this.getGraph();
      try {
        if (this.p.L > 1) g = transform(g, "unfold", { J: this.p.L });
        r = analyze(g, this.p);
      } catch (e) { C.innerHTML = `<span class="bad">${esc(e.message)}</span>`; return; }
      this.last = r;
      C.innerHTML = BAR.map(([id, sym, label]) => `<button class="chip" data-m="${id}" title="${esc(label)}: click for the definition">
          <span class="sym">${sym}</span><span class="v">${esc(fmtVal(id, r.values[id]))}</span><span class="lab">${label}</span></button>`).join("");
      C.querySelectorAll(".chip").forEach((b) => b.addEventListener("click", () => this.showDef(b.dataset.m)));
      if (this.cur) this.showDef(this.cur, true);
    }
    showDef(id, keep) {
      const D = this.host.querySelector(".sb-def");
      if (!keep && this.cur === id) { this.cur = null; D.innerHTML = ""; this.host.querySelectorAll(".chip").forEach((c) => c.classList.remove("on")); return; }
      this.cur = id;
      this.host.querySelectorAll(".chip").forEach((c) => c.classList.toggle("on", c.dataset.m === id));
      const m = DEFS.metrics.find((x) => x.id === id), r = this.last;
      let extra = "";
      if (id === "critical_path" && r) extra = `<br><span class="muted">path: ${esc(r.details.critical_path_nodes.join(" → "))}</span>`;
      if (id === "iteration_bound" && r) extra = r.details.critical_loop ? `<br><span class="muted">critical loop ${esc(r.details.critical_loop.nodes.join(" → "))}: t = ${r.details.critical_loop.time}, w = ${r.details.critical_loop.delays}</span>` : `<br><span class="muted">no loops: non-recursive</span>`;
      if (id === "parallelism" && this.p.L > 1) extra = `<br><span class="muted">computed on the ${this.p.L}-unfolded graph</span>`;
      const notes = r && r.notes.length ? `<div class="sb-notes">${r.notes.map(esc).join("<br>")}</div>` : "";
      D.innerHTML = `<b>${esc(m.name)}</b> <span class="muted">(${esc(m.unit)})</span>: ${defHtml(DEFS, id)}${extra}${notes}`;
    }
  }

  window.GraphMetrics = { analyze, transform, toDFG, fromEditor, GraphError, defs, defHtml, fmtVal, StatusBar, BAR };
})();
