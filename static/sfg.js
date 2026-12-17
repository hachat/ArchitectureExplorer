"use strict";
/* Interactive signal-flow-graph editor for the classical N-tap FIR filter.
   The graph is built exactly like DSP.firDirectSFG in lean/DspKb/FIR.lean (same node ids, same
   branch order), rendered in the monochrome line-drawing style of Parhi's figures, on a snap grid.
   Interactions: drag nodes (snap to grid), pan (drag background), zoom (wheel), click nodes/branches
   to inspect their Lean terms, step a simulation, auto-layout with ELK (Eclipse Layout Kernel). */
(function () {
  const NS = "http://www.w3.org/2000/svg";
  const GRID = 20;
  const snap = (v) => Math.round(v / GRID) * GRID;
  const el = (tag, attrs = {}, parent) => {
    const e = document.createElementNS(NS, tag);
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
    if (parent) parent.appendChild(e);
    return e;
  };
  const sub = (k) => String(k).split("").map((d) => "₀₁₂₃₄₅₆₇₈₉"[+d] ?? d).join("");

  /** Build the model exactly as Lean's DSP.firDirectSFG b (Parhi Fig. 1.22(a)): same node ids, same branch order. */
  function firDirectSFG(h) {
    const M = h.length;
    const nodes = [{ id: 0, kind: "io", k: 0, name: "s" }];
    for (let k = 0; k < M; k++) nodes.push({ id: 1 + k, kind: "tap", k, name: `t${sub(k)}` });
    for (let k = 0; k < M; k++) nodes.push({ id: 1 + M + k, kind: "sum", k, name: `a${sub(k)}` });
    nodes.push({ id: 2 * M + 1, kind: "io", k: 1, name: "y" });
    const branches = [{ src: 0, dst: 1, gain: 1, delay: 0, group: "source", k: 0 }];
    for (let i = 0; i < M - 1; i++) branches.push({ src: 1 + i, dst: 2 + i, gain: 1, delay: 1, group: "delayLine", k: i });
    h.forEach((c, k) => branches.push({ src: 1 + k, dst: 1 + M + k, gain: c, delay: 0, group: "taps", k }));
    for (let i = 0; i < M - 1; i++) branches.push({ src: 1 + M + i, dst: 2 + M + i, gain: 1, delay: 0, group: "adders", k: i });
    branches.push({ src: 2 * M, dst: 2 * M + 1, gain: 1, delay: 0, group: "sink", k: 0 });
    branches.forEach((b, i) => { b.idx = i; });
    return { M, N: M, numNodes: 2 * M + 2, input: 0, output: 2 * M + 1, nodes, branches, form: "direct" };
  }
  /** DSP.SFG.transpose: reverse every branch, exchange input and output (Parhi §1.4.2). */
  function transpose(g) {
    return { ...g, input: g.output, output: g.input, form: g.form === "direct" ? "transposed" : "direct",
      branches: g.branches.map((b) => ({ ...b, src: b.dst, dst: b.src })) };
  }

  /** Generic SFG evaluation, same recursion as SFG.nodeSignal in Lean (fuel-bounded). */
  function nodeSignal(g, x, fuel, k, n) {
    if (fuel === 0) return 0;
    if (k === g.input) return x(n);
    let s = 0;
    for (const b of g.branches) if (b.dst === k) {
      const v = b.delay <= n ? nodeSignal(g, x, fuel - 1, b.src, n - b.delay) : 0;
      s += b.gain * v;
    }
    return s;
  }
  const response = (g, x, n) => nodeSignal(g, x, g.numNodes, g.output, n);
  /** Specification: firSpec h x n = Σ h(k)·x(n−k). */
  const firSpec = (h, x, n) => h.reduce((a, c, k) => a + c * (k <= n ? x(n - k) : 0), 0);

  const INPUTS = {
    impulse: { label: "impulse δ(n)", f: (n) => (n === 0 ? 1 : 0) },
    step: { label: "step u(n)", f: () => 1 },
    ramp: { label: "ramp n", f: (n) => n },
    alt: { label: "(−1)ⁿ", f: (n) => (n % 2 ? -1 : 1) },
    rand: { label: "random", f: null },
  };

  class SFGEditor {
    constructor(host, opts = {}) {
      this.host = host;
      this.opts = opts;
      this.h = opts.h || [1, -2, 3, 4];
      this.form = opts.form || "direct";
      this.mode = "sfg";
      this.view = { x: 0, y: 0, s: 1 };
      this.t = 0;                       // simulation time n
      this.inputKind = "impulse";
      this.rand = Array.from({ length: 64 }, () => Math.round(Math.random() * 8 - 4));
      this.sel = null;
      this.showValues = true;
      this.buildDom();
      this.rebuild();
    }

    get x() { return this.inputKind === "rand" ? (n) => (n >= 0 && n < 64 ? this.rand[n] : 0) : INPUTS[this.inputKind].f; }

    buildDom() {
      const H = this.host;
      H.innerHTML = `
      <div class="sfg-wrap">
        <div class="sfg-toolbar">
          <label>taps N <input type="number" class="nN" min="1" max="10" value="${this.h.length}"></label>
          <span class="sep"></span>
          <button class="f-dir" title="Direct form, Parhi Fig. 1.22(a)">Direct</button>
          <button class="f-tr" title="Transposed = data-broadcast form, Parhi Fig. 1.22(b) / Fig. 1.21">Transposed</button>
          <span class="sep"></span>
          <button class="m-sfg on" title="Signal-flow graph (Parhi §1.4.2)">SFG</button>
          <button class="m-bd" title="Block diagram (Parhi §1.4.1)">Block diagram</button>
          <span class="sep"></span>
          <button class="b-reset" title="Canonical layout">Reset layout</button>
          <button class="b-elk" title="Automatic layered layout with the Eclipse Layout Kernel">Auto-layout (ELK)</button>
          <button class="b-fit">Fit</button>
          <span class="sep"></span>
          <label>input <select class="s-in">${Object.entries(INPUTS).map(([k, v]) => `<option value="${k}">${v.label}</option>`).join("")}</select></label>
          <button class="b-step" title="Advance one sample">Step ▸</button>
          <button class="b-play">Play</button>
          <button class="b-t0" title="Back to n = 0">⟲</button>
          <label><input type="checkbox" class="c-val" checked> values</label>
          <span class="sep"></span>
          <button class="b-lean" title="Copy a Lean #eval for this filter">Copy Lean #eval</button>
        </div>
        <div class="sfg-coeffs"></div>
        <svg class="sfg"></svg>
        <div class="sfg-status"></div>
        <div class="sfg-foot">
          <div class="sfg-inspect"></div>
          <div class="sfg-plot"></div>
        </div>
      </div>`;
      this.svg = H.querySelector("svg.sfg");
      const q = (s) => H.querySelector(s);
      q(".nN").addEventListener("change", (e) => {
        const N = Math.max(1, Math.min(10, +e.target.value || 1));
        e.target.value = N;
        const h = this.h.slice(0, N);
        while (h.length < N) h.push(1);
        this.h = h; this.rebuild();
      });
      q(".f-dir").addEventListener("click", () => { this.form = "direct"; this.rebuild(); });
      q(".f-tr").addEventListener("click", () => { this.form = "transposed"; this.rebuild(); });
      q(".m-sfg").addEventListener("click", () => this.setMode("sfg"));
      q(".m-bd").addEventListener("click", () => this.setMode("block"));
      q(".b-reset").addEventListener("click", () => { this.canonicalLayout(); this.render(); this.fit(); });
      q(".b-elk").addEventListener("click", () => this.elkLayout());
      q(".b-fit").addEventListener("click", () => this.fit());
      q(".s-in").addEventListener("change", (e) => { this.inputKind = e.target.value; this.render(); });
      q(".b-step").addEventListener("click", () => this.step());
      q(".b-t0").addEventListener("click", () => { this.t = 0; this.render(); });
      q(".b-play").addEventListener("click", (e) => this.togglePlay(e.target));
      q(".c-val").addEventListener("change", (e) => { this.showValues = e.target.checked; this.render(); });
      q(".b-lean").addEventListener("click", (e) => {
        const fn = this.form === "direct" ? "DSP.firDirectSFG" : "DSP.firTransposedSFG";
        const txt = `#eval ((${fn} [${this.h.join(", ")}]).response DSP.impulse).take ${this.h.length + 3}`;
        navigator.clipboard?.writeText(txt);
        e.target.textContent = "Copied ✓"; setTimeout(() => { e.target.textContent = "Copy Lean #eval"; }, 1400);
      });
      this.installPanZoom();
      if (window.GraphMetrics) this.status = new GraphMetrics.StatusBar(q(".sfg-status"), () => GraphMetrics.fromEditor(this.g));
    }

    renderCoeffs() {
      const C = this.host.querySelector(".sfg-coeffs");
      C.innerHTML = `<span class="muted">coefficients</span>` + this.h.map((c, k) =>
        `<label>h(${k}) <input type="number" step="1" data-k="${k}" value="${c}"></label>`).join("");
      C.querySelectorAll("input").forEach((i) => i.addEventListener("input", (e) => {
        this.h[+e.target.dataset.k] = Number(e.target.value) || 0;
        this.g.branches.filter((b) => b.group === "taps").forEach((b) => { b.gain = this.h[b.k]; });
        this.render();
        this.opts.onChange && this.opts.onChange({ h: this.h.slice(), form: this.form, structural: false });
      }));
    }

    rebuild() {
      this.g = firDirectSFG(this.h);
      if (this.form === "transposed") this.g = transpose(this.g);
      this.host.querySelector(".f-dir").classList.toggle("on", this.form === "direct");
      this.host.querySelector(".f-tr").classList.toggle("on", this.form === "transposed");
      this.host.querySelector(".nN").value = this.h.length;
      this.renderCoeffs();
      this.canonicalLayout();
      this.sel = null;
      this.opts.onChange && this.opts.onChange({ h: this.h.slice(), form: this.form, structural: true });
      this.render();
      this.fit();
    }

    setMode(m) {
      this.mode = m;
      this.host.querySelector(".m-sfg").classList.toggle("on", m === "sfg");
      this.host.querySelector(".m-bd").classList.toggle("on", m === "block");
      this.render();
    }

    /** Parhi's Fig. 1.22 drawing: delay line on top, adder chain below, taps vertical,
        source node left of t₀ and sink node right of a_{M−1}. The transposed form keeps the
        positions with every branch reversed, as in Fig. 1.22(b). */
    canonicalLayout() {
      const { M } = this.g;
      const dx = 160, x0 = 140, yTop = 100, yBot = 260;
      for (const n of this.g.nodes) {
        if (n.kind === "io") { n.x = n.id === 0 ? x0 - 100 : x0 + (M - 1) * dx + 100; n.y = n.id === 0 ? yTop : yBot; continue; }
        n.x = x0 + n.k * dx;
        n.y = n.kind === "tap" ? yTop : yBot;
      }
    }

    async elkLayout() {
      if (!window.ELK) return;
      const elk = new window.ELK();
      const graph = {
        id: "root",
        layoutOptions: {
          "elk.algorithm": "layered", "elk.direction": "RIGHT",
          "elk.layered.spacing.nodeNodeBetweenLayers": "100", "elk.spacing.nodeNode": "80",
          "elk.layered.nodePlacement.strategy": "BRANDES_KOEPF",
        },
        children: this.g.nodes.map((n) => ({ id: "n" + n.id, width: 24, height: 24 })),
        edges: this.g.branches.map((b) => ({ id: "e" + b.idx, sources: ["n" + b.src], targets: ["n" + b.dst] })),
      };
      const res = await elk.layout(graph);
      for (const c of res.children) {
        const n = this.g.nodes[+c.id.slice(1)];
        n.x = snap(c.x + 80); n.y = snap(c.y + 80);
      }
      this.render(); this.fit();
    }

    step() { this.t += 1; this.render(); }
    togglePlay(btn) {
      if (this.timer) { clearInterval(this.timer); this.timer = null; btn.textContent = "Play"; btn.classList.remove("on"); return; }
      btn.textContent = "Pause"; btn.classList.add("on");
      this.timer = setInterval(() => { this.t = (this.t + 1) % 24; this.render(); }, 700);
    }

    // ------------------------------------------------------------ view (pan / zoom)
    applyView() { this.world.setAttribute("transform", `translate(${this.view.x},${this.view.y}) scale(${this.view.s})`); }
    toWorld(cx, cy) {
      const r = this.svg.getBoundingClientRect();
      return { x: (cx - r.left - this.view.x) / this.view.s, y: (cy - r.top - this.view.y) / this.view.s };
    }
    fit() {
      const xs = this.g.nodes.map((n) => n.x), ys = this.g.nodes.map((n) => n.y);
      const minX = Math.min(...xs) - 70, maxX = Math.max(...xs) + 70;
      const minY = Math.min(...ys) - 70, maxY = Math.max(...ys) + 70;
      const r = this.svg.getBoundingClientRect();
      const W = r.width || 900, Hh = r.height || 440;
      const s = Math.min(W / (maxX - minX), Hh / (maxY - minY), 1.6);
      this.view = { s, x: (W - (maxX - minX) * s) / 2 - minX * s, y: (Hh - (maxY - minY) * s) / 2 - minY * s };
      this.applyView();
    }
    installPanZoom() {
      const svg = this.svg;
      let drag = null;
      svg.addEventListener("pointerdown", (e) => {
        const nodeEl = e.target.closest("g.n");
        if (nodeEl) {
          const n = this.g.nodes[+nodeEl.dataset.id];
          const p = this.toWorld(e.clientX, e.clientY);
          drag = { type: "node", n, ox: p.x - n.x, oy: p.y - n.y, moved: false };
        } else if (!e.target.closest("g.e")) {
          drag = { type: "pan", sx: e.clientX, sy: e.clientY, vx: this.view.x, vy: this.view.y, moved: false };
          svg.classList.add("panning");
        } else return;
        svg.setPointerCapture(e.pointerId);
      });
      svg.addEventListener("pointermove", (e) => {
        if (!drag) return;
        if (drag.type === "node") {
          const p = this.toWorld(e.clientX, e.clientY);
          const nx = snap(p.x - drag.ox), ny = snap(p.y - drag.oy);
          if (nx !== drag.n.x || ny !== drag.n.y) { drag.n.x = nx; drag.n.y = ny; drag.moved = true; this.render(); }
        } else {
          this.view.x = drag.vx + e.clientX - drag.sx; this.view.y = drag.vy + e.clientY - drag.sy;
          drag.moved = true; this.applyView();
        }
      });
      const end = (e) => {
        if (!drag) return;
        if (drag.type === "node" && !drag.moved) this.select({ kind: "node", id: drag.n.id });
        if (drag.type === "pan" && !drag.moved) this.select(null);
        drag = null; svg.classList.remove("panning");
      };
      svg.addEventListener("pointerup", end);
      svg.addEventListener("pointercancel", end);
      svg.addEventListener("wheel", (e) => {
        e.preventDefault();
        const r = svg.getBoundingClientRect();
        const mx = e.clientX - r.left, my = e.clientY - r.top;
        const f = Math.exp(-e.deltaY * 0.0015);
        const s = Math.max(0.3, Math.min(4, this.view.s * f));
        this.view.x = mx - (mx - this.view.x) * (s / this.view.s);
        this.view.y = my - (my - this.view.y) * (s / this.view.s);
        this.view.s = s; this.applyView();
      }, { passive: false });
      svg.addEventListener("click", (e) => {
        const eg = e.target.closest("g.e");
        if (eg) this.select({ kind: "branch", idx: +eg.dataset.idx });
      });
    }

    select(s) {
      this.sel = s;
      this.render();
      this.opts.onSelect && this.opts.onSelect(s ? this.leanInfo(s) : null);
    }

    // ------------------------------------------------------------ Lean correspondence
    leanInfo(s) {
      const { M } = this.g;
      const fn = this.g.form === "direct" ? "DSP.firDirectSFG b" : "DSP.firTransposedSFG b";
      if (s.kind === "node") {
        const n = this.g.nodes[s.id];
        const role = n.id === this.g.input ? `input (source) node, g.input = ${n.id}` : n.id === this.g.output ? `output (sink) node, g.output = ${n.id}` :
          n.kind === "tap" ? "delay-line node" : "adder-chain node";
        let sig = "";
        if (this.g.form === "direct") {
          sig = n.kind === "io" ? (n.id === 0 ? "x(n)" : "y(n) = Σ b(k)·x(n − k)") : n.kind === "tap" ? (n.k === 0 ? "x(n)" : `x(n − ${n.k})`)
            : this.h.slice(0, n.k + 1).map((_, i) => `b(${i})·x(n${i ? " − " + i : ""})`).join(" + ");
        } else {
          sig = n.kind === "io" ? (n.id === this.g.input ? "x(n)" : "y(n) = Σ b(k)·x(n − k)") : n.kind === "sum" ? "x(n)  (broadcast)"
            : this.h.slice(n.k).map((_, j) => `b(${n.k + j})·x(n${j ? " − " + j : ""})`).join(" + ");
        }
        return { kind: "node", title: `node ${n.id}  (${n.name}, ${role})`, group: n.kind === "io" ? (n.id === 0 ? "source" : "sink") : n.kind === "tap" ? "delayLine" : "adders",
          lean: `-- signal at node ${n.id}\n(${fn}).nodeSignal x (2 * ${M} + 2) ${n.id}\n-- = ${sig}` };
      }
      const b = this.g.branches[s.idx];
      const what = { source: "source branch (gain 1)", sink: "sink branch (gain 1)", delayLine: "delay-line branch: one z⁻¹",
        taps: `tap multiplier b(${b.k})`, adders: this.g.form === "direct" ? "adder-chain branch (gain 1)" : "broadcast branch (gain 1)" }[b.group];
      const tr = this.g.form === "transposed";
      return { kind: "branch", title: `branch ${b.idx}: ${this.g.nodes[b.src].name} → ${this.g.nodes[b.dst].name}  (${what})`, group: b.group,
        lean: `-- element ${b.k} of \`${b.group}\` in DSP.firDirectSFG${tr ? ", reversed by SFG.transpose" : ""}\n` +
          `{ src := ${b.src}, dst := ${b.dst}, gain := ${b.gain}, delay := ${b.delay} } : DSP.Branch Int` };
    }

    // ------------------------------------------------------------ rendering
    render() {
      const svg = this.svg;
      svg.innerHTML = "";
      const defs = el("defs", {}, svg);
      const pat = el("pattern", { id: "sfg-grid", width: GRID, height: GRID, patternUnits: "userSpaceOnUse" }, defs);
      el("circle", { cx: 0.5, cy: 0.5, r: 0.9, fill: "#c9c6bb" }, pat);
      const pat5 = el("pattern", { id: "sfg-grid5", width: GRID * 5, height: GRID * 5, patternUnits: "userSpaceOnUse" }, defs);
      el("rect", { width: GRID * 5, height: GRID * 5, fill: "url(#sfg-grid)" }, pat5);
      el("path", { d: `M ${GRID * 5} 0 L 0 0 0 ${GRID * 5}`, fill: "none", stroke: "#ebe8df", "stroke-width": 1 }, pat5);
      this.world = el("g", {}, svg);
      this.applyView();
      el("rect", { x: -4000, y: -4000, width: 10000, height: 10000, fill: "url(#sfg-grid5)" }, this.world);

      const x = this.x, n = this.t, g = this.g;
      const val = (id) => nodeSignal(g, x, g.numNodes, id, n);
      const E = el("g", {}, this.world), Nd = el("g", {}, this.world), L = el("g", {}, this.world);

      this.indeg = {};
      for (const b of g.branches) this.indeg[b.dst] = (this.indeg[b.dst] || 0) + 1;
      for (const b of g.branches) this.drawBranch(E, L, b, val);
      for (const nd of g.nodes) this.drawNode(Nd, L, nd, val);

      // time + check
      const yN = response(g, x, n), spec = firSpec(this.h, x, n);
      const info = el("text", { x: Math.min(...g.nodes.map((q) => q.x)) - 20, y: Math.min(...g.nodes.map((q) => q.y)) - 50, class: "lbl small" }, L);
      info.textContent = `${g.form === "direct" ? "direct form, Fig. 1.22(a)" : "transposed (data-broadcast) form, Fig. 1.22(b)"}    n = ${n}`;
      this.renderInspector(yN, spec);
      this.renderPlot();
      if (this.status && this.status.sig !== this.sig()) { this.status.sig = this.sig(); this.status.update(); }
    }

    terminal(E, L, x1, y1, x2, y2, label, side) {
      const gE = el("g", {}, E);
      el("line", { x1, y1, x2, y2, class: "edge" }, gE);
      this.arrow(gE, x1, y1, x2, y2);
      const t = el("text", { x: side === "left" ? x1 - 8 : x2 + 8, y: y1 + 5, class: "lbl it", "text-anchor": side === "left" ? "end" : "start" }, L);
      t.textContent = label;
      if (this.showValues) {
        const v = side === "left" ? this.x(this.t) : response(this.g, this.x, this.t);
        const tv = el("text", { x: side === "left" ? x1 - 8 : x2 + 8, y: y1 + 22, class: "val", "text-anchor": side === "left" ? "end" : "start" }, L);
        tv.textContent = `= ${fmt(v)}`;
      }
    }

    arrow(parent, x1, y1, x2, y2, at = 0.5) {
      const mx = x1 + (x2 - x1) * at, my = y1 + (y2 - y1) * at;
      const a = Math.atan2(y2 - y1, x2 - x1) * 180 / Math.PI;
      el("path", { d: "M 6 0 L -5 -4.5 L -5 4.5 Z", class: "arrow", transform: `translate(${mx},${my}) rotate(${a})` }, parent);
    }

    drawBranch(E, L, b, val) {
      const s = this.g.nodes[b.src], d = this.g.nodes[b.dst];
      const gE = el("g", { class: "e" + (this.sel && this.sel.kind === "branch" && this.sel.idx === b.idx ? " sel" : ""), "data-idx": b.idx }, E);
      const len = Math.hypot(d.x - s.x, d.y - s.y) || 1;
      const ux = (d.x - s.x) / len, uy = (d.y - s.y) / len;     // along
      const px = -uy, py = ux;                                   // perpendicular (left of travel)
      const mx = (s.x + d.x) / 2, my = (s.y + d.y) / 2;
      const ang = Math.atan2(uy, ux) * 180 / Math.PI;
      el("line", { x1: s.x, y1: s.y, x2: d.x, y2: d.y, class: "edge-hit" }, gE);
      const block = this.mode === "block";
      const isAdd = (q) => block && (this.indeg[q.id] || 0) >= 2;
      const rS = isAdd(s) ? 12 : (s.kind === "io" ? 7 : 0), rD = isAdd(d) ? 12 : (d.kind === "io" ? 7 : 0);
      const sx = s.x + ux * rS, sy = s.y + uy * rS, ex = d.x - ux * rD, ey = d.y - uy * rD;
      // label side: put labels above horizontal branches, left of vertical ones
      const side = (py < 0 || (Math.abs(py) < 1e-6 && px < 0)) ? 1 : -1;
      const off = Math.abs(px) > 0.7 ? 30 : 18;   // vertical branches: keep labels clear of the arrow
      const lx = mx + px * off * side, ly = my + py * off * side;
      const label = (txt, italic = true, dx = 0, dy = 0) => {
        const t = el("text", { x: lx + dx, y: ly + 5 + dy, class: "lbl" + (italic ? " it" : ""), "text-anchor": "middle" }, L);
        t.textContent = txt; return t;
      };
      if (!block) {
        el("line", { x1: sx, y1: sy, x2: ex, y2: ey, class: "edge" }, gE);
        this.arrow(gE, s.x, s.y, d.x, d.y);
        if (b.delay) label(b.delay === 1 ? "z⁻¹" : `z⁻${b.delay}`, true);
        else if (b.group === "taps") label(`h(${b.k})`, true);
      } else if (b.delay) {
        // z^-1 register box in the middle of the branch
        el("line", { x1: sx, y1: sy, x2: mx - ux * 22, y2: my - uy * 22, class: "edge" }, gE);
        el("line", { x1: mx + ux * 22, y1: my + uy * 22, x2: ex, y2: ey, class: "edge" }, gE);
        this.arrow(gE, mx + ux * 22, my + uy * 22, ex, ey, 0.92);
        const bx = el("g", { transform: `translate(${mx},${my})` }, gE);
        el("rect", { x: -22, y: -15, width: 44, height: 30, class: "box" }, bx);
        const t = el("text", { x: 0, y: 6, class: "lbl", "text-anchor": "middle" }, bx); t.textContent = "D";
      } else if (b.group === "taps") {
        // multiplier: triangle pointing along the branch
        el("line", { x1: sx, y1: sy, x2: mx - ux * 14, y2: my - uy * 14, class: "edge" }, gE);
        el("line", { x1: mx + ux * 14, y1: my + uy * 14, x2: ex, y2: ey, class: "edge" }, gE);
        this.arrow(gE, mx + ux * 14, my + uy * 14, ex, ey, 0.85);
        el("path", { d: "M -14 -13 L 14 0 L -14 13 Z", class: "box", transform: `translate(${mx},${my}) rotate(${ang})` }, gE);
        label(`h(${b.k})`, true, px * 14 * side, py * 14 * side);
      } else {
        el("line", { x1: sx, y1: sy, x2: ex, y2: ey, class: "edge" }, gE);
        this.arrow(gE, sx, sy, ex, ey, block ? 0.85 : 0.5);
      }
      if (this.showValues && b.delay) {
        // register content: the source signal one sample ago
        const held = this.t >= b.delay ? nodeSignal(this.g, this.x, this.g.numNodes, b.src, this.t - b.delay) : 0;
        const r = this.mode === "block" ? 30 : 18;
        const t = el("text", { x: mx - px * r * side, y: my - py * r * side + 4, class: "val", "text-anchor": "middle" }, L);
        t.textContent = `[${fmt(held)}]`;
      }
    }

    drawNode(Nd, L, n, val) {
      const selected = this.sel && this.sel.kind === "node" && this.sel.id === n.id;
      const gN = el("g", { class: "n" + (selected ? " sel" : ""), "data-id": n.id, transform: `translate(${n.x},${n.y})` }, Nd);
      el("circle", { r: 14, fill: "transparent" }, gN);           // grab area
      if (n.kind === "io") {
        // source / sink node (Parhi draws them as open circles)
        el("circle", { r: 7, class: "ring" }, gN);
        const isIn = n.id === this.g.input;
        const t = el("text", { x: n.x, y: n.y - 16, class: "lbl it", "text-anchor": "middle" }, L);
        t.textContent = isIn ? "x(n)" : "y(n)";
        const r = el("text", { x: n.x, y: n.y + 26, class: "lbl small", "text-anchor": "middle" }, L);
        r.textContent = isIn ? "source" : "sink";
        if (this.showValues) {
          const v = el("text", { x: n.x, y: n.y + 40, class: "val", "text-anchor": "middle" }, L);
          v.textContent = "= " + fmt(val(n.id));
        }
        return;
      }
      if (this.mode === "block" && (this.indeg[n.id] || 0) >= 2) {
        el("circle", { r: 12, class: "ring" }, gN);
        el("path", { d: "M -6 0 H 6 M 0 -6 V 6", stroke: "#111", "stroke-width": 1.4 }, gN);
      } else {
        el("circle", { r: 4, class: "dot" }, gN);
      }
      const below = n.kind === "sum";
      const t = el("text", { x: n.x + 10, y: n.y + (below ? 30 : -12), class: "lbl small it" }, L);
      t.textContent = n.name;
      if (this.showValues) {
        const v = el("text", { x: n.x + 10, y: n.y + (below ? 44 : -26), class: "val" }, L);
        v.textContent = fmt(val(n.id));
      }
    }

    /** Signature of the graph structure and gains: the status bar recomputes only when it changes. */
    sig() { return JSON.stringify([this.g.input, this.g.output, this.g.branches.map((b) => [b.src, b.dst, b.gain, b.delay])]); }

    renderInspector(yN, spec) {
      const I = this.host.querySelector(".sfg-inspect");
      const ok = yN === spec;
      const head = `<div><b>n = ${this.t}</b>: SFG output y(n) = <b>${fmt(yN)}</b>, difference equation Σ h(k)x(n−k) = <b>${fmt(spec)}</b>
        <span class="${ok ? "ok" : "bad"}">${ok ? "✓ equal" : "✗ differ"}</span></div>`;
      const s = this.sel ? this.leanInfo(this.sel) : null;
      I.innerHTML = head + (s ? `<div style="margin-top:6px"><b>${escH(s.title)}</b><pre>${escH(s.lean)}</pre></div>`
        : `<div class="muted" style="margin-top:6px">Click a node or a branch to see its Lean term. Drag nodes (they snap to the grid),
          drag the background to pan, scroll to zoom. Moving nodes never changes the graph, so the output stays equal to the specification.</div>`);
    }

    renderPlot() {
      const P = this.host.querySelector(".sfg-plot");
      const len = 16, x = this.x;
      const xs = Array.from({ length: len }, (_, n) => x(n));
      const ys = Array.from({ length: len }, (_, n) => response(this.g, x, n));
      const all = [...xs, ...ys, 1, -1];
      const mx = Math.max(...all.map(Math.abs));
      const W = 420, H = 150, y0 = H / 2 + 4, sc = (H / 2 - 18) / mx, dx = (W - 40) / len;
      let s = `<svg viewBox="0 0 ${W} ${H}"><line x1="28" y1="${y0}" x2="${W - 4}" y2="${y0}" stroke="#999"/>`;
      for (let n = 0; n < len; n++) {
        const X = 34 + n * dx;
        if (n === this.t % 24) s += `<rect x="${X - dx / 2}" y="6" width="${dx}" height="${H - 18}" fill="#2b5fd9" opacity=".08"/>`;
        s += `<line x1="${X - 3}" y1="${y0}" x2="${X - 3}" y2="${y0 - xs[n] * sc}" stroke="#999"/><circle cx="${X - 3}" cy="${y0 - xs[n] * sc}" r="2.5" fill="#fff" stroke="#999"/>`;
        s += `<line x1="${X + 3}" y1="${y0}" x2="${X + 3}" y2="${y0 - ys[n] * sc}" stroke="#2b5fd9" stroke-width="1.5"/><circle cx="${X + 3}" cy="${y0 - ys[n] * sc}" r="3" fill="#2b5fd9"/>`;
        if (n % 4 === 0) s += `<text x="${X}" y="${H - 2}" font-size="10" text-anchor="middle" fill="#888">${n}</text>`;
      }
      s += `<text x="30" y="14" font-size="11" fill="#888" font-family="serif" font-style="italic">x(n) ○   </text><text x="80" y="14" font-size="11" fill="#2b5fd9" font-family="serif" font-style="italic">y(n) ●</text></svg>`;
      P.innerHTML = s;
    }
  }
  const fmt = (v) => (Number.isInteger(v) ? String(v) : v.toFixed(3));
  const escH = (s) => String(s).replace(/[&<>]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;" }[c]));

  window.SFGEditor = SFGEditor;
  window.DSPModel = { firDirectSFG, transpose, nodeSignal, response, firSpec };
})();
