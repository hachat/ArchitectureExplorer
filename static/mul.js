"use strict";
/* The Explorer's panes for the problem "Binary multiplier": design, Reduce (with the step-by-step conversion), Rewire, Recode, simulation and
   weighted totals. Drawing, simulation and replay are in dots.js, the rules in app/multiplier.py. lean.js calls the functions of window.MulPane;
   c = {post, graph: current design, esc, fmt, cta, render, popup, clear: drop the last check, draw: draw a graph on the canvas}. */
(function () {
  const TREES = { array: "Carry-save array", wallace: "Wallace tree", dadda: "Dadda tree" }, ROWS = { and: "AND rows", booth: "Booth rows" };
  const ADDERS = { fast: "fast (carry look-ahead tree)", ripple: "ripple-carry" }, K = () => window.DotKit;
  const start = () => ({ N: 8, signed: false, a: 183, b: 105, tree: "wallace", adder: "fast", rows: "booth", act: "swap", sel: new Set(), info: {}, conv: null });
  const range = (m) => (m.signed ? [-(2 ** (m.N - 1)), 2 ** (m.N - 1) - 1] : [0, 2 ** m.N - 1]);
  const clamp = (m) => { const [lo, hi] = range(m); for (const k of ["a", "b"]) { if (!(m[k] >= lo && m[k] <= hi)) m[k] = K().word(Math.trunc(+m[k]) || 0, m.N, m.signed); } };
  const metaOf = (g) => (g && g.mult) || {};
  /** Costs of all six forms for one wordlength and sign (POST /api/multiplier), cached. */
  async function info(st, c, meta) {
    const k = [meta.N, !!meta.signed, meta.adder].join();
    const W = (st.mul.wait = st.mul.wait || {});   // one request per table, however fast someone clicks
    if (!st.mul.info[k]) { W[k] = W[k] || c.post("/api/multiplier", { N: meta.N, signed: !!meta.signed, adder: meta.adder || "fast" }); const r = await W[k]; delete W[k]; if (r.error) return r; st.mul.info[k] = r; }
    return st.mul.info[k];
  }
  const known = (st, meta) => st.mul.info[[meta.N, !!meta.signed, meta.adder].join()];
  const head = '<th></th><th>form</th><th title="full adders">FA</th><th title="half adders">HA</th><th title="reduction stages">stages</th><th title="width of the final carry-propagate adder">final adder</th><th title="longest path in XOR gate delays">CP</th>';
  const cells = (d, f) => `<td>${d.full_adders}</td><td>${d.half_adders}</td><td>${d.stages}</td><td>${d.final_adder_bits} bits</td><td>${f(d.critical_path)}</td>`;
  const ab = (m, cls = "") => { const [lo, hi] = range(m); return `a <input class="xl-mab${cls}" data-k="a" type="number" min="${lo}" max="${hi}" value="${m.a}" style="width:5.5em"> b <input class="xl-mab${cls}" data-k="b" type="number" min="${lo}" max="${hi}" value="${m.b}" style="width:5.5em">`; };

  function design(st, c) {
    const m = st.mul, I = known(st, { ...m, adder: "fast" }) || {};
    return `<div class="xl-why"><b>Good for</b> Seeing what is inside a multiplier and what its form costs. Every multiplier here does the same three things: make the partial-product bits (dots), add them up with full and half adders, and finish with one ordinary adder. Array, Wallace and Dadda only differ in the wiring of the middle part; Booth changes the dots.</div>
      <div class="row">bits N <select id="xl-mN">${[4, 6, 8, 12, 16].map((v) => `<option${v === m.N ? " selected" : ""}>${v}</option>`).join("")}</select>
        <button data-msign="0" class="${m.signed ? "" : "on"}">Unsigned</button><button data-msign="1" class="${m.signed ? "on" : ""}" title="Two's complement; the negative dots are inverted and corrected by constant 1s (Baugh–Wooley, §13.2.2)">Signed</button></div>
      <div class="row">try ${ab(m)} <span class="muted small">a·b = ${m.a * m.b}</span></div>
      <p class="small" style="margin:4px 0"><b>How to read the drawing.</b> A dot is one bit; all dots of a column have the same weight 2ᶜ. An oval is one adder: three dots become a sum in the same column and a carry one column to the left. Each block below shows the dots that are left after a stage. The last two rows go to the final adder.</p>
      ${I.designs ? `<table class="mtab small" style="margin:6px 0"><tr>${head}</tr>${I.designs.map((d) => `<tr${d.tree === "array" && d.rows === "and" ? ' style="background:#eef5ff"' : ""}><td></td><td>${TREES[d.tree].replace("Carry-save array", "Array").replace(" tree", "")}, ${ROWS[d.rows]}${d.tree === "array" && d.rows === "and" ? " (start)" : ""}</td>${cells(d, c.fmt)}</tr>`).join("")}</table>` : ""}
      <p class="muted small">Start from the carry-save array and use ⟱ Reduce to turn it into a Wallace or Dadda tree, ⇅ Rewire to exchange wires yourself, and ± Recode for Booth rows. CP is in XOR gate delays (AND ½, half adder 1, full adder 2 or 1 from its fast input): a common gate model, not from the book. Pages: <a href="#lean/multiplier">Binary multiplier</a>, <a href="#lean/mul-rules">Conversion rules</a>.</p>`;
  }

  function reduce(st, c) {
    const m = st.mul, now = metaOf(c.graph), I = known(st, now), V = m.conv && m.conv.of === c.graph ? m.conv : null;
    const list = I && I.designs ? I.designs.filter((d) => d.rows === now.rows) : [];
    return `<table class="mtab small"><tr>${head}</tr>${list.map((d) => `<tr${d.tree === m.tree ? ' style="background:#eef5ff"' : ""}><td><input type="radio" name="xl-mt" value="${d.tree}"${d.tree === m.tree ? " checked" : ""}></td><td>${TREES[d.tree]}${d.tree === now.tree ? ' <span class="muted">(now)</span>' : ""}</td>${cells(d, c.fmt)}</tr>`).join("")}</table>
      <div class="row">final adder <select id="xl-madd">${Object.entries(ADDERS).map(([k, l]) => `<option value="${k}"${k === m.adder ? " selected" : ""}>${l}</option>`).join("")}</select></div>
      ${c.cta(true, "Check")}
      <div class="mu-conv"><b>See how it is done</b> <span class="muted small">Two rules turn any tree into any other: exchange two wires of the same column (W), put in or take out an idle adder (Z).</span>
        ${V ? `<div class="row"><button id="xl-mc0" title="Back to the design before">⏮</button><button id="xl-mcb" title="One step back">◂</button><button id="xl-mcp" class="${V.timer ? "on" : ""}">${V.timer ? "Pause" : "Play"}</button><button id="xl-mcf" title="One step">▸</button><button id="xl-mc1" title="The finished tree">⏭</button>
            <input id="xl-mcs" type="range" min="0" max="${V.moves.length}" value="${V.i}" style="flex:1"><button id="xl-mcx" title="Close the replay">✕</button></div><div id="xl-mct" class="small">${said(st, V)}</div>`
          : `<div class="row"><button id="xl-mconv"${m.tree === now.tree || !now.N ? " disabled" : ""}>Convert to ${TREES[m.tree]}, step by step</button></div>`}</div>`;
  }
  const said = (st, V) => { const m = st.mul, g = V.states[V.i], r = K().check(g, m.a, m.b), p = r.y[0], n = metaOf(g), sg = K().word(p, 2 * n.N, n.signed);
    return `<div>Step ${V.i} of ${V.moves.length}: ${V.i ? K().describe(V.states[V.i - 1], V.moves[V.i - 1]) : `the design as it is. ${V.swaps} exchange${V.swaps === 1 ? "" : "s"} and ${V.idle} idle adder${V.idle === 1 ? "" : "s"} are needed.`}</div>
      <div class="${r.ok ? "ok" : "bad"}"><b>${r.ok ? "✓" : "✗"} ${m.a} · ${m.b} = ${sg}</b>${r.ok ? `, and right for ${r.pairs - 1} more pairs` : ""}</div>`; };
  const showConv = (st, c, V) => c.draw(V.states[V.i], { moved: new Set(V.i && V.moves[V.i - 1].wires ? V.moves[V.i - 1].wires.map((w) => w.wire.filter(Boolean).join(".")) : []), view: V.view, cp: false, prev: null,
    note: V.i === V.moves.length ? `${TREES[V.tree]}: reached. Check and Apply add it to the recipe.` : "Replay (not applied)" });

  function rewire(st, c) {
    const m = st.mul, s = [...m.sel], g = c.graph, idle = g.nodes.filter((n) => n.op === "wire").map((n) => n.id);
    const chip = (k) => `<span>${c.esc(K().said(g, k))}</span>`, ready = m.act === "swap" ? s.length === 2 : m.act === "idle" ? s.length === 1 : idle.length > 0;
    return `<ol class="small" style="padding-left:18px"><li>Click ${m.act === "idle" ? "one dot" : m.act === "remove" ? "nothing: every idle adder is taken out" : "two dots of the same column"} on the drawing.</li><li>Press <b>Check</b>.</li><li>Apply.</li></ol>
      <div class="row"><select id="xl-mact"><option value="swap"${m.act === "swap" ? " selected" : ""}>Rule W: exchange two wires</option><option value="idle"${m.act === "idle" ? " selected" : ""}>Rule Z: put in an idle adder</option><option value="remove"${m.act === "remove" ? " selected" : ""}>Rule Z: take out idle adders (${idle.length})</option></select></div>
      ${m.act === "remove" ? "" : `<div class="row chips">${s.length ? s.map(chip).join(" ⇄ ") : '<span class="muted" style="background:none;border:0">no dots selected</span>'} ${s.length ? '<button id="xl-mclr">clear</button>' : ""}</div>`}
      ${c.cta(ready, "Check")}
      <p class="muted small">Two dots of one column are worth the same, so it does not matter which one an adder takes: the product stays, only the delay changes. The option below wires the same adders for the shortest delay.</p>`;
  }

  function recode(st, c) {
    const m = st.mul, now = metaOf(c.graph), D = K().digits(m.b, now.N || m.N, now.signed), I = known(st, now), list = I && I.designs ? I.designs.filter((d) => d.tree === (TREES[now.tree] ? now.tree : "dadda")) : [];
    const sg = (v) => (v < 0 ? "−" + -v : String(v));
    return `<table class="mtab small"><tr>${head}</tr>${list.map((d) => `<tr${d.rows === m.rows ? ' style="background:#eef5ff"' : ""}><td><input type="radio" name="xl-mr" value="${d.rows}"${d.rows === m.rows ? " checked" : ""}></td><td>${ROWS[d.rows]}${d.rows === now.rows ? ' <span class="muted">(now)</span>' : ""}</td>${cells(d, c.fmt)}</tr>`).join("")}</table>
      ${c.cta(m.rows !== now.rows, "Check")}
      <div class="mu-conv"><b>Booth digits of b</b> <span class="small">${ab(m)}</span>
        <p class="small" style="margin:4px 0">Read b in overlapping groups of three bits. Each group gives one digit −2, −1, 0, 1 or 2, so ${now.N || m.N} rows become ${D.length}: digit·a needs only a shift and perhaps an inversion.</p>
        <table class="mtab small"><tr><th>i</th><th>bits</th><th>digit</th><th>row = digit·a·4ⁱ</th></tr>${D.map((d) => `<tr><td>${d.i}</td><td><code>${d.bits}</code></td><td><b>${sg(d.digit)}</b></td><td style="text-align:right">${sg(d.digit * m.a * 4 ** d.i)}</td></tr>`).join("")}
          <tr><td colspan="2">sum</td><td>b = ${sg(D.reduce((t, d) => t + d.digit * 4 ** d.i, 0))}</td><td style="text-align:right"><b>${sg(D.reduce((t, d) => t + d.digit * m.a * 4 ** d.i, 0))}</b></td></tr></table>
        <p class="muted small">Why: a run of ones is a difference, 0111₂·2ᵏ = 1000₂·2ᵏ − 1·2ᵏ (rule S), and a negative row is the inverted row plus 1 (rule N). These rules change the dots, so exchanging wires alone never leads to Booth rows.</p></div>`;
  }

  /** The simulation pane: {html, R} with R = the run whose values are shown on the drawing. */
  function sim(st, g) {
    const m = st.mul, R = K().check(g, m.a, m.b), n = metaOf(g), L = R.copies, w = (v) => K().word(v, 2 * n.N, n.signed), k = Math.min(st.clk, R.T - 1);
    const rows = []; for (let t = Math.max(0, k - 3); t < Math.max(0, k - 3) + 7; t++) for (let q = 0; q < L; q++) { const i = t * L + q, j = i - (R.latency || 0);
      rows.push(`<tr${t === k ? ' style="background:#eef5ff"' : ""}><td>${t}</td><td>${K().word(R.a[i], n.N, n.signed)}</td><td>${K().word(R.b[i], n.N, n.signed)}</td><td><b>${w(R.y[i])}</b></td><td class="muted">${j < 0 ? "not ready yet" : `${w(R.y[i]) === w(R.want[j]) ? "✓" : "✗"} = ${K().word(R.a[j], n.N, n.signed)} · ${K().word(R.b[j], n.N, n.signed)}`}</td></tr>`); }
    return { R, k, html: `<p class="small">${R.ok ? "✓" : "✗"} <b>Simulated</b> gate by gate: ${R.ok ? `right product for ${R.pairs} pairs${R.latency ? `, ${R.latency} sample${R.latency > 1 ? "s" : ""} later (latency)` : ""}` : "wrong products"}.${L > 1 ? ` One clock handles ${L} pairs.` : ""}</p>
      <table class="mtab small"><tr><th>clock</th><th>a</th><th>b</th><th>output</th><th></th></tr>${rows.join("")}</table>` };
  }

  /** A registered design before the clock is stepped: the values of the one pair a, b as it passes the stages (at clock 0 the registers still hold 0). */
  function follow(st, g) {
    const m = st.mul, n = 1 + Math.max(0, ...g.nodes.map((x) => +x.copy || 0));
    return { k: 0, R: K().simulate(g, Array(n).fill(m.a), Array(n).fill(m.b), true), note: "The bits are those of the pair a, b on its way through the stages. Step the clock in Simulation to see what the registers hold at each clock." };
  }

  /** Why every form gives the same product: the dots of each block, weighted, add up to the same number. */
  function totals(st, g, g0, fmt) {
    const m = st.mul, n = metaOf(g), top = 2 * n.N, T = K().totals(g, m.a, m.b), T0 = g0 && g0 !== g && K().is(g0) && metaOf(g0).N === n.N ? K().totals(g0, m.a, m.b) : null, w = (v) => K().word(v, top, n.signed), want = w(K().product(m.a, m.b, n.N, n.signed));
    const cs = Array.from({ length: top }, (_, i) => top - 1 - i), all = [...T, ...(T0 || [])].every((t) => w(t.total) === want);
    const tab = (rows) => `<div style="overflow-x:auto"><table class="mtab small mu-tot"><tr><th></th><th>total</th>${cs.map((i) => `<th>2${K().sup(i)}</th>`).join("")}</tr>
      ${rows.map((t) => `<tr><th>${t.s ? `after stage ${t.s}` : "partial products"}</th><td><b>${w(t.total)}</b></td>${cs.map((i) => `<td title="${t.ones[i]} of ${t.n[i]} dots are 1: ${t.ones[i]} × 2^${i}">${t.n[i] ? t.ones[i] : ""}</td>`).join("")}</tr>`).join("")}</table></div>`;
    return `<p class="small" style="margin-top:0"><b>Every line adds up to the same number.</b> The table counts the dots that are 1 in each column. Multiply each count by the weight of its column, add up, and you get a·b in every stage. A full adder keeps the total: it takes away three dots of a column and gives back sum + 2 × carry.</p>
      <div class="row small">${ab(m)} <button id="xl-mrnd">random pair</button></div>
      <p class="spec ${all ? "ok" : "bad"}"><b>${all ? "✓" : "✗"} ${all ? `All totals are ${m.a} · ${m.b} = ${want}` : "The totals differ"}.</b> ${all ? "So the wiring in between cannot change the product." : ""}</p>
      <h5 style="margin:6px 0 2px">This design</h5>${tab(T)}${T0 ? `<h5 style="margin:8px 0 2px">Start design</h5>${tab(T0)}` : ""}
      <p class="muted small">Totals are taken modulo 2${K().sup(top)}, the range of the product${n.signed ? "; the constant 1s and inverted dots of a signed multiplier can add a multiple of it" : ""}. Lean <code>DSP.Mul.conserve</code>: this holds for every tree, every wordlength and every pair, not only the ones tried here.</p>`;
  }

  const params = (st) => { const m = st.mul; return { reduce: { tree: m.tree, adder: m.adder }, recode: { rows: m.rows },
    rewire: m.act === "swap" ? { swaps: [[...m.sel]] } : m.act === "idle" ? { idle: [...m.sel] } : { remove: "all" } }; };
  const label = (s) => { const p = s.params;
    if (s.op === "reduce") return [TREES[p.tree], p.adder ? `${p.adder === "fast" ? "fast" : "ripple-carry"} final adder` : ""].filter(Boolean).join(", ");
    if (s.op === "recode") return p.rows === "booth" ? "Booth rows (radix 4)" : "AND rows";
    return p.goal ? "wired for the shortest delay" : p.swaps ? `exchange ${p.swaps.map((x) => x.join(" ⇄ ")).join(", ")}` : p.idle ? `idle adder on ${p.idle.join(", ")}` : "idle adders taken out"; };
  const WHY = {
    bit_level: "This tool works on a binary multiplier drawn in full and half adders. Choose the problem Binary multiplier (▾ at Design).",
    valid_tree: "The tree cannot be changed in this design.", equal_weight: "These wires cannot change places.", rows: "These rows are not available.", tree: "This tree is not available.",
    bit_cells: "Folding shares whole multipliers and adders between operations. It does not share single full adders yet." };
  // tools that do not work on dots, and what to use instead
  const NOT = { transpose: "Transposition reverses a linear signal-flow graph. A full adder is not linear, so the reversed circuit would not multiply.", finegrain: "Fine-grain splits a multiplier that is drawn as one operation. Here its inside is visible already: use ✂ Pipeline cut to put registers between the stages.",
    lookahead: "Look-ahead is for feedback loops; a multiplier has none.", parallel: "Block FIR structures need an FIR filter. Use ⧉ Unfold for several products per clock.", fastfir: "Fast FIR needs an FIR filter. Use ⧉ Unfold for several products per clock.",
    fold: "Folding shares whole multipliers and adders. It does not share single full adders yet.", fastconv: "Fast convolution needs an FIR filter.", systolic: "This tool maps FIR filters onto arrays.", archmap: "This tool replaces blocks of linear circuits. For a multiplier use ⟱ Reduce, ⇅ Rewire and ± Recode." };

  function wire(host, st, c) {
    const m = st.mul, q = (s) => host.querySelector(s), on = (s, ev, f) => { const e = q(s); if (e) e[ev] = f; }, again = (f) => (e) => { stop(st); f(e); c.clear(); c.render(); };
    on("#xl-mN", "onchange", again((e) => { m.N = +e.target.value; clamp(m); c.restart(); }));
    host.querySelectorAll("[data-msign]").forEach((b) => (b.onclick = again(() => { m.signed = b.dataset.msign === "1"; clamp(m); c.restart(); })));
    host.querySelectorAll(".xl-mab").forEach((e) => (e.onchange = () => { m[e.dataset.k] = +e.value; clamp(m); c.render(); }));
    on("#xl-mrnd", "onclick", () => { const [lo, hi] = range(m); for (const k of ["a", "b"]) m[k] = lo + Math.floor(Math.random() * (hi - lo + 1)); c.render(); });
    host.querySelectorAll('[name="xl-mt"]').forEach((e) => (e.onchange = again(() => { m.tree = e.value; m.conv = null; })));
    on("#xl-madd", "onchange", again((e) => { m.adder = e.target.value; }));
    host.querySelectorAll('[name="xl-mr"]').forEach((e) => (e.onchange = again(() => { m.rows = e.value; })));
    on("#xl-mact", "onchange", again((e) => { m.act = e.target.value; m.sel.clear(); }));
    on("#xl-mclr", "onclick", again(() => m.sel.clear()));
    // the replay: states are computed once, then only the canvas and the caption change
    on("#xl-mconv", "onclick", async () => { const r = await c.post("/api/multiplier/convert", { graph: c.graph, tree: m.tree });
      if (r.error) return c.popup({ valid: false, checks: [{ id: "valid_tree", ok: false, detail: r.error }] });
      const states = [c.graph]; for (const mv of r.moves) states.push(K().step(states[states.length - 1], mv));
      if (r.moves.length) states[states.length - 1] = r.graph;   // the same circuit, drawn in the stages of the target tree
      m.conv = { of: c.graph, tree: m.tree, moves: r.moves, swaps: r.swaps, idle: r.idle, states, i: 0, view: {}, timer: null }; c.render(); });
    const V = m.conv; if (!V || V.of !== c.graph || !q("#xl-mcs")) return;
    const go = (i) => { V.i = Math.max(0, Math.min(V.moves.length, i)); q("#xl-mcs").value = V.i; q("#xl-mct").innerHTML = said(st, V); showConv(st, c, V); };
    const hold = () => { stop(st); q("#xl-mcp").textContent = "Play"; q("#xl-mcp").classList.remove("on"); };
    on("#xl-mc0", "onclick", () => { hold(); go(0); }); on("#xl-mcb", "onclick", () => { hold(); go(V.i - 1); }); on("#xl-mcf", "onclick", () => { hold(); go(V.i + 1); }); on("#xl-mc1", "onclick", () => { hold(); go(V.moves.length); });
    on("#xl-mcs", "oninput", (e) => { hold(); go(+e.target.value); });
    on("#xl-mcx", "onclick", () => { stop(st); m.conv = null; c.render(); });
    on("#xl-mcp", "onclick", () => { if (V.timer) return hold(); if (V.i === V.moves.length) go(0); q("#xl-mcp").textContent = "Pause"; q("#xl-mcp").classList.add("on");
      V.timer = setInterval(() => { if (!document.body.contains(host) || !q("#xl-mcs") || V.i >= V.moves.length) return q("#xl-mcp") ? hold() : stop(st); go(V.i + 1); }, 900); });
  }
  const stop = (st) => { const V = st.mul.conv; if (V && V.timer) { clearInterval(V.timer); V.timer = null; } };
  /** What the canvas shows instead of the current design while a conversion is replayed. */
  const playing = (st, g) => { const V = st.mul.conv; return st.tool === "reduce" && V && V.of === g ? V : null; };
  const clear = (st) => { stop(st); st.mul.sel.clear(); st.mul.conv = null; };
  const pick = (st, k) => { const m = st.mul; if (m.sel.has(k)) m.sel.delete(k); else { const max = m.act === "swap" ? 2 : 1; while (m.sel.size >= max) m.sel.delete(m.sel.values().next().value); m.sel.add(k); } };

  window.MulPane = { start, info, metaOf, clamp, design, reduce, rewire, recode, sim, follow, totals, params, label, WHY, NOT, wire, playing, showConv, clear, pick, stop, ab };
})();
