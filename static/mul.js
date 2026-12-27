"use strict";
/* The Explorer's panes for the problem "Binary multiplier". Two levels of the same design: whole rows (app/mulword.py, a signal-flow graph that
   every general tool works on) and full adders (app/multiplier.py, a data-flow graph drawn by cells.js, its dots by dots.js). Here: design, Reduce
   (with the step-by-step conversion), Rewire, Recode, Full adders, the dots, simulation and weighted totals. lean.js calls window.MulPane;
   c = {post, graph: current design, esc, fmt, cta, render, popup, clear: drop the last check, draw: draw a graph on the canvas}. */
(function () {
  const TREES = { array: "Carry-save array", wallace: "Wallace tree", dadda: "Dadda tree" }, ROWS = { and: "AND rows", booth: "Booth rows" };
  const ADDERS = { fast: "fast (carry look-ahead tree)", ripple: "ripple-carry" }, K = () => window.DotKit;
  const FORMS = { chain: "Row after row", horner: "Horner's rule", tree: "Tree of row adders" };
  const isBit = (g) => K().is(g);
  const start = () => ({ N: 4, signed: false, a: 11, b: 13, tree: "wallace", form: "tree", xtree: null, adder: "fast", rows: "booth", act: "swap", sel: new Set(), info: {}, conv: null });
  const range = (m) => (m.signed ? [-(2 ** (m.N - 1)), 2 ** (m.N - 1) - 1] : [0, 2 ** m.N - 1]);
  const clamp = (m) => { const [lo, hi] = range(m); for (const k of ["a", "b"]) { if (!(m[k] >= lo && m[k] <= hi)) m[k] = K().word(Math.trunc(+m[k]) || 0, m.N, m.signed); } };
  const metaOf = (g) => (g && g.mult) || {};
  /** The bits of b and its Booth digits: the coefficients of the signal-flow graph of rows (gains b3·2³ or d1·2²). */
  const coef = (m) => ({ a: [], b: Array.from({ length: m.N }, (_, i) => Math.floor(K().word(m.b, m.N, false) / 2 ** i) % 2), d: K().digits(m.b, m.N, m.signed).map((x) => x.digit) });
  /** The input a(n) of the simulation: your a first, then fixed pseudo-random numbers. */
  const ain = (m) => { const [lo, hi] = range(m), P = K().pairs(m.N, 0, 0, 512).a; return (n) => (n < 0 || n >= 480 ? 0 : n === 0 ? m.a : lo + ((P[n + 26] * 73 + n * 31) % (hi - lo + 1))); };
  /** Costs of all six forms for one wordlength and sign (POST /api/multiplier), cached. */
  async function info(st, c, meta) {
    meta = { ...meta, adder: meta.adder || "fast" }; const k = [meta.N, !!meta.signed, meta.adder].join();
    const W = (st.mul.wait = st.mul.wait || {});   // one request per table, however fast someone clicks
    if (!st.mul.info[k]) { W[k] = W[k] || c.post("/api/multiplier", { N: meta.N, signed: !!meta.signed, adder: meta.adder }); const r = await W[k]; delete W[k]; if (r.error) return r; st.mul.info[k] = r; }
    return st.mul.info[k];
  }
  const known = (st, meta) => st.mul.info[[meta.N, !!meta.signed, meta.adder || "fast"].join()];
  const head = '<th></th><th>form</th><th title="full adders">FA</th><th title="half adders">HA</th><th title="reduction stages">stages</th><th title="width of the final carry-propagate adder">final adder</th><th title="longest path in XOR gate delays">CP</th>';
  const cells = (d, f) => `<td>${d.full_adders}</td><td>${d.half_adders}</td><td>${d.stages}</td><td>${d.final_adder_bits} bits</td><td>${f(d.critical_path)}</td>`;
  const ab = (m, cls = "") => { const [lo, hi] = range(m); return `a <input class="xl-mab${cls}" data-k="a" type="number" min="${lo}" max="${hi}" value="${m.a}" style="width:5.5em"> b <input class="xl-mab${cls}" data-k="b" type="number" min="${lo}" max="${hi}" value="${m.b}" style="width:5.5em">`; };

  // the forms at the level of rows (view().forms)
  const rhead = '<th></th><th>form</th><th title="partial-product rows">rows</th><th title="adders of a whole row">row adders</th><th title="longest path, counted in row additions">CP</th>';
  const rcells = (d) => `<td>${d.row_count}</td><td>${d.adders}</td><td>${d.critical_path}</td>`;

  function design(st, c) {
    const m = st.mul, I = known(st, m) || {}, first = (d) => d.form === "chain" && d.rows === "and";
    return `<div class="xl-why"><b>Good for</b> Seeing what is inside a multiplier, and trading its speed against its size. p = Σ a·bᵢ·2ⁱ is a filter-like sum: every bit of b makes one row, and the rows are added.</div>
      <div class="row">bits N <select id="xl-mN">${[4, 6, 8, 12, 16].map((v) => `<option${v === m.N ? " selected" : ""}>${v}</option>`).join("")}</select>
        <button data-msign="0" class="${m.signed ? "" : "on"}">Unsigned</button><button data-msign="1" class="${m.signed ? "on" : ""}" title="Two's complement: the top bit of b counts −2ᴺ⁻¹ (§13.2.2)">Signed</button></div>
      <div class="row">try ${ab(m)} <span class="muted small">a·b = ${m.a * m.b}</span></div>
      <p class="small" style="margin:6px 0 2px"><b>1. Whole rows (start).</b> A signal-flow graph like an FIR filter: a branch bᵢ·2ⁱ is one row of AND gates and a shift, a node adds two rows. ⇄ Transpose, ✂ Pipeline, ⟳ Retime, ⧉ Unfold and ⤓ Fold all work on it; ⟱ Reduce changes the order of the additions, ± Recode the rows.</p>
      ${I.forms ? `<table class="mtab small"><tr>${rhead}</tr>${I.forms.map((d) => `<tr${first(d) ? ' style="background:#eef5ff"' : ""}><td></td><td>${FORMS[d.form]}, ${ROWS[d.rows]}${first(d) ? " (start)" : ""}</td>${rcells(d)}</tr>`).join("")}</table>` : ""}
      <p class="small" style="margin:8px 0 2px"><b>2. Full adders.</b> ⊞ Full adders draws the same design bit by bit, as a data-flow graph. There ⟱ Reduce gives the Wallace and Dadda trees, and ⇅ Rewire exchanges single wires. A full adder is not linear, so this level has a DFG and a block diagram but no SFG.</p>
      ${I.designs ? `<table class="mtab small"><tr>${head}</tr>${I.designs.map((d) => `<tr><td></td><td>${TREES[d.tree].replace("Carry-save array", "Array").replace(" tree", "")}, ${ROWS[d.rows]}</td>${cells(d, c.fmt)}</tr>`).join("")}</table>` : ""}
      <p class="muted small">CP in the first table counts row additions (AND gates take no time, p. 494), in the second XOR gate delays (AND ½, half adder 1, full adder 2 or 1 from its fast input; a common gate model, not from the book). Pages: <a href="#lean/multiplier">Binary multiplier</a>, <a href="#lean/mul-rules">Conversion rules</a>.</p>`;
  }

  /** Reduce for a design drawn in rows: the order of the additions. */
  function order(st, c) {
    const m = st.mul, now = metaOf(c.graph), I = known(st, now) || {}, list = (I.forms || []).filter((d) => d.rows === now.rows);
    return `<table class="mtab small"><tr>${rhead}</tr>${list.map((d) => `<tr${d.form === m.form ? ' style="background:#eef5ff"' : ""}><td><input type="radio" name="xl-mf" value="${d.form}"${d.form === m.form ? " checked" : ""}></td><td>${FORMS[d.form]}${d.form === now.form ? ' <span class="muted">(now)</span>' : ""}</td>${rcells(d)}</tr>`).join("")}</table>
      ${c.cta(m.form !== now.form, "Check")}
      <p class="muted small">Row after row: aᵢ = aᵢ₋₁ + bᵢ·2ⁱ·a. Horner (13.5): s = 2·s + bᵢ·a, most significant bit first; the ×2 is only a shift, and folded onto one adder it is the shift-and-add multiplier. Tree: neighbouring rows are added in pairs.</p>
      <p class="small">Wallace and Dadda trees are trees of single full adders: ${toBits} first, then come back here.</p>`;
  }
  const toBits = '<button data-mexpand="1">⊞ Draw it in full adders</button>';

  /** From rows to full adders. */
  function expand(st, c) {
    const m = st.mul, now = metaOf(c.graph), I = known(st, now) || {}, t = m.xtree || (now.form === "tree" ? "wallace" : "array"), list = (I.designs || []).filter((d) => d.rows === now.rows);
    return `<table class="mtab small"><tr>${head}</tr>${list.map((d) => `<tr${d.tree === t ? ' style="background:#eef5ff"' : ""}><td><input type="radio" name="xl-mx" value="${d.tree}"${d.tree === t ? " checked" : ""}></td><td>${TREES[d.tree]}</td>${cells(d, c.fmt)}</tr>`).join("")}</table>
      <div class="row">final adder <select id="xl-madd">${Object.entries(ADDERS).map(([k, l]) => `<option value="${k}"${k === m.adder ? " selected" : ""}>${l}</option>`).join("")}</select></div>
      ${c.cta(true, "Check")}
      <p class="muted small">The rows stay; only the adders between them are opened. In an array each row adder passes its carries on to the next row instead of waiting for them (carry-save, Fig. 13.6). After this step the main view shows the data-flow graph or the block diagram of the full adders.</p>`;
  }

  function reduce(st, c) {
    if (!isBit(c.graph)) return order(st, c);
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
    return `<ol class="small" style="padding-left:18px"><li>Click ${m.act === "idle" ? "one dot" : m.act === "remove" ? "nothing: every idle adder is taken out" : "two dots of the same column"} in the dots of the <b>Dependence graph</b> pane.</li><li>Press <b>Check</b>.</li><li>Apply.</li></ol>
      <div class="row"><select id="xl-mact"><option value="swap"${m.act === "swap" ? " selected" : ""}>Rule W: exchange two wires</option><option value="idle"${m.act === "idle" ? " selected" : ""}>Rule Z: put in an idle adder</option><option value="remove"${m.act === "remove" ? " selected" : ""}>Rule Z: take out idle adders (${idle.length})</option></select></div>
      ${m.act === "remove" ? "" : `<div class="row chips">${s.length ? s.map(chip).join(" ⇄ ") : '<span class="muted" style="background:none;border:0">no dots selected</span>'} ${s.length ? '<button id="xl-mclr">clear</button>' : ""}</div>`}
      ${c.cta(ready, "Check")}
      <p class="muted small">Two dots of one column are worth the same, so it does not matter which one an adder takes: the product stays, only the delay changes. The option below wires the same adders for the shortest delay.</p>`;
  }

  function recode(st, c) {
    const m = st.mul, now = metaOf(c.graph), word = !isBit(c.graph), D = K().digits(m.b, now.N || m.N, now.signed), I = known(st, now), list = I && I.designs ? (word ? I.forms.filter((d) => d.form === now.form) : I.designs.filter((d) => d.tree === (TREES[now.tree] ? now.tree : "dadda"))) : [];
    const sg = (v) => (v < 0 ? "−" + -v : String(v));
    return `<table class="mtab small"><tr>${word ? rhead : head}</tr>${list.map((d) => `<tr${d.rows === m.rows ? ' style="background:#eef5ff"' : ""}><td><input type="radio" name="xl-mr" value="${d.rows}"${d.rows === m.rows ? " checked" : ""}></td><td>${ROWS[d.rows]}${d.rows === now.rows ? ' <span class="muted">(now)</span>' : ""}</td>${word ? rcells(d) : cells(d, c.fmt)}</tr>`).join("")}</table>
      ${c.cta(m.rows !== now.rows, "Check")}
      <div class="mu-conv"><b>Booth digits of b</b> <span class="small">${ab(m)}</span>
        <p class="small" style="margin:4px 0">Read b in overlapping groups of three bits. Each group gives one digit −2, −1, 0, 1 or 2, so ${now.N || m.N} rows become ${D.length}: digit·a needs only a shift and perhaps an inversion.</p>
        <table class="mtab small"><tr><th>i</th><th>bits</th><th>digit</th><th>row = digit·a·4ⁱ</th></tr>${D.map((d) => `<tr><td>${d.i}</td><td><code>${d.bits}</code></td><td><b>${sg(d.digit)}</b></td><td style="text-align:right">${sg(d.digit * m.a * 4 ** d.i)}</td></tr>`).join("")}
          <tr><td colspan="2">sum</td><td>b = ${sg(D.reduce((t, d) => t + d.digit * 4 ** d.i, 0))}</td><td style="text-align:right"><b>${sg(D.reduce((t, d) => t + d.digit * m.a * 4 ** d.i, 0))}</b></td></tr></table>
        <p class="muted small">Why: a run of ones is a difference, 0111₂·2ᵏ = 1000₂·2ᵏ − 1·2ᵏ (rule S), and a negative row is the inverted row plus 1 (rule N). These rules change the rows, so another order of the additions or exchanged wires never lead to Booth rows.</p></div>`;
  }

  /** The Dependence graph pane of a multiplier: its dots. D = {graph, rows: drawn from a design in whole rows, before: steps left out}. */
  const dots = (st, D, c) => `<p class="small" style="margin:0 0 4px"><b>One dot is one bit</b>; the dots of a column have the same weight 2ᶜ. An oval is one adder: three dots become a sum in the same column and a carry one column to the left. ${D.rows ? `Here: the rows of this design, bit by bit${D.before ? ` (before the last ${D.before === 1 ? "step" : `${D.before} steps`}, which do not change the dots)` : ""}.` : ""}</p><div id="xl-dots"></div>`;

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

  const params = (st) => { const m = st.mul, g = st.cur; return { reduce: g && !isBit(g) ? { form: m.form } : { tree: m.tree, adder: m.adder }, recode: { rows: m.rows },
    expand: { tree: m.xtree || (metaOf(g).form === "tree" ? "wallace" : "array"), adder: m.adder },
    rewire: m.act === "swap" ? { swaps: [[...m.sel]] } : m.act === "idle" ? { idle: [...m.sel] } : { remove: "all" } }; };
  const label = (s) => { const p = s.params;
    if (s.op === "reduce" && p.form) return FORMS[p.form];
    if (s.op === "expand") return `full adders: ${TREES[p.tree] || "same order"}`;
    if (s.op === "reduce") return [TREES[p.tree], p.adder ? `${p.adder === "fast" ? "fast" : "ripple-carry"} final adder` : ""].filter(Boolean).join(", ");
    if (s.op === "recode") return p.rows === "booth" ? "Booth rows (radix 4)" : "AND rows";
    return p.goal ? "wired for the shortest delay" : p.swaps ? `exchange ${p.swaps.map((x) => x.join(" ⇄ ")).join(", ")}` : p.idle ? `idle adder on ${p.idle.join(", ")}` : "idle adders taken out"; };
  const WHY = {
    row_level: "This tool works on a multiplier drawn in whole rows.", no_registers: "Do this before adding registers: go ↶ Up in the recipe.", one_copy: "Do this before unfolding: go ↶ Up in the recipe.",
    is_product: "This graph no longer computes a·b.", same_weight: "The new graph would not compute the same product.",
    bit_level: "This tool works on a binary multiplier drawn in full and half adders. Use ⊞ Full adders first.",
    valid_tree: "The tree cannot be changed in this design.", equal_weight: "These wires cannot change places.", rows: "These rows are not available.", tree: "This tree is not available.",
    bit_cells: "Folding shares whole multipliers and adders between operations. It does not share single full adders yet." };
  // tools that do not fit a multiplier, and what to use instead: BOTH levels, only in full adders (BITS), only in whole rows (ROWLEVEL)
  const BOTH = { lookahead: "Look-ahead is for feedback loops; a multiplier has none.", parallel: "Block FIR structures need an FIR filter. Use ⧉ Unfold for several products per clock.", fastfir: "Fast FIR needs an FIR filter. Use ⧉ Unfold for several products per clock.",
    fastconv: "Fast convolution needs an FIR filter.", systolic: "This tool maps FIR filters onto arrays.", archmap: "This tool replaces blocks of linear circuits. For a multiplier use ⟱ Reduce, ± Recode and ⊞ Full adders." };
  const BITS = { transpose: "Transposition reverses a linear signal-flow graph. A full adder is not linear, so the reversed circuit would not multiply. Transpose the graph of whole rows instead: ↶ Up to the design before ⊞ Full adders.", finegrain: "Fine-grain splits a multiplier that is drawn as one operation. Here its inside is visible already: use ✂ Pipeline cut to put registers between the stages.",
    fold: "Folding does not share single full adders yet. Fold the graph of whole rows instead (↶ Up to the design before ⊞ Full adders): with N rows on one adder it is the shift-and-add multiplier.", expand: "This design is drawn in full adders already." };
  const ROWLEVEL = { finegrain: "There is nothing to split: a row is only AND gates, without delay in this model. To put registers inside the row adders, draw them in full adders and use ✂ Pipeline cut there.", rewire: "This tool exchanges single wires, and this design is drawn in whole rows." };
  /** Why a tool does not fit this multiplier ("" = it does). */
  const not = (g, tool) => (!g || !g.mult ? "" : BOTH[tool] || (isBit(g) ? BITS : ROWLEVEL)[tool] || "");
  const hint = (st, c) => `<p class="xl-hint">${c.esc(not(st.cur, st.tool))}${!isBit(st.cur) && ROWLEVEL[st.tool] ? `<br>${toBits}` : ""}</p>`;

  function wire(host, st, c) {
    const m = st.mul, q = (s) => host.querySelector(s), on = (s, ev, f) => { const e = q(s); if (e) e[ev] = f; }, again = (f) => (e) => { stop(st); f(e); c.clear(); c.render(); };
    on("#xl-mN", "onchange", again((e) => { m.N = +e.target.value; clamp(m); c.restart(); }));
    host.querySelectorAll("[data-msign]").forEach((b) => (b.onclick = again(() => { m.signed = b.dataset.msign === "1"; clamp(m); c.restart(); })));
    host.querySelectorAll(".xl-mab").forEach((e) => (e.onchange = () => { m[e.dataset.k] = +e.value; clamp(m); c.render(); }));
    on("#xl-mrnd", "onclick", () => { const [lo, hi] = range(m); for (const k of ["a", "b"]) m[k] = lo + Math.floor(Math.random() * (hi - lo + 1)); c.render(); });
    host.querySelectorAll('[name="xl-mt"]').forEach((e) => (e.onchange = again(() => { m.tree = e.value; m.conv = null; })));
    on("#xl-madd", "onchange", again((e) => { m.adder = e.target.value; }));
    host.querySelectorAll('[name="xl-mf"]').forEach((e) => (e.onchange = again(() => { m.form = e.value; })));
    host.querySelectorAll('[name="xl-mx"]').forEach((e) => (e.onchange = again(() => { m.xtree = e.value; })));
    host.querySelectorAll("[data-mexpand]").forEach((b) => (b.onclick = () => c.step({ op: "expand", params: params(st).expand })));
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

  window.MulPane = { start, info, metaOf, clamp, coef, ain, design, reduce, rewire, recode, expand, dots, sim, follow, totals, params, label, WHY, not, hint, wire, playing, showConv, clear, pick, stop, ab };
})();
