/* Transfer matrix pane of the Explorer (POST /api/transfer, app/transfer.py; Lean Arch.toMat, Arch.eval_eq, Arch.equiv_of_implements).
   Shows WHY two designs are equivalent: every output is a weighted sum of the inputs, a weight is the sum over the paths from
   that input to that output, and two designs with the same table of weights give the same outputs for every input. */
(function () {
  "use strict";
  const esc = (s) => String(s ?? "").replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  const SUB = "₀₁₂₃₄₅₆₇₈₉", sub = (n) => String(n).replace(/\d/g, (d) => SUB[+d]);
  const idx = (t) => esc(t).replace(/-/g, "−").replace(/([chab])(\d+)/g, (_, v, d) => v + sub(d));   // c3 → c₃
  const fx = (v) => (v === null || v === undefined ? "" : Math.abs(v) < 5e-13 ? "0" : v.toFixed(3).replace("-", "−"));
  const state = (st) => (st.mx = st.mx || { cell: null, path: null, mode: "whole", block: null, nums: false, keys: null, seq: 0 });

  /** Terminal names in the notation of the problem: x(n), X(k), phases as x(2k+1), like in the drawing. */
  function names(ids, side, c, other) {
    const L = ids.length;
    if (c.N) { const out = side === "out", freq = out !== c.inverse, many = L > c.N;
      return ids.map((_, i) => (freq ? "X" : "x") + `(${i % c.N})` + (many ? ` block ${Math.floor(i / c.N) + 1}` : "")); }
    const v = c.problem === "mult" ? (side === "out" ? "p" : "a") : side === "out" ? "y" : "x";
    return ids.map((_, i) => (L === 1 ? `${v}(n)` : `${v}(${L}k${i ? "+" + i : ""})`));
  }
  // same weight, same colour: shows the structure of the table (e.g. the diagonals of a parallel filter)
  const HUES = ["#dbe9f9", "#fde8cf", "#dff1dc", "#eadff5", "#fbdcdc", "#d8f0ef", "#f4ecc6", "#e6e6ea"];
  function tint(cells) {
    const seen = new Map(), abs = (t) => (t.startsWith("−") && !/ [+−] /.test(t) ? t.slice(1) : t);
    return (c) => { if (c.text === "0") return ""; if (c.value !== null && c.value !== undefined) { const a = Math.min(1, Math.abs(c.value));
        return `background:${c.value < 0 ? `rgba(224,122,31,${0.08 + 0.4 * a})` : `rgba(61,123,217,${0.08 + 0.4 * a})`}`; }
      const k = abs(c.text); if (!seen.has(k)) seen.set(k, HUES[seen.size % HUES.length]); return `background:${seen.get(k)}`; };
  }
  function table(d, ins, outs, m, o = {}) {
    const col = tint(d.cells), bad = new Set(((d.start && d.start.different) || []).map((x) => x.join())), sel = m.cell || [];
    return `<div class="mx-scroll"><table class="mx-tab"><tr><th class="mx-corner"><span>input →<br>output ↓</span></th>${ins.map((n, i) => `<th class="${sel[1] === i ? "on" : ""}">${esc(n)}</th>`).join("")}</tr>
      ${d.cells.map((r, y) => `<tr><th class="${sel[0] === y ? "on" : ""}">${esc(outs[y])}</th>${r.map((c, x) => { const b = bad.has(y + "," + x), on = sel[0] === y && sel[1] === x;
        const t = m.nums && c.value !== null && c.value !== undefined ? fx(c.value) : idx(c.text);
        return `<td data-mxc="${y},${x}" tabindex="0" class="${on ? "on" : ""}${b ? " bad" : ""}" style="${col(c)}" title="weight of ${esc(ins[x])} in ${esc(outs[y])}: ${esc(c.text)}${c.value !== null && c.value !== undefined ? " = " + fx(c.value) : ""}; ${c.paths} path${c.paths === 1 ? "" : "s"}. Click to see ${c.paths === 1 ? "it" : "them"}.">${t}${b ? `<div class="mx-was">start: ${idx(d.start.cells[y][x].text)}</div>` : ""}${o.count !== false && c.paths > 1 ? `<small>${c.paths} paths</small>` : ""}</td>`; }).join("")}</tr>`).join("")}</table></div>`;
  }
  function pathList(p, who, live) {
    if (!p.count) return `<p class="small muted" style="margin:2px 0">No path: this input never reaches this output, so its weight is 0.</p>`;
    const z = p.paths.some((q) => q.value === null);
    return `<ol class="mx-paths">${p.paths.map((q, i) => `<li ${live ? `data-mxp="${i}" tabindex="0"` : ""} title="${esc(q.nodes.join(" → "))}"><span class="mx-g">${q.gains.length ? q.gains.map((g) => `<b>${idx(/[-+−]./.test(g.slice(1)) && !/^\(.*\)$/.test(g) ? `(${g})` : g)}</b>`).join(" · ") : "<b>1</b>"}${q.delay ? ` · z<sup>−${q.delay}</sup>` : ""}</span>
        ${q.gains.length > 1 ? `<span class="muted">= ${idx(q.text)}</span>` : ""}${z ? "" : `<span class="mx-v">${fx(q.value)}</span>`}</li>`).join("")}</ol>
      ${p.count > p.paths.length ? `<p class="small muted">${p.paths.length} of ${p.count} paths listed; all are added below.</p>` : ""}`;
  }
  /** Add up term by term; terms that cancel are struck out. */
  function sumUp(p) {
    if (p.count < 2 || p.tally.every((t) => t.parts.length < 2)) return "";
    const zt = (t) => (t.delay ? `·z<sup>−${t.delay}</sup>` : ""), one = (t) => (t.term === "1" ? (t.delay ? `z<sup>−${t.delay}</sup>` : "number") : idx(t.term) + zt(t));
    return `<div class="mx-sum">${p.tally.map((t) => `<div class="${t.cancels ? "gone" : ""}"><b>${one(t)}</b>: ${t.parts.join(" + ").replace(/\+ −/g, "− ")}${t.parts.length > 1 ? ` = ${t.sum}` : ""}${t.cancels ? " <span>cancels</span>" : ""}</div>`).join("")}</div>`;
  }
  const equals = (d) => `<p class="mx-eq">Sum of the paths = <b>${idx(d.text)}</b>${d.value !== null && d.value !== undefined && d.text !== fx(d.value) && !/^\d+$/.test(d.text) ? ` = ${fx(d.value)}` : ""}</p>`;
  function definition(c, y, x) {
    if (!c.N || y >= c.N || x >= c.N) return "";
    const k = c.inverse ? x : y, n = c.inverse ? y : x, N = c.N;
    return `<p class="small" style="margin:4px 0">The definition of the ${c.inverse ? "inverse DCT, times N/2," : "DCT"} asks for ${k ? `cos((2·${n} + 1)·${k}·π/${2 * N}) = cos(${(2 * n + 1) * k}π/${2 * N})` : `e(0) = 1/√2`} = ${fx(k ? Math.cos((2 * n + 1) * k * Math.PI / (2 * N)) : Math.SQRT1_2)} here.</p>`;
  }
  function detail(d, ins, outs, m, c, titles, live) {
    if (!d.cell || !m.cell) return `<p class="small mx-hint">Click a weight in the table. You will see the paths it is made of, here and in the drawing.</p>`;
    const [y, x] = m.cell, s = d.start && d.start.cell, ok = d.start && !d.start.different.some((e) => e[0] === y && e[1] === x);
    return `<div class="mx-det"><p style="margin:2px 0 4px"><b>How ${esc(ins[x])} reaches ${esc(outs[y])}</b> <span class="muted small">Multiply the gains along a path, then add the paths. ${live ? "Point at a path to see it alone in the drawing." : ""}</span></p>
      <div class="mx-two">${s ? `<div><h5>${esc(titles[0])}: ${s.count} path${s.count === 1 ? "" : "s"}</h5>${pathList(s, "s", false)}${sumUp(s)}${equals({ text: d.start.cells[y][x].text, value: d.start.cells[y][x].value })}</div>` : ""}
        <div class="this"><h5>${esc(titles[1])}: ${d.cell.count} path${d.cell.count === 1 ? "" : "s"}${d.recursive ? ` in the first ${d.shown} clocks` : ""}</h5>${pathList(d.cell, "t", live)}${sumUp(d.cell)}${equals(d.cell)}</div></div>
      ${d.start ? `<p class="${ok ? "ok" : "bad"}" style="margin:4px 0"><b>${ok ? "✓ Same weight" : "✗ Different weight"}</b>${s ? "" : `: the start design needs ${idx(d.start.cells[y][x].text)}`}</p>` : ""}${m.mode === "whole" ? definition(c, y, x) : ""}</div>`;
  }
  const keysOf = (paths) => [...new Set(paths.flatMap((p) => p.nodes.flatMap((v, i) => (i ? [v, `e:${p.nodes[i - 1]}>${v}`, `×(${p.nodes[i - 1]}→${v})`] : [v]))))];

  function html(st) {
    state(st);
    return `<div class="mx" data-mx><p class="muted small">Computing the matrix …</p></div>`;
  }
  function verdict(d, c) {
    if (d.start === null) return "";
    const n = d.cells.length * d.cells[0].length, s = d.start;
    if (!s.equal) return `<p class="spec bad"><b>✗ ${s.different.length} of ${n} weights differ</b> from the start design (outlined in red), so the outputs differ too.</p>`;
    if (d.recursive) return `<p class="spec ok"><b>✓ ${n === 1 ? "The weight agrees" : `All ${n} weights agree`} with the start design over the first ${d.terms} clocks${s.latency ? `, ${s.latency} samples later` : ""}.</b> Feedback makes the weights endless, so this is a check, not the proof; the proof is the theorem of each step in the Recipe.</p>`;
    return `<p class="spec ok"><b>✓ ${n === 1 ? "The weight is" : `All ${n} weights are`} the same as in the start design.</b> So both designs give the same outputs for every input${s.latency ? `, ${s.latency} sample${s.latency === 1 ? "" : "s"} later (the added pipeline registers)` : ""}.</p>`;
  }

  async function wire(host, st, c) {
    const m = state(st);
    if (!host.querySelector("[data-mx]")) { m.keys = null; return; }
    if (m.graph !== c.graph) { m.graph = c.graph; m.data = null; m.path = null; if (!c.block) m.mode = "whole"; m.bdata = null; }
    if (m.problem !== c.problem + c.N + c.inverse) { m.problem = c.problem + c.N + c.inverse; m.cell = null; m.mode = "whole"; }
    const seq = ++m.seq, box = () => host.querySelector("[data-mx]"), alive = () => seq === m.seq && box();
    const live = () => (m.mode === "block" ? c.block.onCanvas : c.onCanvas);
    const mark = (paths) => { m.keys = paths && live() ? keysOf(paths) : null; if (host._applyHl) host._applyHl([]); };
    async function load() {
      if (m.mode === "block" && c.block) {
        if (!m.blocks || m.blocksOf !== c.block.before) { const r = await c.post("/api/archmap", { graph: c.block.before }); m.blocksOf = c.block.before;
          m.blocks = (r.blocks || []).filter((b) => !c.block.ids || c.block.ids.includes(b.id)); }
        const b = m.blocks.find((x) => x.id === m.block) || m.blocks[0]; if (!b) { m.mode = "whole"; return load(); }
        m.block = b.id; if (m.cell && (m.cell[0] > 1 || m.cell[1] > 1)) m.cell = null; if (!m.cell) m.cell = [0, 0];
        const body = { graph: c.block.after, start: c.block.before, sources: [b.u, b.v], sinks: [b.p, b.q], cell: m.cell };
        return { d: await c.post("/api/transfer", body), b };
      }
      if (m.cell && m.data && (m.cell[0] >= m.data.outputs.length || m.cell[1] >= m.data.inputs.length)) m.cell = null;
      const ask = (cell) => c.post("/api/transfer", { graph: c.graph, ...(c.start !== c.graph ? { start: c.start } : {}), ...(c.N ? { N: c.N } : {}), ...(cell ? { cell } : {}) });
      const key = m.cell ? m.cell.join() : "";
      if (!m.data || m.data.error || m.dkey !== key) { let d = await ask(m.cell); if (d.error && m.cell) { m.cell = null; d = await ask(null); } m.data = d; m.dkey = m.cell ? m.cell.join() : ""; }
      return { d: m.data };
    }
    async function paint() {
      const { d, b } = await load(); if (!alive()) return;
      const el = box(), top = el.querySelector(".mx-scroll") ? el.querySelector(".mx-scroll").scrollLeft : 0;
      if (d.error) { el.innerHTML = `<p class="bad small">${esc(d.error)}</p>`; mark(null); return; }
      const inner = m.mode === "block", ins = inner ? [b.u, b.v] : names(d.inputs, "in", c), outs = inner ? [b.p, b.q] : names(d.outputs, "out", c);
      const numeric = d.cells.some((r) => r.some((x) => x.value !== null && x.value !== undefined && x.text !== "0" && x.text !== "1")) && !inner;
      const tabs = c.block ? `<span class="mx-modes"><button data-mxm="whole" class="${inner ? "" : "on"}">Whole design</button><button data-mxm="block" class="${inner ? "on" : ""}">Inside one 3-multiplier block</button></span>` : "";
      const count = (t) => t.cells.flat().reduce((a, x) => a + x.paths, 0);
      el.innerHTML = `<div class="mx-bar">${tabs}${inner && m.blocks.length > 1 ? `<label class="small">block <select data-mxb>${m.blocks.map((x) => `<option value="${esc(x.id)}"${x.id === b.id ? " selected" : ""}>${esc(x.u)}, ${esc(x.v)} → ${esc(x.p)}, ${esc(x.q)}</option>`).join("")}</select></label>` : ""}
          ${numeric ? `<label class="small"><input type="checkbox" data-mxn${m.nums ? " checked" : ""}> show numbers</label>` : ""}</div>
        ${inner ? `<p class="small" style="margin:4px 0">One rotator turns two values (<code>${esc(b.u)}</code>, <code>${esc(b.v)}</code>) into two others. The old block used 4 multiplications, the new one uses 3.
            Its paths are different, but the extra terms cancel, so the 2 × 2 table of weights stays the same.</p>`
          : `<p class="small" style="margin:4px 0"><b>Each output is a weighted sum of the inputs.</b> Row = output, column = input, cell = the weight. Two designs with the same table are equivalent, however different they look.
            ${d.cells.some((r) => r.some((x) => x.paths > 1)) ? "The small text says how many paths add up to the weight." : ""}${d.recursive ? ` Feedback sends the signal round the loop again and again, so the weights never end; the first ${d.shown} clocks are written out.` : ""}${c.folded ? " This is the design before folding: folding shares the hardware and does not change the weights." : ""}</p>`}
        ${c.start === c.graph && !inner ? c.folded ? `<p class="spec ok"><b>✓ Folding keeps the weights.</b> The start design was folded directly, so this is its table.</p>` : `<p class="spec small">This is the start design. Apply a transformation, and this table is compared with the new design's.</p>`
          : inner ? `<p class="spec ${d.start.equal ? "ok" : "bad"}"><b>${d.start.equal ? "✓ The 4 weights are the same before and after." : "✗ The weights differ."}</b> So the block can be swapped anywhere without changing the outputs.</p>` : verdict(d, c)}
        ${table(d, ins, outs, m)}
        ${detail(d, ins, outs, m, c, inner ? ["Before, 4 multipliers", "After, 3 multipliers"] : ["Start design", c.start === c.graph ? "Start design" : "This design"], live())}
        <p class="muted small" style="margin:6px 0 0">${inner ? "" : c.N ? `c<sub>i</sub> = cos(iπ/${2 * c.N}). Try it: put 1 on one input and 0 on the others, and the outputs are that column. ` : `z<sup>−1</sup> = one clock of delay${d.inputs.length > 1 ? ` (${d.inputs.length} samples)` : ""}. `}Why the table is enough (proved in Lean): <code>Arch.eval_eq</code>, output = matrix × input; <code>Arch.equiv_of_implements</code>, same matrix, same outputs. <a href="#lean/transfer-matrix">Explained with an example ›</a></p>`;
      const sc = el.querySelector(".mx-scroll"); if (sc) sc.scrollLeft = top;
      mark(d.cell ? d.cell.paths : null);
      el.querySelectorAll("[data-mxc]").forEach((t) => { const go = () => { const k = t.dataset.mxc.split(",").map(Number);
          m.cell = m.mode !== "block" && m.cell && m.cell.join() === k.join() ? null : k; paint(); };
        t.onclick = go; t.onkeydown = (e) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); go(); } }; });
      el.querySelectorAll("[data-mxp]").forEach((t) => { t.onmouseenter = t.onfocus = () => mark([d.cell.paths[+t.dataset.mxp]]); t.onmouseleave = t.onblur = () => mark(d.cell.paths); });
      el.querySelectorAll("[data-mxm]").forEach((t) => (t.onclick = () => { m.mode = t.dataset.mxm; m.cell = null; paint(); }));
      const bs = el.querySelector("[data-mxb]"); if (bs) bs.onchange = () => { m.block = bs.value; paint(); };
      const nb = el.querySelector("[data-mxn]"); if (nb) nb.onchange = () => { m.nums = nb.checked; paint(); };
    }
    await paint();
  }
  window.MXPane = { html, wire };
})();
