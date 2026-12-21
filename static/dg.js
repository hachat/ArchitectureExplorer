/* Dependence graph pane of the Explorer (Parhi §1.4.4 and Ch. 7; Lean lean/DspKb/Dependence.lean, namespace DSP.DG).
   Mirrors app/dependence.py (tests/test_dependence.py runs both and compares):
     DG.firDG(N, K)                 regular FIR DG of Fig. 7.2: node (i, j) adds w_j·x(i) into y(i + j)
     DG.systolic(N, K, design | {d, p, s})   linear mapping: processor pᵀI, time sᵀI, checks (7.2)/(7.3), HUE, edge table
   The "this design" view asks POST /api/dg {graph, iterations} for the DG of the current design unrolled over iterations.
   The pane is drawn by DGPane.html(st, ctx) and wired by DGPane.wire(host, st, ctx); lean.js only hosts it. */
(function () {
  "use strict";
  const FIR_EDGES = [
    { id: "w", label: "weight", e: [1, 0], note: "w_j is the same for every output: no precedence, may be reversed" },
    { id: "x", label: "input", e: [0, 1], note: "x(i) is the same for every tap: no precedence, may be reversed" },
    { id: "y", label: "result", e: [1, -1], note: "partial sum of y(i + j): reversed only by associativity" },
  ];
  const DESIGNS = {
    B1: { name: "B1: broadcast inputs, move results, weights stay", d: [1, 0], p: [0, 1], s: [1, 0], table: "7.1", eq: "7.5", printed: 192, pdf: 207, lean: "DG.table71" },
    B2: { name: "B2: broadcast inputs, move weights, results stay", d: [1, -1], p: [1, 1], s: [1, 0], table: "7.2", eq: "7.7", printed: 194, pdf: 209, lean: "DG.table72" },
    F: { name: "F: fan-in results, move inputs, weights stay", d: [1, 0], p: [0, 1], s: [1, 1], table: "7.3", eq: "7.9", printed: 196, pdf: 211, lean: "DG.table73" },
    R1: { name: "R1: results stay, inputs and weights move in opposite directions", d: [1, -1], p: [1, 1], s: [1, -1], table: "7.4", eq: "7.10", printed: 198, pdf: 213, lean: "DG.table74" },
    R2: { name: "R2: results stay, inputs and weights move in the same direction at different speeds", d: [1, -1], p: [1, 1], s: [2, 1], table: "7.5", eq: "7.12", printed: 199, pdf: 214, lean: "DG.table75" },
    dualR2: { name: "Dual R2: results stay, weights faster than inputs", d: [1, -1], p: [1, 1], s: [1, 2], table: "7.5", eq: "7.12", printed: 199, pdf: 214, lean: "DG.table75" },
    W1: { name: "W1: weights stay, inputs and results move in opposite directions", d: [1, 0], p: [0, 1], s: [2, 1], table: "7.6", eq: "7.13", printed: 200, pdf: 215, lean: "DG.table76" },
    W2: { name: "W2: weights stay, inputs and results move in the same direction", d: [1, 0], p: [0, 1], s: [1, 2], table: "7.7", eq: "7.14", printed: 200, pdf: 215, lean: "DG.table77" },
    dualW2: { name: "Dual W2: weights stay, inputs and results move in the same direction", d: [1, 0], p: [0, 1], s: [1, -1], table: "7.7", eq: "7.14", printed: 200, pdf: 215, lean: "DG.table77" },
    ex741: { name: "Example 7.4.1: s from the scheduling inequalities (T_mult 5, T_add 2, T_com 1)", d: [1, -1], p: [1, 1], s: [9, 1], table: "7.8", eq: "7.23", printed: 205, pdf: 220, lean: "DG.table78" },
  };
  const LEAN = ["DG.DepGraph.acyclic_of_schedule", "DG.ofGDFG_periodic_iff", "DG.firDG_correct", "DG.Mapping.injective", "DG.Mapping.edge_uniform",
    "DG.Mapping.proc_along", "DG.Mapping.time_along", "DG.Mapping.respects", "DG.designs_feasible", "DG.designs_hue"];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1];

  function firDG(N, K) {
    if (!(N >= 1 && N <= 32 && K >= 1 && K <= 48)) throw new Error("taps N must be 1…32 and samples K 1…48");
    const nodes = [], edges = [], has = (i, j) => i >= 0 && i < K && j >= 0 && j < N;
    for (let j = 0; j < N; j++) for (let i = 0; i < K; i++) nodes.push({ id: `${i},${j}`, i, j, computes: `y(${i + j}) += w${j}·x(${i})` });
    const pts = []; for (let i = 0; i < K; i++) for (let j = 0; j < N; j++) pts.push([i, j]);
    for (const [i, j] of pts) for (const f of FIR_EDGES) if (has(i + f.e[0], j + f.e[1])) edges.push({ from: `${i},${j}`, to: `${i + f.e[0]},${j + f.e[1]}`, kind: f.id });
    return { kind: "dg", N, K, nodes, edges, fundamental_edges: FIR_EDGES.map((f) => ({ id: f.id, label: f.label, e: f.e.slice(), note: f.note })) };
  }

  function role(id, pe, se) {
    if (pe === 0) return "stays" + (se ? ` (recirculates through ${se} D)` : "");
    if (se === 0) return id === "y" ? "fan-in (summed in one clock)" : "broadcast";
    return `moves ${Math.abs(pe)} PE ${pe > 0 ? "right" : "left"} per ${se} D`;
  }

  function systolic(N, K, design, vec) {
    let d, p, s;
    if (design) { const D = DESIGNS[design]; if (!D) throw new Error("unknown design"); ({ d, p, s } = D); }
    else ({ d, p, s } = vec);
    d = d.map(Number); p = p.map(Number); s = s.map(Number);
    if (![...d, ...p, ...s].every(Number.isInteger)) throw new Error("d, p and s must be integer vectors");
    const g = firDG(N, K), sd = dot(s, d);
    const checks = [
      { id: "p_orthogonal_d", ok: dot(p, d) === 0, detail: `pᵀd = ${dot(p, d)} (must be 0, eq. 7.2: nodes along d share a processor)` },
      { id: "s_not_orthogonal_d", ok: sd !== 0, detail: `sᵀd = ${sd} (must be ≠ 0, eq. 7.3: one processor never runs two nodes at once)` },
      { id: "p_nonzero", ok: !(p[0] === 0 && p[1] === 0), detail: "p ≠ 0 (a processor axis)" },
    ];
    const feasible = checks.every((c) => c.ok);
    const table = FIR_EDGES.map((f) => { let v = f.e.slice(); const rev = dot(s, v) < 0; if (rev) v = [-v[0], -v[1]];
      const pe = dot(p, v), se = dot(s, v); return { id: f.id, label: f.label, e: v, reversed: rev, pe, se, role: feasible ? role(f.id, pe, se) : "" }; });
    const revd = table.filter((t) => t.reversed).map((t) => t.label);
    checks.push({ id: "causal", ok: true, detail: "sᵀe ≥ 0 on every edge" + (revd.length ? ` after reversing ${revd.join(", ")} (no precedence / associativity, p. 198)` : "") });
    for (const n of g.nodes) { n.pe = dot(p, [n.i, n.j]); n.t = dot(s, [n.i, n.j]); }
    const out = { N, K, design: design || null, mapping: { d, p, s }, checks, feasible, dg: g, edges: table, lean: design ? [DESIGNS[design].lean, ...LEAN] : LEAN };
    if (!feasible) return out;
    const seen = new Map(), busy = new Map();
    for (const n of g.nodes) { const k = n.pe + "@" + n.t; seen.set(k, [...(seen.get(k) || []), n.id]); busy.set(n.pe, (busy.get(n.pe) || 0) + 1); }
    const pes = [...busy.keys()].sort((a, b) => a - b), times = g.nodes.map((n) => n.t);
    Object.assign(out, { hue: 1 / Math.abs(sd), hue_den: Math.abs(sd), period: Math.abs(sd), conflicts: [...seen.values()].filter((v) => v.length > 1),
      pes, pe_count: pes.length, time_span: [Math.min(...times), Math.max(...times)],
      array: { pes: pes.map((q) => ({ pe: q, tasks: busy.get(q) })), links: table.map((t) => ({ signal: t.label, id: t.id, hop: t.pe, delays: t.se, role: t.role })) } });
    return out;
  }

  // ------------------------------------------------------------------ drawing
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c]);
  const PAL = ["#4e79a7", "#f28e2b", "#59a14f", "#e15759", "#76b7b2", "#edc948", "#b07aa1", "#ff9da7", "#9c755f", "#7f7f7f"];
  const peColor = (q, pes) => PAL[((pes.indexOf(q) % PAL.length) + PAL.length) % PAL.length];
  const EC = { w: "#8a8a8a", x: "#2f6fb0", y: "#2e8b57" };
  const arrowDefs = (pfx) => `<defs>${Object.entries({ ...EC, o: "#d9822b", k: "#555" }).map(([k, c]) => `<marker id="${pfx}${k}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="${c}"/></marker>`).join("")}</defs>`;
  const line = (x1, y1, x2, y2, r, col, mk, extra = "") => { const dx = x2 - x1, dy = y2 - y1, L = Math.hypot(dx, dy) || 1, ux = dx / L, uy = dy / L;
    return `<line x1="${(x1 + ux * r).toFixed(1)}" y1="${(y1 + uy * r).toFixed(1)}" x2="${(x2 - ux * (r + 1)).toFixed(1)}" y2="${(y2 - uy * (r + 1)).toFixed(1)}" stroke="${col}" stroke-width="1.4" marker-end="url(#${mk})"${extra}/>`; };

  // Space representation (Fig. 7.2): i to the right, j upwards; colour = processor, number = time step
  function svgSpace(r, opt) {
    const g = r.dg, N = g.N, K = g.K, S = 46, ox = 52, oy = 26, W = ox + (K - 1) * S + 70, H = oy + (N - 1) * S + 62, R = 13;
    const X = (i) => ox + i * S, Y = (j) => oy + (N - 1 - j) * S;
    const tab = Object.fromEntries(r.edges.map((t) => [t.id, t]));
    let s = `<svg class="dg-svg" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" role="img" aria-label="dependence graph">${arrowDefs("dga")}`;
    // equal-time lines sᵀI = t (hyperplanes of the schedule)
    if (r.feasible && opt.hyper) {
      for (let t = r.time_span[0]; t <= r.time_span[1]; t++) { const pts = g.nodes.filter((n) => n.t === t).sort((a, b) => a.i - b.i || a.j - b.j); if (pts.length < 2) continue;
        const a = pts[0], b = pts[pts.length - 1]; s += `<line x1="${X(a.i)}" y1="${Y(a.j)}" x2="${X(b.i)}" y2="${Y(b.j)}" stroke="#c9b458" stroke-width="7" stroke-opacity="0.22" stroke-linecap="round"/>`; } }
    for (const e of g.edges) { const [i1, j1] = e.from.split(",").map(Number), [i2, j2] = e.to.split(",").map(Number), rev = tab[e.kind] && tab[e.kind].reversed;
      s += rev ? line(X(i2), Y(j2), X(i1), Y(j1), R, EC[e.kind], "dga" + e.kind) : line(X(i1), Y(j1), X(i2), Y(j2), R, EC[e.kind], "dga" + e.kind); }
    for (const n of g.nodes) { const col = r.feasible ? peColor(n.pe, r.pes) : "#fff";
      s += `<g data-dgkeys="${esc(JSON.stringify([`×(t${n.j}→a${n.j})`, `a${n.j}`, `t${n.j}`]))}"><title>node (${n.i}, ${n.j}): ${esc(n.computes)}${r.feasible ? ` · processor pᵀI = ${n.pe} · time sᵀI = ${n.t}` : ""}</title>
        <circle cx="${X(n.i)}" cy="${Y(n.j)}" r="${R}" fill="${col}" fill-opacity="${r.feasible ? 0.85 : 1}" stroke="#333" stroke-width="1"/>
        <text x="${X(n.i)}" y="${Y(n.j) + 4}" text-anchor="middle" font-size="11" fill="${r.feasible ? "#fff" : "#333"}" font-weight="600">${r.feasible ? n.t : ""}</text></g>`; }
    for (let i = 0; i < K; i++) s += `<text x="${X(i)}" y="${Y(0) + 30}" text-anchor="middle" font-size="11.5">x(${i})</text>`;
    for (let j = 0; j < N; j++) s += `<text x="${ox - 22}" y="${Y(j) + 4}" text-anchor="end" font-size="11.5">w${j}</text>`;
    s += `<text x="${W - 6}" y="${Y(0) + 46}" text-anchor="end" font-size="10.5" fill="#777">i →</text><text x="8" y="12" font-size="10.5" fill="#777">j ↑</text>`;
    if (r.feasible) { const [d1, d2] = r.mapping.d, L = 26, cx = W - 40, cy = 22, nx = d1 / Math.hypot(d1, d2), ny = -d2 / Math.hypot(d1, d2);
      s += `<line x1="${cx - nx * L / 2}" y1="${cy - ny * L / 2}" x2="${cx + nx * L / 2}" y2="${cy + ny * L / 2}" stroke="#555" stroke-width="2.2" marker-end="url(#dgak)"/><text x="${cx}" y="${cy + 26}" text-anchor="middle" font-size="10.5" fill="#555">d</text>`; }
    return s + "</svg>";
  }

  // Space-time representation: processor pᵀI across, time sᵀI down
  function svgSpaceTime(r) {
    const g = r.dg, pes = r.pes, [t0, t1] = r.time_span, SX = 40, SY = 26, ox = 46, oy = 30, R = 10;
    const W = ox + (pes.length - 1) * SX + 40, H = oy + (t1 - t0) * SY + 26;
    const X = (q) => ox + pes.indexOf(q) * SX, Y = (t) => oy + (t - t0) * SY;
    const at = new Map(g.nodes.map((n) => [n.id, n]));
    let s = `<svg class="dg-svg" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" role="img" aria-label="space-time representation">${arrowDefs("dgb")}`;
    for (const q of pes) s += `<text x="${X(q)}" y="14" text-anchor="middle" font-size="10.5" fill="#555">PE ${q}</text><line x1="${X(q)}" y1="20" x2="${X(q)}" y2="${H - 6}" stroke="#eee"/>`;
    for (let t = t0; t <= t1; t++) s += `<text x="${ox - 18}" y="${Y(t) + 4}" text-anchor="end" font-size="10" fill="#777">t=${t}</text>`;
    const tab = Object.fromEntries(r.edges.map((t) => [t.id, t]));
    for (const e of g.edges) { let a = at.get(e.from), b = at.get(e.to); if (tab[e.kind].reversed) [a, b] = [b, a];
      if (a.pe === b.pe && a.t === b.t) continue; s += line(X(a.pe), Y(a.t), X(b.pe), Y(b.t), R, EC[e.kind], "dgb" + e.kind, ' stroke-opacity="0.75"'); }
    for (const n of g.nodes) s += `<g><title>(${n.i}, ${n.j}) ${esc(n.computes)} on PE ${n.pe} at t = ${n.t}</title><circle cx="${X(n.pe)}" cy="${Y(n.t)}" r="${R}" fill="${peColor(n.pe, pes)}" stroke="#333"/>
      <text x="${X(n.pe)}" y="${Y(n.t) + 3.5}" text-anchor="middle" font-size="8.5" fill="#fff">${n.i},${n.j}</text></g>`;
    return s + "</svg>";
  }

  // The systolic array: one box per processor, one lane per signal (link = pᵀe processors, sᵀe delays)
  function svgArray(r) {
    const pes = r.pes, show = pes.slice(0, 8), more = pes.length - show.length, BW = 46, GAP = 40, ox = 64, top = 8, laneH = 22;
    const W = ox + show.length * (BW + GAP) + (more ? 40 : 0), H = top + 34 + r.edges.length * laneH + 6;
    const X = (k) => ox + k * (BW + GAP);
    let s = `<svg class="dg-svg" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" role="img" aria-label="systolic array">${arrowDefs("dgc")}`;
    show.forEach((q, k) => { s += `<rect x="${X(k)}" y="${top}" width="${BW}" height="26" rx="5" fill="${peColor(q, pes)}" fill-opacity="0.85" stroke="#333"/><text x="${X(k) + BW / 2}" y="${top + 17}" text-anchor="middle" font-size="11" fill="#fff" font-weight="600">PE ${q}</text>`; });
    if (more) s += `<text x="${X(show.length) - 6}" y="${top + 17}" font-size="12">… +${more}</text>`;
    r.edges.forEach((t, li) => { const y = top + 42 + li * laneH, col = EC[t.id];
      s += `<text x="${ox - 8}" y="${y + 4}" text-anchor="end" font-size="10.5" fill="${col}">${esc(t.label)}</text>`;
      show.forEach((q, k) => { const cx = X(k) + BW / 2;
        if (t.pe === 0) s += `<path d="M${cx - 9},${y} a9,7 0 1,1 18,0" fill="none" stroke="${col}" stroke-width="1.4" marker-end="url(#dgc${t.id})"/>${t.se ? `<text x="${cx + 13}" y="${y + 4}" font-size="9.5" fill="${col}">${t.se}D</text>` : ""}`;
        else if (k + 1 < show.length) { const a = t.pe > 0 ? X(k) + BW : X(k + 1), b = t.pe > 0 ? X(k + 1) : X(k) + BW;
          s += line(a, y, b, y, 0, col, "dgc" + t.id) + `<text x="${(X(k) + BW + X(k + 1)) / 2}" y="${y - 3}" text-anchor="middle" font-size="9.5" fill="${col}">${t.se ? t.se + "D" : "0D"}${Math.abs(t.pe) > 1 ? ` ×${Math.abs(t.pe)}` : ""}</text>`; } }); });
    return s + "</svg>";
  }

  // Unrolled DG of any design: rows = operations, columns = iterations
  function svgUnrolled(u) {
    const ops = u.ops, K = u.K, SX = 74, SY = 30, ox = 112, oy = 26, R = 10, W = ox + (K - 1) * SX + 40, H = oy + (ops.length - 1) * SY + 22;
    const X = (n) => ox + n * SX, Y = (v) => oy + ops.indexOf(v) * SY, at = new Map(u.nodes.map((n) => [n.id, n]));
    let s = `<svg class="dg-svg" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" role="img" aria-label="unrolled dependence graph">${arrowDefs("dgd")}`;
    for (let n = 0; n < K; n++) s += `<text x="${X(n)}" y="12" text-anchor="middle" font-size="10.5" fill="#555">n = ${n}</text>`;
    ops.forEach((v) => { s += `<text x="${ox - 18}" y="${Y(v) + 4}" text-anchor="end" font-size="10.5">${esc(v.length > 16 ? v.slice(0, 15) + "…" : v)}</text>`; });
    for (const e of u.edges) { const a = at.get(e.from), b = at.get(e.to), x1 = X(a.n), y1 = Y(a.v), x2 = X(b.n), y2 = Y(b.v);
      if (e.w === 0 && x1 === x2) { const bend = 14 + Math.abs(y2 - y1) * 0.12; s += `<path d="M${x1 + R},${y1} C${x1 + R + bend},${y1} ${x2 + R + bend},${y2} ${x2 + R},${y2}" fill="none" stroke="#555" stroke-width="1.2" marker-end="url(#dgdk)"/>`; }
      else s += line(x1, y1, x2, y2, R, e.w ? "#d9822b" : "#555", e.w ? "dgdo" : "dgdk"); }
    const col = { mult: "#4e79a7", add: "#59a14f", input: "#fff", output: "#fff" };
    for (const n of u.nodes) s += `<g data-dgkeys="${esc(JSON.stringify([n.v]))}"><title>${esc(n.v)}, iteration ${n.n}: ${esc(n.op || "")}, starts at ${n.start} u.t. (ASAP), takes ${n.time} u.t.</title>
      <circle cx="${X(n.n)}" cy="${Y(n.v)}" r="${R}" fill="${col[n.op] || "#ddd"}" stroke="#333"/><text x="${X(n.n)}" y="${Y(n.v) + 3.5}" text-anchor="middle" font-size="8.5" fill="${n.op === "mult" || n.op === "add" ? "#fff" : "#333"}">${+n.start.toFixed(1)}</text></g>`;
    return s + "</svg>";
  }

  // ------------------------------------------------------------------ pane
  const DEF = { mode: "fir", design: "B1", d: [1, 0], p: [0, 1], s: [1, 0], K: 6, view: "space", hyper: true, iters: 3, un: null, unKey: null, busy: false };
  const state = (st) => (st.dg = st.dg || { ...DEF, ...(() => { try { return JSON.parse(localStorage.getItem("xl-dg-v1") || "{}"); } catch (e) { return {}; } })(), un: null, unKey: null, busy: false });
  const save = (o) => { try { const { mode, design, d, p, s, K, view, hyper, iters } = o; localStorage.setItem("xl-dg-v1", JSON.stringify({ mode, design, d, p, s, K, view, hyper, iters })); } catch (e) { /* private mode */ } };
  const vin = (id, v) => `<input class="dg-v" data-dgv="${id}" type="number" value="${v}" step="1" style="width:44px">`;
  const vrow = (k, v, tip) => `<span title="${esc(tip)}"><b>${k}</b> = (${vin(k + "0", v[0])}, ${vin(k + "1", v[1])})</span>`;
  const why = `<p class="muted small" style="margin-top:0"><b>Good for:</b> seeing every multiply-add of every output as its own dot, with arrows for what each one needs.
    Pick a direction to squash the dots into a row of identical processors (a systolic array) and a schedule for when each runs: the pane shows how many
    processors you get, how busy they are and how the data flows between them (Parhi §1.4.4, Ch. 7).</p>`;

  function html(st, ctx) {
    const o = state(st), N = Math.max(1, Math.min(32, ctx.N || 4));
    const modeBar = `<div class="dg-bar"><button data-dgmode="fir" class="${o.mode === "fir" ? "on" : ""}" title="The 2D DG of the FIR filter (Fig. 7.2) and its systolic mappings (§7.3)">FIR DG → systolic array</button>
      <button data-dgmode="unrolled" class="${o.mode === "unrolled" ? "on" : ""}" title="The DG of the design on the canvas, all iterations unrolled (§1.4.4)">This design, unrolled</button></div>`;
    if (o.mode === "unrolled") {
      const u = o.un;
      return why + modeBar + `<div class="dg-bar"><label>iterations <input id="dg-iters" type="number" min="1" max="8" value="${o.iters}" style="width:48px"></label>
        <button id="dg-unroll">${o.busy ? "Unrolling…" : "Unroll the shown design"}</button></div>
        ${u && u.error ? `<p class="bad">${esc(u.error)}</p>` : ""}
        ${u && !u.error ? `<p class="small" style="margin:4px 0">${esc(u.name)}: ${u.nodes.length} computations, ${u.edges.length} precedence edges, no delays.
            Black: same iteration; <span style="color:#d9822b">orange</span>: an edge with w delays goes from iteration n to n + w. The number in a node is its ASAP start time (u.t.); the last result ends at ${+u.asap_span.toFixed(2)} u.t.</p>
          <div class="dg-scroll">${svgUnrolled(u)}</div>
          <p class="muted small">Lean: <code>DG.ofGDFG</code> (the construction), <code>DG.ofGDFG_periodic_iff</code> (a schedule T·n + t(v) works iff t(u) + T<sub>u</sub> ≤ t(v) + T·w on every DFG edge),
            <code>DG.DepGraph.acyclic_of_schedule</code>.</p>` : `<p class="muted small">Unrolls the design shown on the canvas: one node per operation and iteration; delays become links to later iterations.</p>`}`;
    }
    let r, err = null;
    try { r = o.design !== "custom" ? systolic(N, o.K, o.design) : systolic(N, o.K, null, { d: o.d, p: o.p, s: o.s }); } catch (e) { err = e.message; }
    const m = r ? r.mapping : o, D = DESIGNS[o.design];
    const controls = `<div class="dg-bar"><label>design <select id="dg-design">${Object.entries(DESIGNS).map(([k, v]) => `<option value="${k}"${k === o.design ? " selected" : ""}>${esc(v.name.split(":")[0])}</option>`).join("")}
        <option value="custom"${o.design === "custom" ? " selected" : ""}>custom d, p, s</option></select></label>
      <label title="input samples shown">samples K <input id="dg-K" type="number" min="1" max="24" value="${o.K}" style="width:46px"></label>
      <span class="muted small">taps N = ${N} (from the design)</span></div>
      <div class="dg-bar dg-vecs">${vrow("d", m.d, "projection vector: nodes I and I + k·d run on the same processor")}${vrow("p", m.p, "processor space vector: node I runs on processor pᵀI")}${vrow("s", m.s, "scheduling vector: node I runs at time sᵀI")}</div>
      ${D ? `<p class="small" style="margin:2px 0 6px">${esc(D.name)} — eq. (${D.eq}), Table ${D.table}, <a href="#page/${D.pdf}">p. ${D.printed}</a>; Lean <code>${D.lean}</code></p>` : ""}`;
    if (err) return why + modeBar + controls + `<p class="bad">${esc(err)}</p>`;
    const checks = `<div class="dg-checks">${r.checks.map((c) => `<span class="${c.ok ? "ok" : "bad"}" title="${esc(c.detail)}">${c.ok ? "✓" : "✗"} ${esc(c.detail)}</span>`).join("")}</div>`;
    const chips = r.feasible ? `<div class="dg-chips"><span class="chip" title="processors = distinct pᵀI over the DG nodes shown">PEs <b>${r.pe_count}</b></span>
        <span class="chip" title="hardware utilization efficiency 1/|sᵀd| (DG.Mapping.time_along)">HUE <b>1/${r.hue_den}</b></span>
        <span class="chip" title="time steps from the first to the last computation">schedule <b>${r.time_span[1] - r.time_span[0] + 1}</b> clocks</span>
        <span class="chip" title="DG.Mapping.injective: a feasible mapping never puts two nodes on one processor at the same time">conflicts <b>${r.conflicts.length}</b></span></div>` : "";
    const table = `<table class="mtab dg-tab"><tr><th>edge</th><th>e</th><th>pᵀe</th><th>sᵀe</th><th>in the array</th></tr>${r.edges.map((t) => `<tr><td style="color:${EC[t.id]}"><b>${esc(t.label)}</b></td>
        <td>(${t.e.join(", ")})${t.reversed ? ' <span class="badge partial" title="sᵀe was negative: the edge is reversed (p. 198)">reversed</span>' : ""}</td><td>${t.pe}</td><td>${t.se}</td><td class="small">${esc(t.role)}</td></tr>`).join("")}</table>`;
    const views = `<div class="dg-bar"><button data-dgview="space" class="${o.view === "space" ? "on" : ""}" title="Fig. 7.2: nodes (i, j); colour = processor, number = time step">Dependence graph</button>
        <button data-dgview="st" class="${o.view === "st" ? "on" : ""}"${r.feasible ? "" : " disabled"} title="Space-time representation (Fig. 7.5): processor across, time down">Space-time</button>
        <button data-dgview="array" class="${o.view === "array" ? "on" : ""}"${r.feasible ? "" : " disabled"} title="The systolic array (Fig. 7.3): processors and links with their delays">Systolic array</button>
        ${o.view === "space" ? `<label class="small"><input id="dg-hyper" type="checkbox"${o.hyper ? " checked" : ""}> equal-time lines</label>` : ""}</div>`;
    const v = !r.feasible || o.view === "space" ? svgSpace(r, o) : o.view === "st" ? svgSpaceTime(r) : svgArray(r);
    const legend = `<p class="muted small" style="margin:4px 0">Edges: <span style="color:${EC.w}">weight [1 0]</span>, <span style="color:${EC.x}">input [0 1]</span>, <span style="color:${EC.y}">result [1 −1]</span>.
      Node (i, j) computes y(i + j) += w<sub>j</sub>·x(i); following the result edges down to j = 0 gives y(n) = Σ w<sub>j</sub>x(n − j) (<code>DG.firDG_correct</code>, any N).
      ${r.feasible ? "Colour = processor pᵀI, number = time step sᵀI; hover a node for details." : "Fix the checks to map the graph."}</p>`;
    return why + modeBar + controls + checks + chips + views + `<div class="dg-scroll">${v}</div>` + legend + table
      + `<details class="small"><summary>Lean theorems</summary><p>${r.lean.map((x) => `<code>${esc(x)}</code>`).join(", ")} — file <a href="#lean/dependence">DspKb/Dependence.lean</a></p></details>`;
  }

  function wire(host, st, ctx) {
    const o = state(st), q = (s) => host.querySelector(s), rerender = () => { save(o); ctx.render(); };
    // cross-highlighting with the canvas and the lifetime charts (document event "dspkb:highlight"; keys = node ids, "×(a→b)" multipliers)
    host.querySelectorAll(".wb-pane[data-pane=\"dg\"] [data-dgkeys]").forEach((el) => {
      el.addEventListener("mouseenter", () => { const keys = JSON.parse(el.dataset.dgkeys); hlApply(keys); document.dispatchEvent(new CustomEvent("dspkb:highlight", { detail: { source: "dg", keys } })); });
      el.addEventListener("mouseleave", () => { hlApply([]); document.dispatchEvent(new CustomEvent("dspkb:highlight", { detail: { source: "dg", keys: [] } })); }); });
    host.querySelectorAll("[data-dgmode]").forEach((b) => (b.onclick = () => { o.mode = b.dataset.dgmode; rerender(); }));
    host.querySelectorAll("[data-dgview]").forEach((b) => (b.onclick = () => { o.view = b.dataset.dgview; rerender(); }));
    const ds = q("#dg-design"); if (ds) ds.onchange = () => { const k = ds.value; if (k !== "custom") { const D = DESIGNS[k]; o.d = D.d.slice(); o.p = D.p.slice(); o.s = D.s.slice(); } o.design = k; rerender(); };
    const kk = q("#dg-K"); if (kk) kk.onchange = () => { o.K = Math.max(1, Math.min(24, +kk.value || 6)); rerender(); };
    const hy = q("#dg-hyper"); if (hy) hy.onchange = () => { o.hyper = hy.checked; rerender(); };
    host.querySelectorAll("[data-dgv]").forEach((el) => (el.onchange = () => { const k = el.dataset.dgv, D = DESIGNS[o.design];
      if (D) { o.d = D.d.slice(); o.p = D.p.slice(); o.s = D.s.slice(); }
      o[k[0]][+k[1]] = Math.trunc(+el.value || 0); o.design = "custom"; rerender(); }));
    const it = q("#dg-iters"); if (it) it.onchange = () => { o.iters = Math.max(1, Math.min(8, +it.value || 3)); o.un = null; rerender(); };
    const ub = q("#dg-unroll"); if (ub) ub.onclick = async () => { o.busy = true; ctx.render();
      const g = ctx.graph();
      o.un = !g ? { error: "no design on the canvas" }
        : g.kind === "folded" ? { error: "A folded design is time-multiplexed hardware, not one operation per node, so it has no dependence graph of its own. Click the design before the fold in the Recipe to unroll that." }
        : await ctx.post("/api/dg", { graph: g, iterations: o.iters, t_mult: ctx.tm, t_add: ctx.ta });
      o.busy = false; rerender(); };
  }

  function hlApply(keys) {
    const k = new Set(keys || []);
    document.querySelectorAll("[data-dgkeys]").forEach((el) => el.classList.toggle("hl", k.size > 0 && JSON.parse(el.dataset.dgkeys).some((x) => k.has(x))));
  }
  if (typeof document !== "undefined") document.addEventListener("dspkb:highlight", (e) => { if (e.detail && e.detail.source !== "dg") hlApply(e.detail.keys); });

  const api = { FIR_EDGES, DESIGNS, firDG, systolic, dot };
  if (typeof module !== "undefined" && module.exports) module.exports = api;
  if (typeof window !== "undefined") { window.DG = api; window.DGPane = { html, wire }; }
})();
