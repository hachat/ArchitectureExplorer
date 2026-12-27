"use strict";
/* The bit-level data-flow graph and block diagram of a binary multiplier in the main view: one box per full or half adder. The columns are
   the weights 2^c (most significant left), the rows are the stages; a sum leaves at the bottom right and stays in its column, a carry leaves
   at the bottom left and goes one column to the left. A partial-product bit is written above the input it feeds, so its wire needs no room.
   Which wire is where (level, registers per stage) comes from DotKit.layout, the same netlist as the dot diagram.
   Routing: between two rows lies a channel in which every wire has at most one horizontal piece on a track of its own; a wire that waits for a
   later stage runs straight down in a lane of its column. Inputs, outputs and lanes never share an x, so two wires can only cross.
   window.CellKit = {layout, audit, draw}; no DOM is needed except in draw(). */
(function () {
  const K = () => (typeof window !== "undefined" ? window.DotKit : globalThis.DotKit);
  const ADD = new Set(["fa", "ha", "wire"]), DOTS = new Set(["pp", "sel", "neg", "one"]);
  const SLOT = 56, BOX = 46, BH = 30, CGAP = 12, LEFT = 62, TR = 8, PORT = 17, OUT = 8.5;
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  const NAME = { fa: "full adder", ha: "half adder", wire: "idle adder" }, TXT = { fa: "FA", ha: "HA", wire: "–" };

  /** Positions of all cells, ports, wires and registers. block: room for the gate symbols of the block diagram. */
  function layout(g, block = false) {
    const LANE = g.edges.some((e) => e.delay) ? 19 : 15, D = K().layout(g), N = new Map(g.nodes.map((n) => [n.id, n])), end = D.last + 1, copyOf = (id) => +N.get(id).copy || 0;
    const cells = new Map(), rows = Array.from({ length: D.copies }, () => Array.from({ length: end + 1 }, () => new Map()));
    // level of an adder = the q of the wires that enter it (or the p of those that leave it)
    const lv = new Map(); for (const w of D.wires) { if (ADD.has(N.get(w.to).op)) lv.set(w.to, w.q); if (ADD.has(N.get(w.from).op) && !lv.has(w.from)) lv.set(w.from, w.p); }
    for (const n of g.nodes) if (ADD.has(n.op)) { const c = { id: n.id, op: n.op, col: n.col, copy: copyOf(n.id), row: lv.get(n.id) ?? Math.max(1, n.stage || 1), ins: [], outs: [] };
      cells.set(n.id, c); const R = rows[c.copy][c.row]; if (!R.has(c.col)) R.set(c.col, []); R.get(c.col).push(c); }
    const wires = D.wires.map((w) => ({ ...w, tag: DOTS.has(w.op) || copyOf(w.from) !== w.cp, toCpa: w.q === end }));
    for (const w of wires) { if (cells.has(w.to)) cells.get(w.to).ins.push(w); if (!w.tag) cells.get(w.from).outs.push(w); }
    // lanes: rows in which a wire needs a vertical of its own; two wires share a lane only with a free row in between
    const lanes = Array.from({ length: D.top }, () => 1), slots = Array.from({ length: D.top }, () => 1);
    for (let c = 0; c < D.copies; c++) {
      rows[c].forEach((R) => R.forEach((l, col) => { slots[col] = Math.max(slots[col], l.length); }));
      const by = new Map(); for (const w of wires) if (w.cp === c) { const a = w.tag ? w.q : w.p + 1, b = w.toCpa ? end : w.q - 1; if (a <= b) { w.a = a; w.b = b; if (!by.has(w.col)) by.set(w.col, []); by.get(w.col).push(w); } }
      by.forEach((l, col) => { const free = [];   // the longest-waiting wires get the outer lanes
        for (const w of l.sort((x, y) => x.a - y.a || y.b - x.b)) { let i = free.findIndex((b) => b + 1 < w.a); if (i < 0) i = free.length; free[i] = w.b; w.lane = i; }
        lanes[col] = Math.max(lanes[col], free.length); });
    }
    const x0 = []; let x = LEFT; for (let col = D.top - 1; col >= 0; col--) { x0[col] = x; const used = rows.some((r) => r.some((R) => R.has(col))); x += lanes[col] * LANE + (used ? slots[col] * SLOT : 0) + CGAP; }
    const W = x + 10, laneX = (w) => x0[w.col] + w.lane * LANE + LANE / 2, slotX = (col, i) => x0[col] + lanes[col] * LANE + i * SLOT + SLOT / 2;
    const anyD = wires.some((w) => w.delay), TAG = 26 + (block ? 13 : 0), REG = anyD ? 28 : 0, bands = []; let y = 26;
    for (let c = 0; c < D.copies; c++) {
      const band = { copy: c, y, rows: [], head: D.copies > 1 ? `copy ${c + 1} of ${D.copies}` : "" }; if (D.copies > 1) y += 20;
      const mine = wires.filter((w) => w.cp === c), src = (w) => (w.lane !== undefined && w.a <= w.q - 1 && !w.tag ? laneX(w) : cells.get(w.from).x + (w.out === "c" ? -OUT : OUT));
      for (let r = rows[c][0].size ? 0 : 1; r <= end; r++) {   // row 0 only during a replay: an idle adder that has no input yet
        const R = rows[c][r];
        // cells of this row: each takes the free slot nearest to where its inputs come from
        for (const [col, l] of R) { const w8 = (q) => { const s = q.ins.filter((w) => !w.tag).map(src); return s.length ? s.reduce((a, b) => a + b, 0) / s.length : slotX(col, slots[col] - 1) + 1e-3 * (q.ins[0] ? q.ins[0].row || 0 : 0); };
          const L = l.map((q) => [w8(q), q]).sort((a, b) => a[0] - b[0] || (a[1].id < b[1].id ? -1 : 1)); let from = 0;
          L.forEach(([m, q], i) => { let best = from; const last = slots[col] - (L.length - i); for (let s = from; s <= last; s++) if (Math.abs(slotX(col, s) - m) < Math.abs(slotX(col, best) - m)) best = s; q.x = slotX(col, best); from = best + 1; }); }
        // pieces in the channel above this row
        const ch = [];
        for (const w of mine) { if (w.p >= r || w.q < r || w.tag) continue;
          const xs = r === w.p + 1 ? cells.get(w.from).x + (w.out === "c" ? -OUT : OUT) : laneX(w); ch.push({ w, xs }); }
        for (const [, l] of R) for (const q of l) { const px = q.ins.length >= 3 ? [-PORT, 0, PORT] : q.ins.length === 2 ? [-PORT, PORT] : [0];
          q.ins.slice().sort((a, b) => (a.tag ? 1e9 + (a.port || 0) : src(a)) - (b.tag ? 1e9 + (b.port || 0) : src(b))).forEach((w, i) => { w.px = q.x + px[i]; }); }
        for (const e of ch) e.xt = e.w.q === r && !e.w.toCpa ? e.w.px : laneX(e.w);
        const ends = []; for (const e of ch.filter((e) => e.xs !== e.xt).sort((a, b) => Math.min(a.xs, a.xt) - Math.min(b.xs, b.xt))) {   // left-edge algorithm
          const l = Math.min(e.xs, e.xt), h = Math.max(e.xs, e.xt); let t = ends.findIndex((v) => v + 5 < l); if (t < 0) t = ends.length; ends[t] = h; e.t = t; }
        const tags = mine.some((w) => w.tag && w.q === r), regs = mine.some((w) => (w.tag ? w.q === r && w.delay : w.p <= r - 1 && r - 1 < w.q && w.regs[r - 1]));
        const yTop = y, yReg = yTop + 12, yTr = yTop + (regs ? 26 : 8), yTag = yTr + ends.length * TR + 4, yRow = yTag + (tags ? TAG : 4) + (regs && tags ? REG : 0) + 6;
        for (const e of ch) { const w = e.w; w.pts = w.pts || []; w.pts.push(...(r === w.p + 1 ? [[e.xs, yTop]] : []), ...(e.t !== undefined ? [[e.xs, yTr + e.t * TR], [e.xt, yTr + e.t * TR]] : []), [e.xt, yRow]);
          if (w.q > r) w.pts.push([e.xt, yRow + BH]);
          if (w.regs[r - 1]) (w.box = w.box || []).push({ x: e.xs, y: yReg, n: w.regs[r - 1] }); }
        for (const w of mine) if (w.tag && w.q === r) { if (w.toCpa) w.px = laneX(w); w.ty = yTag; w.pts = [[w.px, yTag + TAG - 2], [w.px, yRow]]; if (w.delay) w.box = [{ x: w.px, y: yRow - 20, n: w.delay }]; }
        for (const [, l] of R) for (const q of l) q.y = yRow;
        band.rows.push({ r, y: yRow, any: R.size > 0 }); y = yRow + BH;
      }
      const f = D.finals.find((q) => q.copy === c), xs = mine.filter((w) => w.toCpa).map((w) => w.px ?? laneX(w));
      band.cpa = { id: f.id, out: f.out, adder: f.adder, width: f.width, delay: f.delay, y: band.rows[band.rows.length - 1].y, x0: Math.min(...xs, x0[D.top - 1] + LANE / 2) - 12, x1: Math.max(...xs, x0[0] + LANE / 2) + 12, py: y + (f.delay ? 40 : 24) };
      band.colX = Array.from({ length: D.top }, (_, col) => { const v = mine.filter((w) => w.toCpa && w.col === col).map((w) => w.px ?? laneX(w)); return v.length ? v.reduce((a, b) => a + b, 0) / v.length : x0[col] + LANE / 2; });
      y = band.cpa.py + 26; bands.push(band);
    }
    return { D, cells: [...cells.values()], wires, bands, x0, W, H: y, TAG, REG, headX: Array.from({ length: D.top }, (_, col) => x0[col] + ((col ? x0[col - 1] : W - 10) - CGAP - x0[col]) / 2) };
  }

  /** Is every cell, wire and register of the graph drawn exactly once, on its own port, without two wires on top of each other? */
  function audit(g, L) {
    const bad = [], segs = [];
    const want = g.edges.filter((e) => { const t = g.nodes.find((n) => n.id === e.to); return ADD.has(t.op) || t.op === "cpa"; });
    if (want.length !== L.wires.length) bad.push(`${L.wires.length} wires drawn, ${want.length} in the graph`);
    if (L.cells.length !== g.nodes.filter((n) => ADD.has(n.op)).length) bad.push("not every adder is drawn");
    const at = new Set();
    for (const c of L.cells) { const k = c.x + "," + c.y; if (at.has(k)) bad.push(`${c.id} lies on another adder`); at.add(k);
      const px = new Set(c.ins.map((w) => w.px)); if (px.size !== c.ins.length) bad.push(`${c.id}: two wires on one input`); }
    const cell = new Map(L.cells.map((c) => [c.id, c]));
    for (const w of L.wires) {
      if (!w.pts) { bad.push(`${w.key} is not drawn`); continue; }
      if ((w.box || []).reduce((a, b) => a + b.n, 0) !== w.delay) bad.push(`${w.key}: ${w.delay} registers, drawn ${(w.box || []).reduce((a, b) => a + b.n, 0)}`);
      const [ex, ey] = w.pts[w.pts.length - 1], t = cell.get(w.to); if (t && (Math.abs(ex - t.x) > PORT || ey !== t.y)) bad.push(`${w.key} does not end at ${w.to}`);
      for (let i = 0; i + 1 < w.pts.length; i++) { const [[a, b], [c, d]] = [w.pts[i], w.pts[i + 1]]; if (a !== c && b !== d) bad.push(`${w.key} has a slanted piece`); segs.push({ w, v: a === c, at: a === c ? a : b, lo: a === c ? Math.min(b, d) : Math.min(a, c), hi: a === c ? Math.max(b, d) : Math.max(a, c) }); }
    }
    const lines = new Map(); for (const s of segs) { const k = (s.v ? "v" : "h") + s.at; if (!lines.has(k)) lines.set(k, []); lines.get(k).push(s); }
    for (const l of lines.values()) { l.sort((a, b) => a.lo - b.lo); for (let i = 0; i + 1 < l.length; i++) for (let j = i + 1; j < l.length && l[j].lo < l[i].hi - 0.01; j++) if (l[i].w !== l[j].w) bad.push(`${l[i].w.key} and ${l[j].w.key} lie on each other`); }
    for (const c of L.cells) for (const s of segs) if (s.v && s.at > c.x - BOX / 2 - 2 && s.at < c.x + BOX / 2 + 2 && s.lo < c.y + BH - 0.01 && s.hi > c.y + 0.01) bad.push(`${s.w.key} runs through ${c.id}`);
    return bad;
  }

  const sub = (t, i) => `${t}<tspan font-size="7.5" dy="2">${i}</tspan>`;
  /** The two lines written above an input: what the bit is. */
  function tagText(g, n, w) {
    if (n.op === "pp") return [sub("a", n.i), sub("b", n.j)];
    if (n.op === "sel") return [sub("d", n.i), sub("a", n.j)];
    if (n.op === "neg") return [sub("d", n.i), "&lt;0"];
    if (n.op === "one") return ["", "1"];
    return [`<tspan font-size="8">#${(+n.copy || 0) + 1}</tspan>`, `<tspan font-size="7.5">${esc(n.id.replace(/_\d+$/, "") + w.out)}</tspan>`];   // a wire from another copy of an unfolded design
  }

  /** o: as DotKit.draw, plus mode "dfg" | "block". */
  function draw(wrap, g, o = {}) {
    const block = o.mode === "block", L = layout(g, block), problems = audit(g, L), N = new Map(g.nodes.map((n) => [n.id, n])), kit = K();
    const p = o.cp || [], cp = new Set(p), cpw = new Set(p.slice(1).map((v, i) => p[i] + ">" + v)), RED = "#d0312d";
    let neu = new Set(); if (o.prev && kit.is(o.prev)) { neu = kit.changed(g, o.prev); if (neu.size > 0.5 * L.cells.length) neu = new Set(); }
    const sel = (o.pick && o.pick.sel) || new Set(), moved = o.moved || new Set(), pv = new Map(); if (o.prev) for (const e of o.prev.edges) pv.set(e.from + (e.out ? "." + e.out : "") + ">" + e.to, e.delay || 0);
    const newReg = (w) => o.prev && kit.is(o.prev) && pv.has(w.key + ">" + w.to) && pv.get(w.key + ">" + w.to) !== w.delay;
    const wire = (w) => { const red = cpw.has(w.from + ">" + w.to), n = N.get(w.from), v = o.val ? o.val(w.key) : undefined, on = sel.has(w.key) || moved.has(w.key), c = red ? RED : v === 0 ? "#9a9a9a" : "#222";
      const bx = (w.box || []).map((b) => (block ? `<rect x="${b.x - 7.5}" y="${b.y - 8}" width="15" height="16" fill="${newReg(w) ? "#dff3df" : "#fff"}" stroke="${newReg(w) ? "#2e8b3d" : "#111"}"/><text x="${b.x}" y="${b.y + 3.5}" font-size="10" text-anchor="middle">${b.n > 1 ? b.n : ""}D</text>`
        : `<text x="${b.x + 3}" y="${b.y + 4}" font-size="11" font-weight="700" fill="${newReg(w) ? "#2e8b3d" : "#1f6fb2"}">${b.n > 1 ? b.n : ""}D</text>`)).join("");
      let tag = "";
      if (w.tag) { const [a, b] = tagText(g, n, w), x = w.px, y = w.ty, col = red ? RED : n.op === "pp" ? "#222" : "#7a3e9d";
        tag = `<g fill="${col}" font-size="10.5" text-anchor="middle" font-style="italic"><text x="${x}" y="${y + 8}">${a}</text><text x="${x}" y="${y + 19}">${b}</text></g>${n.inv ? `<line x1="${x - 7}" x2="${x + 7}" y1="${y - 1}" y2="${y - 1}" stroke="${col}"/>` : ""}
          ${block && (n.op === "pp" || n.op === "sel") ? `<path d="${n.op === "pp" ? `M${x - 5} ${y + 25}h10v4a5 5 0 0 1 -10 0z` : `M${x - 7} ${y + 25}h14l-3 9h-8z`}" fill="#fff" stroke="${col}"/>` : ""}`; }
      const s = w.pts[0], val = v === undefined ? "" : w.tag ? `<text x="${w.px + 4}" y="${w.pts[1][1] - 2}" font-size="9" font-weight="700" fill="#1a7f37">${v}</text>` : `<text x="${s[0] + (w.out === "c" ? -1 : 1) * ((w.box || []).some((b) => b.y < s[1] + 20) ? 10 : 3)}" y="${s[1] + 9}" font-size="9" font-weight="700" fill="#1a7f37" text-anchor="${w.out === "c" ? "end" : "start"}">${v}</text>`;
      const d = "M" + w.pts.map((q) => q.join(" ")).join("L");
      return `<g class="ck-w${on ? " on" : ""}" data-w="${esc(w.key)}" data-from="${esc(w.from)}" data-to="${esc(w.to)}"><title>${esc(`${w.tag ? kit.said(g, w.key) : `${w.out === "c" ? "carry" : "sum"} of ${w.from}`}, worth 2${kit.sup(w.col)}, to ${w.toCpa ? "the final adder" : w.to}${w.delay ? `, ${w.delay} register${w.delay > 1 ? "s" : ""}` : ""}${v !== undefined ? `; now ${v}` : ""}`)}</title>
        <path d="${d}" fill="none" stroke="transparent" stroke-width="7"/><path class="ck-l" d="${d}" fill="none" stroke="${on ? "#e07b00" : c}" stroke-width="${on ? 3 : red ? 2.4 : 1.1}"/>${bx}${tag}${val}</g>`; };
    const T = { fa: 2, ha: 1, wire: 0 };
    const cell = (q) => { const red = cp.has(q.id), nw = neu.has(q.id), st = red ? RED : nw ? "#2e8b3d" : "#333", fill = nw ? "#dff3df" : q.op === "ha" ? "#fff7ea" : q.op === "wire" ? "#f6f6f6" : "#f3f7fc", x = q.x, y = q.y, fast = q.op === "fa" ? q.ins.find((w) => w.port === 2) : null;
      return `<g class="ck-c" data-a="${esc(q.id)}"><title>${esc(`${NAME[q.op]} ${q.id}, column 2${kit.sup(q.col)}, stage ${q.row}`)}</title>
        ${block ? `<rect x="${x - BOX / 2}" y="${y}" width="${BOX}" height="${BH}" fill="${fill}" stroke="${st}" stroke-width="${red ? 2.4 : 1.3}"${q.op === "wire" ? ' stroke-dasharray="3 2"' : ""}/>`
          : `<ellipse cx="${x}" cy="${y + BH / 2}" rx="${BOX / 2 + 2}" ry="${BH / 2}" fill="${fill}" stroke="${st}" stroke-width="${red ? 2.4 : 1.3}"${q.op === "wire" ? ' stroke-dasharray="3 2"' : ""}/>${[...q.ins.map((w) => [w.px, 0]), ...q.outs.map((w) => [x + (w.out === "c" ? -OUT : OUT), 1])].map(([a, low]) => { const h = BH / 2 * (1 - Math.sqrt(Math.max(0, 1 - ((a - x) / (BOX / 2 + 2)) ** 2))); return h > 0.4 ? `<path d="M${a} ${low ? y + BH - h : y}v${h}" stroke="#222" stroke-width="1.1"/>` : ""; }).join("")}`}
        <text x="${x}" y="${y + BH / 2 + 4}" font-size="12" text-anchor="middle" fill="#111">${TXT[q.op]}${block ? "" : `<tspan font-size="8.5" fill="#666"> (${T[q.op]})</tspan>`}</text>
        ${block ? `${q.outs.map((w) => `<text x="${x + (w.out === "c" ? -OUT : OUT)}" y="${y + BH - 2}" font-size="7" text-anchor="middle" fill="#777">${w.out}</text>`).join("")}` : ""}${fast ? `<circle cx="${fast.px}" cy="${y + (block ? 3 : 6)}" r="1.8" fill="#1f6fb2"><title>fast input: only one XOR gate from here to the sum</title></circle>` : ""}</g>`; };
    const band = (b) => { const f = b.cpa, red = cp.has(f.id);
      return `${b.head ? `<text x="8" y="${b.y + 10}" font-size="12.5" font-weight="700">${b.head}</text>` : ""}
        ${b.rows.slice(0, -1).filter((r) => r.any).map((r) => `<text x="8" y="${r.y + BH / 2 + 4}" font-size="11.5" fill="#666">stage ${r.r}</text>`).join("")}
        <g class="ck-cpa" data-a="${esc(f.id)}"><title>carry-propagate adder: adds the last two rows</title><rect x="${f.x0}" y="${f.y}" width="${f.x1 - f.x0}" height="${BH}" rx="${block ? 0 : 15}" fill="#f3f1ea" stroke="${red ? RED : "#333"}" stroke-width="${red ? 2.4 : 1.3}"/>
        <text x="${(f.x0 + f.x1) / 2}" y="${f.y + 19}" font-size="12.5" text-anchor="middle">final adder: ${f.width} bits, ${f.adder === "ripple" ? "ripple-carry" : "fast"}</text></g>
        ${b.colX.map((x, c) => { const v = o.out ? o.out(f.out, c) : undefined, d = f.delay; return `<path d="M${x} ${f.y + BH}V${f.py - 11}" stroke="#222" stroke-width="1.1"/>${d ? `<rect x="${x - 8}" y="${f.y + BH + 6}" width="16" height="15" fill="#fff" stroke="#111"/><text x="${x}" y="${f.y + BH + 17}" font-size="9.5" text-anchor="middle">${d > 1 ? d : ""}D</text>` : ""}
          <text x="${x}" y="${f.py + 1}" font-size="12" font-style="italic" text-anchor="middle">${sub("p", c)}</text>${v === undefined ? "" : `<text x="${x}" y="${f.py + 14}" font-size="11" font-weight="700" fill="#1a7f37" text-anchor="middle">${v}</text>`}`; }).join("")}`; };
    const head = L.headX.map((x, c) => `<text x="${x}" y="14" font-size="11" text-anchor="middle" fill="#777">2<tspan dy="-4" font-size="8">${c}</tspan></text>`).join("");
    const has = (op) => L.wires.some((w) => w.op === op), key = [has("pp") ? "<i>a</i>₃ over <i>b</i>₂ = the AND gate <i>a</i>₃·<i>b</i>₂ (a line above: inverted)" : "", has("sel") ? "<i>d</i>₂ over <i>a</i>₃ = bit 3 of the Booth row <i>d</i>₂·<i>a</i>" : "", "blue dot = fast input of a full adder", block ? "" : "(2) = delay in XOR gates", L.wires.some((w) => w.tag && !DOTS.has(w.op)) ? "#2 over A1c = the carry of adder A1 in copy 2" : "", L.D.inputRegs ? "registers also at the inputs a, b" : ""].filter(Boolean);
    const order = [...L.wires].sort((a, b) => cpw.has(a.from + ">" + a.to) - cpw.has(b.from + ">" + b.to));
    wrap.innerHTML = `<div class="sfg-wrap"><svg class="gv-svg cellk" viewBox="0 0 ${L.W} ${L.H}" preserveAspectRatio="xMidYMin meet" font-family="Georgia, 'Times New Roman', serif" style="display:block;width:100%;height:${Math.round(Math.min(760, Math.max(240, L.H * Math.min(1.25, (wrap.clientWidth || 800) / L.W) + 6)))}px">
      ${head}${order.map(wire).join("")}${L.cells.map(cell).join("")}${L.bands.map(band).join("")}</svg><p class="muted small" style="padding:0 10px;margin:4px 0">${key.join(" · ")}</p>${o.note ? `<p class="muted small" style="padding:0 10px">${esc(o.note)}</p>` : ""}</div>`;
    const svg = wrap.querySelector("svg.cellk"), view = o.view || {}; svg._audit = { ok: !problems.length, problems };
    if (view.w) svg.setAttribute("viewBox", `${view.x} ${view.y} ${view.w} ${view.h}`);
    if (o.panZoom) o.panZoom(svg, view, "");
    const all = (s) => [...svg.querySelectorAll(s)], clear = () => all(".hl").forEach((e) => e.classList.remove("hl"));
    svg.onmouseover = (ev) => { const w = ev.target.closest(".ck-w"), a = ev.target.closest(".ck-c, .ck-cpa"); clear(); if (w) w.classList.add("hl"); if (a) all(".ck-w").forEach((e) => { if (e.dataset.from === a.dataset.a || e.dataset.to === a.dataset.a) e.classList.add("hl"); }); };
    svg.onmouseleave = clear;
  }

  const api = { layout, audit, draw };
  if (typeof window !== "undefined") window.CellKit = api; else globalThis.CellKit = api;
})();
