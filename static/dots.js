"use strict";
/* Dot diagrams of binary multipliers (Parhi App. E.3, Fig. E.5-E.7). The graph comes from app/multiplier.py; this file lays it out,
   draws it, simulates it bit by bit and replays the wire exchanges that turn one adder tree into another. No DOM is needed except in draw().
   A wire is one bit: key "pp1_2" for a dot, "A3.s" / "A3.c" for the sum / carry of adder A3. A wire in column c is worth 2^c. */
(function () {
  const DOTS = new Set(["pp", "sel", "neg", "one"]), ADD = new Set(["fa", "ha", "wire"]);
  const CELL = ["wire", "wire", "ha", "fa"], NAME = { fa: "full adder", ha: "half adder", wire: "idle adder" };
  const DX = 24, DY = 18, R = 6, GAP = 30, LEFT = 132, TOP = 34;
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  const sup = (n) => String(n).replace(/\d/g, (d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]);
  const is = (g) => !!g && (g.nodes || []).some((n) => DOTS.has(n.op) || ADD.has(n.op) || n.op === "cpa");
  const key = (e) => e.from + (e.out ? "." + e.out : "");
  const byId = (g) => new Map(g.nodes.map((n) => [n.id, n]));
  const outBits = (g) => ((g.nodes.find((n) => n.op === "output") || {}).bits) || 0;

  /** Cells in topological order, registers ignored (the trees have no feedback). */
  function order(g) {
    const need = new Map(g.nodes.map((n) => [n.id, 0])), to = new Map(g.nodes.map((n) => [n.id, []]));
    for (const e of g.edges) { need.set(e.to, need.get(e.to) + 1); to.get(e.from).push(e.to); }
    const out = [...need.keys()].filter((v) => !need.get(v));
    for (let i = 0; i < out.length; i++) for (const w of to.get(out[i])) { need.set(w, need.get(w) - 1); if (!need.get(w)) out.push(w); }
    if (out.length !== g.nodes.length) throw new Error("the adders form a loop");
    return out;
  }

  /** Where every wire, adder and register goes: block 0 holds the partial products, block s the wires left after stage s. */
  function layout(g) {
    const N = byId(g), ord = order(g), into = new Map(g.nodes.map((n) => [n.id, []])), lv = new Map(), late = new Map();
    for (const e of g.edges) into.get(e.to).push(e);
    let last = 0;
    for (const v of ord) {
      const op = N.get(v).op, up = Math.max(-1, ...into.get(v).map((e) => lv.get(e.from)));
      lv.set(v, op === "input" ? -1 : DOTS.has(op) ? 0 : Math.max(up + 1, N.get(v).stage || 0));
      late.set(v, Math.max(0, ...into.get(v).map((e) => late.get(e.from) + (e.delay || 0))));
      if (ADD.has(op)) last = Math.max(last, lv.get(v));
    }
    for (const n of g.nodes) if (n.op === "cpa") lv.set(n.id, last + 1);
    const copies = 1 + Math.max(0, ...g.nodes.map((n) => +n.copy || 0)), top = outBits(g);
    const wires = [];
    for (const e of g.edges) { const a = N.get(e.from), b = N.get(e.to);
      if (!(ADD.has(b.op) || b.op === "cpa")) continue;
      wires.push({ key: key(e), from: e.from, to: e.to, port: e.port, col: e.col ?? b.col, delay: e.delay || 0, p: lv.get(e.from), q: lv.get(e.to), op: a.op, out: e.out || "", inv: !!a.inv, row: a.row, cp: +b.copy || 0, regs: {} }); }
    // registers of a wire: each one in the first block whose next stage already works on the later sample
    const need = (c, l) => Math.min(...g.nodes.filter((n) => (+n.copy || 0) === c && lv.get(n.id) === l && (ADD.has(n.op) || n.op === "cpa")).map((n) => late.get(n.id)));
    const T = Array.from({ length: copies }, (_, c) => Array.from({ length: last + 2 }, (_, l) => (l ? need(c, l) : 0)));
    for (const w of wires) for (let k = 1; k <= w.delay; k++) { let b = w.p; while (b < w.q - 1 && T[w.cp][b + 1] < late.get(w.from) + k) b++; w.regs[b] = (w.regs[b] || 0) + 1; }
    const X = (c) => LEFT + (top - 1 - c) * DX + DX / 2;
    const dots = [], ovals = [], blocks = [], heads = [], finals = []; let y = TOP;
    for (let c = 0; c < copies; c++) {
      if (copies > 1) { heads.push({ y: y + 4, text: `copy ${c + 1} of ${copies}: samples ${copies}k${c ? " + " + c : ""}` }); y += 22; }
      const mine = wires.filter((w) => w.cp === c); let pos = new Map();
      for (let s = 0; s <= last; s++) {
        const here = mine.filter((w) => w.p <= s && s < w.q), cols = new Map(); let high = 0;
        for (const w of here) { if (!cols.has(w.col)) cols.set(w.col, []); cols.get(w.col).push(w); }
        const now = new Map();
        for (const [col, ws] of cols) {
          const groups = new Map();
          for (const w of ws) { const k = w.q === s + 1 && ADD.has(N.get(w.to).op) ? w.to : "=" + w.key; if (!groups.has(k)) groups.set(k, []); groups.get(k).push(w); }
          const at = (w) => (pos.has(w.key) ? pos.get(w.key) : pos.has(w.from) ? pos.get(w.from) + (w.out === "c" ? 0.4 : 0) : w.row ?? 99);
          const gs = [...groups].map(([k, l]) => ({ k, l: l.sort((a, b) => (a.port ?? 0) - (b.port ?? 0)), m: l.reduce((a, w) => a + at(w), 0) / l.length })).sort((a, b) => a.m - b.m || (a.k < b.k ? -1 : 1));
          let r = 0;
          for (const { k, l } of gs) { const r0 = r;
            for (const w of l) { dots.push({ w, block: s, copy: c, col, row: r, x: X(col), y: y + r * DY }); now.set(w.key, r); r++; }
            if (k[0] !== "=") { now.set(k, (r0 + r - 1) / 2); ovals.push({ id: k, op: N.get(k).op, block: s, copy: c, col, x: X(col), y0: y + r0 * DY, y1: y + (r - 1) * DY }); } }
          high = Math.max(high, r);
        }
        // an adder without any used input (all zeros) still shows, as an empty mark
        const reg = here.filter((w) => w.op !== "one"), full = reg.length > 0 && reg.every((w) => w.regs[s]);
        blocks.push({ copy: c, s, y, high, regs: full, some: !full && here.some((w) => w.regs[s]) });
        pos = now; y += Math.max(high, 1) * DY + GAP;
      }
      const cpa = g.nodes.find((n) => n.op === "cpa" && (+n.copy || 0) === c), two = new Map();
      for (const w of mine) if (w.q === last + 1) two.set(w.col, (two.get(w.col) || 0) + 1);
      const cs = [...two].filter(([, k]) => k > 1).map(([k]) => k), p = g.nodes.find((n) => n.op === "output" && (+n.copy || 0) === c);
      const oe = g.edges.find((e) => e.to === p.id), od = oe ? oe.delay || 0 : 0;
      finals.push({ copy: c, y, id: cpa.id, out: p.id, adder: cpa.adder, width: cpa.width, x0: cs.length ? X(Math.max(...cs)) - DX / 2 : 0, x1: cs.length ? X(Math.min(...cs)) + DX / 2 : 0, delay: od, py: y + 46 });
      y += 46 + 34;
    }
    const ind = g.edges.filter((e) => N.get(e.from).op === "input" && e.delay).length;
    return { N: top / 2, top, last, copies, wires, dots, ovals, blocks, heads, finals, X, w: LEFT + top * DX + 16, h: y, inputRegs: ind, adders: g.nodes.filter((n) => ADD.has(n.op)) };
  }

  /** Does the picture say exactly what the graph says? Returns a list of problems (empty: fine). */
  function audit(g, L = layout(g)) {
    const bad = [], at = new Map(), seen = new Map();
    for (const d of L.dots) {
      const k = d.x + "," + d.y; if (at.has(k)) bad.push(`${d.w.key} lies on ${at.get(k).w.key}`); at.set(k, d);
      seen.set(d.w.key + ">" + d.copy, (seen.get(d.w.key + ">" + d.copy) || 0) + 1);
      if (d.col !== d.w.col || d.x !== L.X(d.w.col)) bad.push(`${d.w.key} is drawn in the wrong column`);
      if (d.x < LEFT || d.x > L.w || d.y < 0 || d.y > L.h) bad.push(`${d.w.key} lies outside the drawing`);
    }
    for (const w of L.wires) {
      if ((seen.get(w.key + ">" + w.cp) || 0) !== w.q - w.p) bad.push(`${w.key} is drawn ${seen.get(w.key + ">" + w.cp) || 0} times, not ${w.q - w.p}`);
      if (Object.values(w.regs).reduce((a, b) => a + b, 0) !== w.delay) bad.push(`${w.key} shows the wrong number of registers`);
    }
    for (const n of L.adders) {
      const o = L.ovals.filter((x) => x.id === n.id), ins = g.edges.filter((e) => e.to === n.id).map(key).sort();
      if (!ins.length) continue;
      if (o.length !== 1) { bad.push(`${n.id} is drawn ${o.length} times`); continue; }
      const inside = L.dots.filter((d) => d.copy === o[0].copy && d.block === o[0].block && d.x === o[0].x && d.y >= o[0].y0 && d.y <= o[0].y1).map((d) => d.w.key).sort();
      if (inside.join() !== ins.join()) bad.push(`${n.id} encloses ${inside} instead of ${ins}`);
      if (CELL[ins.length] !== n.op) bad.push(`${n.id} has ${ins.length} inputs but is drawn as a ${NAME[n.op]}`);
      const w = L.wires.find((x) => x.to === n.id); if (w && w.col !== n.col) bad.push(`${n.id} adds wires of another column`);
    }
    return bad;
  }

  // ---------------------------------------------------------------- simulation: one BigInt per wire, bit t = clock t (as multiplier.py simulate)
  function cellBit(n, a, b, full, N, signed) {
    const A = (i) => (i < 0 ? 0n : signed || i < N ? a[Math.min(i, N - 1)] : 0n), B = (i) => (i >= 0 && i < N ? b[i] : 0n), not = (x) => full ^ x;
    let v;
    if (n.op === "one") return full;
    if (n.op === "pp") v = A(n.i) & B(n.j);
    else { const h = B(2 * n.i + 1), m = B(2 * n.i), l = B(2 * n.i - 1), neg = h & not(m & l);
      v = n.op === "neg" ? neg : (((m ^ l) & A(n.j)) | (((h & not(m) & not(l)) | (not(h) & m & l)) & A(n.j - 1))) ^ neg; }
    return n.inv ? not(v) : v;
  }
  function sumColumns(cols, top) {
    const out = []; let carry = [];
    for (let c = 0; c < top; c++) { const q = [...(cols.get(c) || []), ...carry], nx = [];
      while (q.length > 1) { const x = q.pop(), y = q.pop(), z = q.length ? q.pop() : 0n; q.push(x ^ y ^ z); nx.push((x & y) | (x & z) | (y & z)); }
      out.push(q.length ? q[0] : 0n); carry = nx; }
    return out;
  }
  /** Run the graph on a(t), b(t) (numbers; samples go to the copies in turn). comb: leave the registers out.
   *  Returns y (the products as numbers below 2^2N) and val(wire key or product bit "p.<c>", clock, copy) = 0 | 1. */
  function simulate(g, a, b, comb = false) {
    const m = g.mult || {}, N = m.N || outBits(g) / 2, signed = !!m.signed, top = 2 * N, cells = byId(g);
    const copies = 1 + Math.max(0, ...g.nodes.map((n) => +n.copy || 0)), T = Math.floor(a.length / copies), full = (1n << BigInt(T)) - 1n;
    const late = (x, d) => (comb || !d ? x : (x << BigInt(d)) & full), into = new Map(g.nodes.map((n) => [n.id, []]));
    for (const e of g.edges) into.get(e.to).push(e);
    const words = new Map(), val = new Map(), mask = 2 ** N;
    for (const v of order(g)) {
      const n = cells.get(v), op = n.op, es = into.get(v);
      if (op === "input") { const xs = n.operand === "a" ? a : b, q = +n.copy || 0;
        words.set(v, Array.from({ length: N }, (_, i) => { let w = 0n; for (let t = 0; t < T; t++) if (Math.floor((((xs[t * copies + q] % mask) + mask) % mask) / 2 ** i) % 2) w |= 1n << BigInt(t); return w; }));
      } else if (DOTS.has(op)) { const src = {}; for (const e of es) src[cells.get(e.from).operand] = words.get(e.from).map((x) => late(x, e.delay));
        const zero = Array(N).fill(0n); val.set(v, cellBit(n, src.a || zero, src.b || zero, full, N, signed));
      } else if (ADD.has(op)) { const [x, y, z] = [...es.map((e) => late(val.get(key(e)), e.delay)), 0n, 0n, 0n];
        val.set(v + ".s", x ^ y ^ z); val.set(v + ".c", (x & y) | (x & z) | (y & z));
      } else if (op === "cpa") { const cols = new Map(); for (const e of es) { if (!cols.has(e.col)) cols.set(e.col, []); cols.get(e.col).push(late(val.get(key(e)), e.delay)); }
        words.set(v, sumColumns(cols, top));
      } else if (op === "output") words.set(v, words.get(es[0].from).map((x) => late(x, es[0].delay)));
    }
    const y = Array(T * copies).fill(0);
    for (const n of g.nodes) if (n.op === "output") words.get(n.id).forEach((w, c) => { for (let t = 0; t < T; t++) if ((w >> BigInt(t)) & 1n) y[t * copies + (+n.copy || 0)] += 2 ** c; });
    const bit = (w, t) => (w === undefined ? undefined : Number((w >> BigInt(t)) & 1n));
    return { y, copies, T, val: (k, t) => bit(val.get(k), t), out: (id, c, t) => bit(words.get(id)[c], t) };
  }
  const word = (v, N, signed) => { const m = 2 ** N, u = ((v % m) + m) % m; return signed && u >= m / 2 ? u - m : u; };
  /** a·b as the 2N-bit pattern a multiplier puts out. */
  const product = (a, b, N, signed) => { const m = 2 ** (2 * N), p = word(a, N, signed) * word(b, N, signed); return ((p % m) + m) % m; };
  /** The fixed test sequence: the pair to look at first, then corner cases and pseudo-random pairs. */
  function pairs(N, a0, b0, count = 200) {
    const m = 2 ** N, c = [0, 1, m - 1, m / 2, m / 2 - 1], a = [a0], b = [b0]; let r = 12345;
    const rnd = () => ((r = (r * 1103515245 + 12345) % 2147483648) >> 8) % m;
    for (const x of c) for (const y of c) { a.push(x); b.push(y); }
    while (a.length < count) { a.push(rnd()); b.push(rnd()); }
    return { a, b };
  }
  /** {ok, latency (samples), y, …}: is every product right, some samples late? */
  function check(g, a0 = 0, b0 = 0) {
    const m = g.mult, P = pairs(m.N, a0, b0, 204), S = simulate(g, P.a, P.b), want = P.a.map((x, i) => product(x, P.b[i], m.N, m.signed));
    let latency = null;
    for (let d = 0; d < 60 && latency === null; d++) if (S.y.slice(d).every((v, i) => v === want[i])) latency = d;
    return { ok: latency !== null, latency, pairs: S.y.length - (latency || 0), a: P.a, b: P.b, want, ...S };
  }
  /** The radix-4 Booth digits of b: [{i, bits, digit}], Σ digit·4^i = b (one more digit 0 or 1 when unsigned). */
  function digits(b, N, signed) {
    const u = word(b, N, false), at = (i) => (i < 0 || i >= N ? 0 : Math.floor(u / 2 ** i) % 2), out = [];
    for (let i = 0; i < N / 2; i++) out.push({ i, bits: `${at(2 * i + 1)}${at(2 * i)}${at(2 * i - 1)}`, digit: at(2 * i) + at(2 * i - 1) - 2 * at(2 * i + 1) });
    if (!signed) out.push({ i: N / 2, bits: `00${at(N - 1)}`, digit: at(N - 1) });
    return out;
  }
  /** The weighted total of every block for one pair a, b: it is the same number in each (Mul.conserve). */
  function totals(g, a, b, L = layout(g)) {
    const S = simulate(g, Array(L.copies).fill(a), Array(L.copies).fill(b), true), m = 2 ** L.top;
    return L.blocks.filter((x) => !x.copy).map((x) => { const n = Array(L.top).fill(0), ones = Array(L.top).fill(0);
      for (const d of L.dots) if (!d.copy && d.block === x.s) { n[d.col]++; ones[d.col] += S.val(d.w.key, 0); }
      const sum = ones.reduce((t, k, c) => t + k * 2 ** c, 0); return { s: x.s, n, ones, sum, total: sum % m }; });
  }

  // ---------------------------------------------------------------- replaying a conversion (moves of POST /api/multiplier/convert)
  function fix(g) {
    const n = new Map(); for (const e of g.edges) n.set(e.to, (n.get(e.to) || 0) + 1);
    const op = new Map();
    g.nodes = g.nodes.map((x) => { if (!ADD.has(x.op)) return x; const o = CELL[n.get(x.id) || 0]; op.set(x.id, o); return o === x.op ? x : { ...x, op: o, time: o === "wire" ? 0 : 1 }; });
    g.edges = g.edges.map((e) => { if (!op.has(e.to)) return e; const w = op.get(e.to) === "fa" && e.port < 2; if (!!e.wait === w) return e; const { wait, ...r } = e; return w ? { ...r, wait: 1 } : r; });
    const cols = {}; for (const e of g.edges) if (e.to === "cpa") cols[e.col] = (cols[e.col] || 0) + 1;
    const two = Object.keys(cols).filter((c) => cols[c] > 1).map(Number), width = two.length ? Math.max(...two) - Math.min(...two) + 1 : 0;
    g.nodes = g.nodes.map((x) => (x.op === "cpa" && x.width !== width ? { ...x, width } : x));
    return g;
  }
  /** One move applied to a graph; the graph given stays as it was. */
  function step(g, mv) {
    const top = outBits(g); let nodes = g.nodes, edges = g.edges;
    const toCpa = (from, out, col) => (col < top ? [{ from, out, to: "cpa", port: edges.filter((e) => e.to === "cpa" && e.col === col).length, col, delay: 0 }] : []);
    if (mv.rule === "Z+") {
      nodes = [...nodes, { id: mv.adder, op: "wire", col: mv.col, time: 0 }];
      if (mv.wire) { const k = mv.wire.filter(Boolean).join("."); edges = edges.map((e) => { if (key(e) !== k) return e; const { col, ...r } = e; return { ...r, to: mv.adder, port: 0 }; }); }
      edges = [...edges, ...toCpa(mv.adder, "s", mv.col), ...toCpa(mv.adder, "c", mv.col + 1)];
    } else if (mv.rule === "W") {
      const go = new Map(mv.wires.map((w) => [w.wire.filter(Boolean).join("."), w]));
      edges = edges.map((e) => { const w = go.get(key(e)); if (!w) return e; const { col, wait, ...r } = e; return w.to === "cpa" ? { ...r, to: "cpa", port: w.port, col: mv.col } : { ...r, to: w.to, port: w.port }; });
    } else for (const k of mv.adders) {
      const i = edges.find((e) => e.to === k), s = edges.find((e) => key(e) === k + ".s");
      edges = edges.filter((e) => e !== i && e !== s && key(e) !== k + ".c");
      if (i && s) { const { wait, ...r } = s; edges = [...edges, { ...r, from: i.from, out: i.out }]; }
      nodes = nodes.filter((n) => n.id !== k);
    }
    return fix({ ...g, nodes, edges });
  }
  const said = (g, k) => { const n = byId(g).get(k.split(".")[0]); if (!n) return k;
    if (n.op === "pp") return `${n.inv ? "NOT " : ""}a${n.i}·b${n.j}`; if (n.op === "one") return "a constant 1";
    if (n.op === "sel") return `row ${n.i}, bit ${n.j}`; if (n.op === "neg") return `sign of digit ${n.i}`;
    return `${k.endsWith(".s") ? "sum" : "carry"} of ${n.id}`; };
  function describe(g, mv) {
    if (mv.rule === "Z+") return `Rule Z: idle adder ${mv.adder} put into column 2${sup(mv.col)}. An adder with one used input passes it on unchanged.`;
    if (mv.rule === "Z-") return `Rule Z: ${mv.adders.length} idle adder${mv.adders.length === 1 ? "" : "s"} taken out again.`;
    const place = (w) => (w.to === "cpa" ? "the final adder" : w.to), w = mv.wires;
    return w.length === 2 ? `Rule W, column 2${sup(mv.col)}: ${said(g, w[0].wire.filter(Boolean).join("."))} goes to ${place(w[0])}, ${said(g, w[1].wire.filter(Boolean).join("."))} takes its place (${place(w[1])}).`
      : `Rule W, column 2${sup(mv.col)}: ${said(g, w[0].wire.filter(Boolean).join("."))} goes to ${place(w[0])}, a 0 takes its place.`;
  }
  /** Adders whose inputs come from other places than in the design before (compared by what they add, not by their names). */
  function changed(g, prev) {
    const names = new Map(), id = (s) => { if (!names.has(s)) names.set(s, names.size); return names.get(s); };
    const sig = (h) => { const into = new Map(h.nodes.map((n) => [n.id, []])), C = byId(h), S = new Map();
      for (const e of h.edges) into.get(e.to).push(e);
      for (const v of order(h)) { const n = C.get(v); S.set(v, id(ADD.has(n.op) ? n.col + ":" + into.get(v).map((e) => S.get(e.from) + "." + (e.out || "")).sort().join() : DOTS.has(n.op) ? `${n.op}${n.col}/${n.i}/${n.j}/${!!n.inv}/${n.copy || 0}` : v)); }
      return S; };
    const a = sig(g), b = new Set(sig(prev).values()), out = new Set();
    for (const n of g.nodes) if ((ADD.has(n.op) || DOTS.has(n.op)) && !b.has(a.get(n.id))) out.add(n.id);
    return out;
  }

  // ---------------------------------------------------------------- drawing
  const TIP = (w) => ({ pp: "partial-product bit", sel: "bit of a Booth row", neg: "sign bit of a Booth digit", one: "constant 1 (sign correction)" }[w.op] || (w.out === "s" ? "sum" : "carry") + " of " + w.from);
  /** o: {view, panZoom, cp: path of node ids, prev, val: (key) => bit, pick: {sel: Set, on(key)}, moved: Set, note} */
  function draw(wrap, g, o = {}) {
    const L = layout(g), problems = audit(g, L), cp = new Set(), cpw = new Set(), p = o.cp || [];
    p.forEach((v, i) => { cp.add(v); if (i) cpw.add(p[i - 1] + ">" + v); });
    let neu = new Set(); if (o.prev && is(o.prev)) { neu = changed(g, o.prev); if (neu.size > 0.5 * L.adders.length) neu = new Set(); }
    const sel = (o.pick && o.pick.sel) || new Set(), moved = o.moved || new Set(), val = o.val, x1 = L.w - 12;
    const dot = (d) => { const w = d.w, v = val ? val(w.key) : undefined, red = o.cp && cpw.has(w.from + ">" + w.to), k = w.regs[d.block], hollow = w.inv || w.op === "one";
      const c = red ? "#d0312d" : v === 0 ? (w.op === "sel" || w.op === "neg" ? "#b99aca" : "#a9a9a9") : w.op === "sel" || w.op === "neg" ? "#7a3e9d" : "#2b2b2b", bitText = v !== undefined ? v : w.op === "one" ? "1" : "";
      return `<g class="dk-dot${sel.has(w.key) ? " sel" : ""}${moved.has(w.key) ? " moved" : ""}" data-w="${esc(w.key)}" data-to="${esc(w.to)}" data-b="${d.block}">
        <title>${esc(`${w.op === "pp" || w.op === "sel" || w.op === "neg" ? said(g, w.key) + ": " : ""}${TIP(w)}${w.inv ? ", inverted" : ""}; worth 2${sup(w.col)}; goes to ${w.to.startsWith("cpa") ? "the final adder" : w.to}${k ? `; ${k} register${k > 1 ? "s" : ""} here` : ""}${v !== undefined ? `; now ${v}` : ""}`)}</title>
        ${k ? `<rect class="dk-reg" x="${d.x - 9}" y="${d.y - 8.5}" width="18" height="17" rx="2" fill="#dcebfa" stroke="#1f6fb2"/>${k > 1 ? `<text x="${d.x + 10}" y="${d.y - 3}" font-size="8" fill="#1f6fb2">${k}</text>` : ""}` : ""}
        <circle class="dk-ring" cx="${d.x}" cy="${d.y}" r="${R + 2.6}" fill="none"/>
        <circle cx="${d.x}" cy="${d.y}" r="${R}" fill="${hollow ? "#fff" : c}" stroke="${c}" stroke-width="1.4"/>
        ${bitText === "" ? "" : `<text x="${d.x}" y="${d.y + 3.2}" font-size="9" font-weight="600" text-anchor="middle" fill="${hollow ? c : "#fff"}">${bitText}</text>`}</g>`; };
    const oval = (q) => { const red = o.cp && cp.has(q.id), c = red ? "#d0312d" : q.op === "fa" ? "#1f6fb2" : q.op === "ha" ? "#e07b00" : "#999", w = 20;
      return `<g class="dk-add" data-a="${esc(q.id)}"><title>${esc(`${NAME[q.op]} ${q.id} in column 2${sup(q.col)}: sum stays in the column, carry goes one column to the left`)}</title>
        <rect x="${q.x - w / 2}" y="${q.y0 - 9}" width="${w}" height="${q.y1 - q.y0 + 18}" rx="${w / 2}" fill="${neu.has(q.id) ? "#dff3df" : q.op === "fa" ? "#eaf2fb" : q.op === "ha" ? "#fff2e0" : "#f4f4f4"}" stroke="${neu.has(q.id) && !red ? "#2e8b3d" : c}" stroke-width="${red ? 2.2 : 1.4}"${q.op === "wire" ? ' stroke-dasharray="3 2"' : ""}/></g>`; };
    const block = (b) => { const y = b.y + (b.high - 1) * DY / 2, t = b.s ? `after stage ${b.s}` : "partial products";
      return `<text x="8" y="${y}" font-size="11.5" fill="#222">${t}</text><text x="8" y="${y + 13}" font-size="10" fill="#666">${b.high} row${b.high === 1 ? "" : "s"}${b.regs ? ", registered" : b.some ? ", some registered" : ""}</text>
        <line x1="8" x2="${x1}" y1="${b.y + (Math.max(b.high, 1) - 1) * DY + DY / 2 + GAP / 2}" y2="${b.y + (Math.max(b.high, 1) - 1) * DY + DY / 2 + GAP / 2}" stroke="#ddd"/>`; };
    const fin = (f) => { const red = o.cp && cp.has(f.id);
      return `<g class="dk-cpa"><title>carry-propagate adder: adds the last two rows</title>${f.width ? `<rect x="${f.x0}" y="${f.y - 9}" width="${f.x1 - f.x0}" height="24" rx="3" fill="${red ? "#fdecec" : "#f3f1ea"}" stroke="${red ? "#d0312d" : "#666"}"/>
          <text x="${(f.x0 + f.x1) / 2}" y="${f.y + 7}" font-size="11" text-anchor="middle" fill="#222">${f.width < 4 ? f.width + " bits" : `${f.adder === "ripple" ? "ripple-carry" : "fast"} adder, ${f.width} bits`}</text>` : ""}</g>
        <text x="8" y="${f.y + 7}" font-size="11.5" fill="#222">final adder</text>
        <text x="8" y="${f.py + 4}" font-size="11.5" fill="#222">product p${f.delay ? ` (${f.delay} reg.)` : ""}</text>
        ${Array.from({ length: L.top }, (_, c) => { const v = o.out ? o.out(f.out, c) : undefined; return `<text x="${L.X(c)}" y="${f.py + 4}" font-size="${v === undefined ? 9 : 12}" text-anchor="middle" fill="${v === undefined ? "#777" : "#222"}"${v === undefined ? "" : ' font-weight="600"'}>${v === undefined ? "p" + c : v}</text>`; }).join("")}`; };
    const cols = Array.from({ length: L.top }, (_, c) => `<text x="${L.X(c)}" y="14" font-size="9.5" text-anchor="middle" fill="#777">2<tspan dy="-3.5" font-size="7.5">${c}</tspan></text>`).join("");
    const some = (f) => L.wires.some(f), lg = (svg, t) => `<span><svg width="20" height="16" viewBox="0 0 20 16">${svg}</svg> ${t}</span>`;
    const c0 = (f, s) => `<circle cx="10" cy="8" r="5" fill="${f}" stroke="${s}" stroke-width="1.4"/>`, ov = (f, s, x = "") => `<rect x="2" y="2" width="16" height="12" rx="6" fill="${f}" stroke="${s}" stroke-width="1.4"${x}/>`;
    const legend = `<div class="dk-legend small">${some((w) => w.op === "pp" && !w.inv) || some((w) => w.out) ? lg(c0("#2b2b2b", "#2b2b2b"), "bit") : ""}${some((w) => w.op === "sel") ? lg(c0("#7a3e9d", "#7a3e9d"), "Booth row bit") : ""}${some((w) => w.inv) ? lg(c0("#fff", "#2b2b2b"), "inverted bit") : ""}${some((w) => w.op === "one") ? lg(c0("#fff", "#2b2b2b") + '<text x="10" y="11" font-size="8" text-anchor="middle">1</text>', "constant 1") : ""}
      ${lg(ov("#eaf2fb", "#1f6fb2"), "full adder (3 bits)")}${L.adders.some((n) => n.op === "ha") ? lg(ov("#fff2e0", "#e07b00"), "half adder (2 bits)") : ""}${L.adders.some((n) => n.op === "wire") ? lg(ov("#f4f4f4", "#999", ' stroke-dasharray="3 2"'), "idle adder") : ""}
      ${some((w) => w.delay) ? lg('<rect x="2" y="1" width="16" height="14" rx="2" fill="#dcebfa" stroke="#1f6fb2"/>', "register") : ""}${o.cp && cp.size ? lg(c0("#d0312d", "#d0312d"), "critical path") : ""}${neu.size ? lg(ov("#dff3df", "#2e8b3d"), "changed adder") : ""}</div>`;
    wrap.innerHTML = `<div class="sfg-wrap"><svg class="gv-svg dotk" viewBox="0 0 ${L.w} ${L.h}" preserveAspectRatio="xMidYMin meet" style="display:block;width:100%;height:${Math.round(Math.min(1000, Math.max(300, L.h * 1.35)))}px">
      ${cols}${L.inputRegs ? `<text x="8" y="14" font-size="10" fill="#1f6fb2">registers at the inputs</text>` : ""}${L.heads.map((h) => `<text x="8" y="${h.y}" font-size="12" font-weight="600" fill="#222">${esc(h.text)}</text>`).join("")}
      ${L.blocks.map(block).join("")}${L.ovals.map(oval).join("")}${L.dots.map(dot).join("")}${L.finals.map(fin).join("")}</svg>${legend}${o.note ? `<p class="muted small" style="padding:0 10px">${esc(o.note)}</p>` : ""}</div>`;
    const svg = wrap.querySelector("svg.dotk"), view = o.view || {};
    svg._audit = { ok: !problems.length, problems };
    if (view.w) svg.setAttribute("viewBox", `${view.x} ${view.y} ${view.w} ${view.h}`);
    if (o.panZoom) o.panZoom(svg, view, o.pick ? ".dk-dot" : "");
    // hover: a dot shows its whole life (all blocks, the adder it comes from and the adder it goes to); an adder its inputs and outputs
    const all = (s) => [...svg.querySelectorAll(s)], clear = () => all(".hl").forEach((e) => e.classList.remove("hl"));
    svg.onmouseover = (ev) => { const d = ev.target.closest(".dk-dot"), a = ev.target.closest(".dk-add"); clear(); if (!d && !a) return;
      all(".dk-dot").forEach((e) => { if (d ? e.dataset.w === d.dataset.w : e.dataset.to === a.dataset.a || e.dataset.w.split(".")[0] === a.dataset.a) e.classList.add("hl"); });
      all(".dk-add").forEach((e) => { if (d ? e.dataset.a === d.dataset.to || e.dataset.a === d.dataset.w.split(".")[0] : e === a) e.classList.add("hl"); }); };
    svg.onmouseleave = clear;
    if (o.pick) all(".dk-dot").forEach((e) => { e.style.cursor = "pointer"; e.onclick = () => o.pick.on(e.dataset.w); });
  }

  const api = { is, layout, audit, simulate, product, word, pairs, check, digits, totals, step, describe, said, changed, draw, sup };
  if (typeof window !== "undefined") window.DotKit = api; else globalThis.DotKit = api;
})();
