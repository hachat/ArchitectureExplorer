"use strict";
/* One drawing pipeline for SFGs and block diagrams, derived from the graph and checked against it.

   graph (the KB's output of a checked transformation; the only source of truth)
     → netlist: every symbol to draw, each tied to one DFG operation of GraphMetrics.toDFG (the metrics' own model):
         node "id"            → port / branch dot / adder (an SFG node with k ≥ 2 inputs is a k-input adder)
         edge "a>b"           → one wire, carrying in signal order its multiplier "×(a→b)" (or "×₂(a→b)", the second
                                stage of a split multiplier) and its registers (one D box per edge, labelled with w)
     → layout: a family layout (book grid or ELK) of the graph with split multipliers merged back, then generic
         steps that never squeeze: every split multiplier and every wire too short for its symbols gets room by moving
         the far side of the circuit along that axis (a whole row / column moves; nothing is pushed into a gap)
     → render (lean.js drawGridSFG) with the standard symbols: triangle = multiplier, box D = register,
         circle + = adder, ring = port, dot = branch point
     → audit: the SVG is read back and compared with the graph and the DFG: every node, edge, operator and register
         drawn exactly once, symbols on their own wire, no two symbols overlapping, no wire through a foreign symbol,
         and the drawn counts equal the analyzer's multipliers / adders / delays.
   The same functions run in Node (tests/test_drawing.mjs) and in the page (window.DrawKit). */
(function (root) {
  const GRID = 20;
  const snapUp = (v) => Math.ceil(v / GRID - 1e-9) * GRID;
  const ekey = (e) => e.from + ">" + e.to;
  const unitGain = (g) => g === undefined || g === null || (typeof g === "number" ? g === 1 : String(g).trim() === "" || Number(g) === 1);
  /** A branch with a multiplier (as GraphMetrics.toDFG decides it): explicit flag, else a non-unit gain. */
  const isMult = (e) => (typeof e.multiplier === "boolean" ? e.multiplier : !unitGain(e.gain));
  // symbol lengths along the wire, in drawing units (triangle, register box) and the gap kept around each
  const SYM = { mult: 24, reg: 28, shift: 28 }, GAP = 6;
  const RAD = { port: 7, adder: 11, dot: 4 };

  /** Operator ids exactly as GraphMetrics.toDFG / graphs.to_dfg name them. */
  function multIds(graph) {
    const used = new Set((graph.nodes || []).map((n) => String(n.id))), ids = new Map();
    (graph.edges || []).forEach((e, i) => {
      if (!isMult(e)) { if (e.stage === 2) ids.set(e, `×₂(${e.from}→${e.to})`); return; }
      let m = `×(${e.from}→${e.to})`; if (used.has(m)) m += `#${i}`; used.add(m); ids.set(e, m);
    });
    return ids;
  }

  /** The symbols to draw on each edge, in signal order (block diagram only; an SFG writes gains and z⁻ʷ as text). */
  function edgeComps(e, mode, mid, edges) {
    if (mode !== "block") return [];
    const M = mid && mid.get(e) ? [{ kind: "mult", op: mid.get(e), stage: e.stage || 0, len: SYM.mult, label: multLabel(e, edges) }] : [];
    const D = e.delay ? [{ kind: "reg", n: e.delay, len: SYM.reg }] : [];
    const f = shiftOf(e); if (f !== 1) M.push({ kind: "shift", txt: `×${f}`, len: SYM.shift });
    return e.delay_first ? [...D, ...M] : [...M, ...D];
  }
  /** The factor of a branch that is only shifted wires (gain 2ᵏ without a multiplier); 1 for every other branch. */
  function shiftOf(e) { const f = isMult(e) || e.stage === 2 ? 1 : Number(String(e.gain === undefined || e.gain === null || e.gain === "" ? 1 : e.gain).replace("−", "-")); return Number.isFinite(f) && Math.abs(f) !== 1 ? f : 1; }
  /** Text beside a multiplier triangle: its coefficient, and ① / ② for the two stages of a split multiplier. */
  function multLabel(e, edges) {
    const e1 = e.stage === 2 && edges ? edges.find((x) => x.to === e.from && x.stage === 1) : null, x = e1 || e;
    const g = unitGain(x.gain) && x.multiplier !== true ? "" : String(x.gain).replace(/^\((.*)\)$/, "$1").replace(/([habcd])(\d+)/g, (_, c, k) => c + SUB(k)).replace(/\+ [−-]/g, "− ").replace(/^-1$/, "−1");
    return [g, e.stage ? (e.stage === 1 ? "①" : "②") : ""].filter(Boolean).join(" ");
  }
  /** Box of that text, placed as the renderer places it (left of a vertical triangle, above a horizontal one). */
  function labelBox(c) {
    if (!c.label) return null;
    const w = [...c.label].length * 10, a = c.ang * Math.PI / 180;
    return Math.abs(Math.sin(a)) > 0.7 ? [c.x - 19 - w, c.y - 12, c.x - 14, c.y + 10] : [c.x - w / 2 - 3, c.y - 32, c.x + w / 2 + 3, c.y - 11];
  }
  function indegree(graph) { const k = {}; for (const e of graph.edges) k[e.to] = (k[e.to] || 0) + 1; return k; }
  /** Radius of the symbol drawn for a node in a mode (wires stop at it). */
  function nodeRadius(n, k, mode) {
    if (n.op === "input" || n.op === "output") return RAD.port;
    return mode === "block" && (k || 0) >= 2 ? RAD.adder : RAD.dot;
  }
  /** Straight length an edge needs so its symbols fit between its end symbols without touching. */
  function needLen(e, mode, mid, rS, rD) {
    const c = edgeComps(e, mode, mid);
    if (!c.length) return 0;
    return rS + rD + c.reduce((a, x) => a + x.len, 0) + GAP * (c.length + 1) + 8;
  }

  /** The graph with every split multiplier merged back into one branch a → b (the layout is made for this graph, so a
   *  split never changes where the rest of the circuit is drawn). */
  function contractSplits(graph) {
    const splits = graph.nodes.filter((n) => n.split_of);
    if (!splits.length) return { graph, splits: [] };
    const S = new Set(splits.map((n) => n.id)), out = [];
    const edges = graph.edges.filter((e) => !S.has(e.from) && !S.has(e.to));
    for (const n of splits) {
      const e1 = graph.edges.find((e) => e.to === n.id), e2 = graph.edges.find((e) => e.from === n.id);
      if (!e1 || !e2) continue;
      edges.push({ ...e1, to: e2.to, delay: (e1.delay || 0) + (e2.delay || 0), stage: undefined, time: undefined });
      out.push({ id: n.id, a: e1.from, b: e2.to, e1, e2 });
    }
    return { graph: { ...graph, nodes: graph.nodes.filter((n) => !S.has(n.id)), edges }, splits: out };
  }

  /** Open room: every insert {axis 0|1, at, dir ±1, size} moves all points with coordinate ≥ at (dir +1) or ≤ at
   *  (dir −1) by size in that direction. Returns the coordinate map (applied to pos in place). */
  function openSpace(pos, inserts) {
    const map = (axis, v) => {
      let d = 0;
      for (const s of inserts) if (s.axis === axis) { if (s.dir > 0 && v >= s.at - 1e-6) d += s.size; if (s.dir < 0 && v <= s.at + 1e-6) d -= s.size; }
      return v + d;
    };
    for (const id in pos) pos[id] = [map(0, pos[id][0]), map(1, pos[id][1])];
    return map;
  }
  /** Merge inserts on the same line (axis, at, dir): the largest size wins. */
  function mergeInserts(list) {
    const m = new Map();
    for (const s of list) { const k = `${s.axis}|${s.at}|${s.dir}`; if (!m.has(k) || m.get(k).size < s.size) m.set(k, { ...s }); }
    return [...m.values()];
  }

  /** Positions for the split nodes of `graph`, given positions of the merged graph (contractSplits). For each split
   *  branch a → b: along its main axis, the side of b moves away by G (all of it, so rows/columns stay aligned) and the
   *  split node sits in the middle of the free band, level with b. G leaves each stage room for its symbols. */
  function placeSplits(pos, graph, mode = "block") {
    const { splits } = contractSplits(graph);
    if (!splits.length) return pos;
    const mid = multIds(graph), k = indegree(graph), by = Object.fromEntries(graph.nodes.map((n) => [n.id, n]));
    const ins = [], plan = [];
    for (const s of splits) {
      const A = pos[s.a], B = pos[s.b];
      if (!A || !B) return null;
      const dx = B[0] - A[0], dy = B[1] - A[1], axis = Math.abs(dx) >= Math.abs(dy) ? 0 : 1, d = axis ? dy : dx, dir = d >= 0 ? 1 : -1;
      const L = Math.abs(d), rA = nodeRadius(by[s.a], k[s.a], "block"), rB = nodeRadius(by[s.b], k[s.b], "block");
      // both stages drawn as block symbols whatever the mode, so the SFG and the block diagram share one layout
      const n1 = needLen(s.e1, "block", mid, rA, RAD.dot), n2 = needLen(s.e2, "block", mid, RAD.dot, rB);
      const G = 2 * snapUp(Math.max(n2, n1 - L, GRID * 2));
      ins.push({ axis, at: B[axis], dir, size: G });
      plan.push({ s, axis, at: B[axis], dir });
    }
    const M = mergeInserts(ins), map = openSpace(pos, M);
    for (const p of plan) {
      const G = M.find((x) => x.axis === p.axis && x.at === p.at && x.dir === p.dir).size, b = pos[p.s.b];
      const along = map(p.axis, p.at) - p.dir * G / 2;
      pos[p.s.id] = p.axis ? [b[0], along] : [along, b[1]];
    }
    return pos;
  }

  /** Give every straight wire the length its symbols need: a wire that is too short moves the far side of the circuit
   *  along its axis (all nodes at or beyond its end), never its symbols into each other. Repeats until all fit. */
  function stretch(pos, graph, mode) {
    const mid = multIds(graph), k = indegree(graph), by = Object.fromEntries(graph.nodes.map((n) => [n.id, n]));
    for (let it = 0; it < 4; it++) {
      const ins = [];
      for (const e of graph.edges) {
        const A = pos[e.from], B = pos[e.to]; if (!A || !B) continue;
        const ax = A[0] === B[0] ? 1 : A[1] === B[1] ? 0 : -1; if (ax < 0) continue;
        const d = B[ax] - A[ax], need = needLen(e, mode, mid, nodeRadius(by[e.from], k[e.from], mode), nodeRadius(by[e.to], k[e.to], mode));
        if (need > Math.abs(d) + 0.5 && d !== 0) ins.push({ axis: ax, at: B[ax], dir: d > 0 ? 1 : -1, size: snapUp(need - Math.abs(d)) });
      }
      if (!ins.length) return pos;
      openSpace(pos, mergeInserts(ins));
    }
    return pos;
  }

  /** Where the symbols of an edge go on its route: centred on the longest straight segment, in signal order. */
  function placeOnRoute(pts, comps) {
    if (!comps.length) return [];
    let best = 0, bl = -1;
    for (let i = 0; i + 1 < pts.length; i++) { const l = Math.hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]); if (l > bl + 1e-6) { bl = l; best = i; } }
    const [x1, y1] = pts[best], [x2, y2] = pts[best + 1], l = bl || 1, ux = (x2 - x1) / l, uy = (y2 - y1) / l;
    const tot = comps.reduce((a, c) => a + c.len, 0) + GAP * (comps.length - 1);
    let t = l / 2 - tot / 2;
    return comps.map((c) => { const m = t + c.len / 2; t += c.len + GAP; return { ...c, x: x1 + ux * m, y: y1 + uy * m, ang: Math.atan2(uy, ux) * 180 / Math.PI }; });
  }

  /** ELK layered layout of the drawing itself: every multiplier and register is a box of its real size with an input
   *  port west and an output port east (so a symbol always points the way its signal flows), every node is the size of
   *  its symbol, and ELK routes the wires orthogonally around all of them. Returns {pos, routes, oaX} for drawGridSFG. */
  async function elkLayout(graph, mode, ELK, opts = {}) {
    const k = indegree(graph), mid = multIds(graph), OA = opts.OA || 40;
    const outAdd = (n) => mode === "block" && n.op === "output" && (k[n.id] || 0) >= 2;
    const children = [], edges = [], chains = [];
    const box = (id, w, h, cy) => ({ id, width: w, height: h, layoutOptions: { "elk.portConstraints": "FIXED_POS" },
      ports: [{ id: id + ".i", x: 0, y: cy, width: 0, height: 0, layoutOptions: { "elk.port.side": "WEST" } },
              { id: id + ".o", x: w, y: cy, width: 0, height: 0, layoutOptions: { "elk.port.side": "EAST" } }] });
    // ports: the box includes the x(n) / y(n) text (left of an input ring, right of an output ring); inputs in the first
    // layer, outputs in the last, as a block diagram reads left to right
    const PL = 64, isIn = (n) => n.op === "input", isOut = (n) => n.op === "output";
    for (const n of graph.nodes) {
      const r = nodeRadius(n, k[n.id], mode), port = isIn(n) || isOut(n);
      children.push({ id: "n:" + n.id, width: 2 * r + (port ? PL : 0), height: 2 * r,
        ...(port ? { layoutOptions: { "elk.layered.layering.layerConstraint": isIn(n) ? "FIRST" : "LAST" } } : {}) });
      if (outAdd(n)) { children.push(box("oa:" + n.id, 2 * RAD.adder, 2 * RAD.adder, RAD.adder)); edges.push({ id: "oe:" + n.id, sources: ["oa:" + n.id + ".o"], targets: ["n:" + n.id] }); }
    }
    graph.edges.forEach((e, i) => {
      const comps = edgeComps(e, mode, mid, graph.edges);
      // SFG: the branch label (gain, ①/②, z⁻ʷ) rides on the wire as a box of its text size
      const lab = mode === "block" ? "" : sfgLabel(e, graph.edges);
      const items = comps.map((c, j) => ({ ...c, id: `c${i}.${j}`, w: c.kind === "mult" ? Math.max(26, [...(c.label || "")].length * 7.5 + 4) : 30, h: c.kind === "mult" ? 50 : 44, cy: c.kind === "mult" ? 36 : 12 }));
      if (lab) items.push({ kind: "label", text: lab, id: `c${i}.l`, w: Math.max(18, lab.length * 7 + 6), h: 30, cy: 24, len: 0 });
      items.forEach((c) => children.push(box(c.id, c.w, c.h, c.cy)));
      const to = outAdd(graph.nodes.find((n) => n.id === e.to)) ? "oa:" + e.to + ".i" : "n:" + e.to;
      const seq = ["n:" + e.from, ...items.flatMap((c) => [c.id + ".i", c.id + ".o"]), to];
      const parts = [];
      for (let j = 0; j + 1 < seq.length; j += 2) { const id = `e${i}.${j / 2}`; edges.push({ id, sources: [seq[j]], targets: [seq[j + 1]] }); parts.push(id); }
      chains.push({ e, items, parts });
    });
    const res = await new ELK().layout({ id: "root", layoutOptions: {
      "elk.algorithm": "layered", "elk.direction": "RIGHT", "elk.edgeRouting": "ORTHOGONAL",
      "elk.layered.spacing.nodeNodeBetweenLayers": "36", "elk.spacing.nodeNode": "28", "elk.layered.spacing.edgeNodeBetweenLayers": "16",
      "elk.spacing.edgeNode": "14", "elk.spacing.edgeEdge": "10", "elk.layered.feedbackEdges": "true",
      "elk.layered.nodePlacement.strategy": "NETWORK_SIMPLEX", "elk.layered.considerModelOrder.strategy": "NODES_AND_EDGES" },
      children, edges });
    const C = Object.fromEntries(res.children.map((c) => [c.id, c])), Es = Object.fromEntries((res.edges || []).map((e) => [e.id, e]));
    const X0 = 80, Y0 = 60, pos = {}, routes = {}, oaX = {};
    const P = (p) => [p.x + X0, p.y + Y0];
    for (const n of graph.nodes) { const c = C["n:" + n.id];
      pos[n.id] = [(isIn(n) ? c.x + c.width - RAD.port : isOut(n) ? c.x + RAD.port : c.x + c.width / 2) + X0, c.y + c.height / 2 + Y0]; }
    for (const n of graph.nodes) if (outAdd(n)) {
      const a = C["oa:" + n.id], sec = (Es["oe:" + n.id].sections || [])[0];
      oaX[n.id] = [a.x + a.width / 2 + X0, a.y + RAD.adder + Y0];
      routes["oa>" + n.id] = { pts: sec ? [P(sec.startPoint), ...(sec.bendPoints || []).map(P), P(sec.endPoint)] : null };
    }
    for (const ch of chains) {
      const pts = [];
      ch.parts.forEach((id) => { for (const s of Es[id].sections || []) { const q = [P(s.startPoint), ...(s.bendPoints || []).map(P), P(s.endPoint)];
        for (const p of q) { const l = pts[pts.length - 1]; if (!l || Math.abs(l[0] - p[0]) > 0.01 || Math.abs(l[1] - p[1]) > 0.01) pts.push(p); } } });
      const comps = ch.items.map((c) => { const b = C[c.id]; return { ...c, x: b.x + b.width / 2 + X0, y: b.y + c.cy + Y0, ang: 0 }; });
      routes[ekey(ch.e)] = { pts: straighten(pts), comps };
    }
    return { pos, routes, oaX };
  }
  /** Drop collinear middle points of a polyline. */
  // ------------------------------------------------------------------ flow-graph layout (transforms: DCT, butterflies)
  /** Layout for a flow graph whose nodes carry a column and a row (`stage`, `lane`, as DCTExport.lean writes them), drawn
   *  as the book draws the DCT (Fig. 9.10–9.17): columns from left to right, straight wires, butterflies as crossing
   *  diagonals. A node with three or more inputs (a matrix row, as in the direct form) gets one horizontal lane per input
   *  instead, fed from one vertical bus per source, so 8 × 8 products stay readable. Symbols are put on their wire where
   *  they touch nothing; when they do not fit, the columns and rows get wider and it is tried again. Unfolded copies are
   *  drawn in bands. Returns {pos, routes, oaX} for drawGridSFG, or null when there is no clean drawing. */
  function hasFlow(graph) {
    const inner = graph.nodes.filter((n) => !n.split_of);
    return inner.length > 0 && inner.every((n) => Number.isFinite(n.stage) && Number.isFinite(n.lane));
  }
  function flowLayout(graph, mode) {
    if (!hasFlow(graph) || new Set(graph.edges.map(ekey)).size !== graph.edges.length) return null;
    // room is made only where it is missing: the columns an unplaceable branch spans get wider, and now and then all rows taller
    const wide = {}, t0 = Date.now();
    for (let i = 0; i < 60 && Date.now() - t0 < 2500; i++) {
      const L = flowTry(graph, mode, wide, 1 + 0.12 * Math.floor(i / 4)); if (!L || L.pos) return L;
      for (let c = L.from; c < L.to; c++) wide[c] = (wide[c] || 1) * 1.15;
    }
    return null;
  }
  /** One attempt; {from, to} (columns) of the branch that found no clean place, or null when the graph cannot be drawn so. */
  function flowTry(graph, mode, wide, sy) {
    const block = mode === "block", C = contractSplits(graph), G = C.graph, splitOf = new Map(C.splits.map((s) => [s.a + ">" + s.b, s]));
    const mid = multIds(graph), k = indegree(graph), by = Object.fromEntries(graph.nodes.map((n) => [n.id, n]));
    if (new Set(G.edges.map(ekey)).size !== G.edges.length) return null;
    const outAdd = (n) => block && n.op === "output" && (k[n.id] || 0) >= 2, OA = 40;
    // what sits on each (merged) edge, in signal order; a split multiplier is ①, its node, ②
    const onEdge = (e) => { const c = edgeComps(e, mode, mid, graph.edges);
      if (block) return c.map((x) => ({ ...x, e })); const t = sfgLabel(e, graph.edges);
      return t ? [{ kind: "label", text: t, len: Math.max(14, [...t].length * 7.5 + 4), e }] : []; };
    // the two halves of a split multiplier both carry the coefficient: keep them as far apart as their texts are wide
    const roomy = (c) => (c.kind === "mult" && c.label ? { ...c, len: Math.max(c.len, [...c.label].length * 10 + 8) } : c);
    const items = new Map();
    for (const e of G.edges) { const s = splitOf.get(ekey(e)); items.set(e, s ? [...onEdge(s.e1).map(roomy), { kind: "node", id: s.id, len: 8 }, ...onEdge(s.e2).map(roomy)] : onEdge(e)); }
    // rows and columns; copies of the same place (unfolded phases, suffix _j) go to bands
    const seen = {}, band = {}; let nb = 1;
    for (const n of G.nodes) (seen[n.stage + "|" + n.lane] = seen[n.stage + "|" + n.lane] || []).push(n.id);
    if (Object.values(seen).some((v) => v.length > 1)) for (const n of G.nodes) { const m = /_(\d+)$/.exec(n.id); if (!m) return null; band[n.id] = +m[1]; nb = Math.max(nb, +m[1] + 1); }
    const place = new Set(); for (const n of G.nodes) { const q = [band[n.id] || 0, n.stage, n.lane].join("|"); if (place.has(q)) return null; place.add(q); }
    const stages = [...new Set(G.nodes.map((n) => n.stage))].sort((a, b) => a - b), rowKey = (n) => (band[n.id] || 0) * 1e4 + n.lane;
    const rows = [...new Set(G.nodes.map(rowKey))].sort((a, b) => a - b), col = (n) => stages.indexOf(n.stage), inE = {}, by2 = Object.fromEntries(G.nodes.map((n) => [n.id, n]));
    for (const e of G.edges) { (inE[e.to] = inE[e.to] || []).push(e); if (col(by2[e.from]) >= col(by2[e.to])) return null; }
    const dense = (id) => (inE[id] || []).length >= 3;
    const pitch = (e) => (items.get(e).length ? (block ? 46 : 32) : 14), lanesH = (id) => inE[id].reduce((a, e) => a + pitch(e), 0);
    const ROW = 60 * sy, Y = {}; let y = 60;
    for (const r of rows) { const h = Math.max(ROW, ...G.nodes.filter((n) => rowKey(n) === r && dense(n.id)).map((n) => lanesH(n.id) + 24)); Y[r] = Math.round((y + h / 2) / 2) * 2; y += h; }
    const ny = (n) => Y[rowKey(n)];
    // width of the gap after each column: buses, symbols, and enough run for the steepest diagonal
    const gapB = stages.map(() => []), X = [90];
    for (const e of G.edges) if (dense(e.to)) { const c = col(by2[e.from]); if (!gapB[c].includes(e.from)) gapB[c].push(e.from); }
    for (let c = 0; c + 1 < stages.length; c++) {
      const span = Math.max(0, ...G.edges.filter((e) => !dense(e.to) && col(by2[e.to]) === c + 1).map((e) => Math.abs(ny(by2[e.to]) - ny(by2[e.from]))));
      const need = Math.max(0, ...G.edges.filter((e) => col(by2[e.to]) === c + 1).map((e) => items.get(e).reduce((a, x) => a + x.len + GAP, 0)));
      const conv = Math.max(0, ...G.nodes.filter((n) => col(n) === c + 1 && dense(n.id)).map((n) => Math.min(120, 30 + lanesH(n.id) / 5)));
      const oa = G.nodes.some((n) => col(n) === c + 1 && outAdd(n)) ? OA : 0;
      X.push(snapUp(X[c] + Math.max(gapB[c].length * 12 + (conv ? conv + need + 40 : 0) + 30, (70 + need) * (wide[c] || 1), Math.min(0.45 * span, 320) * (wide[c] || 1)) + oa));
    }
    // all outputs in the last column, all inputs in the first
    const pos = {}, oaX = {}, at = {}, rad = {};
    for (const n of G.nodes) { const x = n.op === "output" ? X[X.length - 1] : n.op === "input" ? X[0] : X[col(n)]; pos[n.id] = [x, ny(n)]; at[n.id] = [x, ny(n)]; rad[n.id] = nodeRadius(n, k[n.id], mode);
      if (outAdd(n)) { oaX[n.id] = [x - OA, ny(n)]; at[n.id] = [x - OA, ny(n)]; rad[n.id] = RAD.adder; } }
    // foreign symbols a wire must miss: nodes, output adders with their stub, port names
    const obst = [];
    for (const n of G.nodes) { const [x, yy] = pos[n.id], r = nodeRadius(n, k[n.id], mode) + 3; obst.push({ id: n.id, b: [x - r, yy - r, x + r, yy + r] });
      if (outAdd(n)) obst.push({ id: n.id, b: [x - OA - 14, yy - 14, x, yy + 14] });
      if (n.op) obst.push({ id: n.id, b: n.op === "input" ? [x - 60, yy - 10, x, yy + 8] : [x, yy - 10, x + 60, yy + 8] }); }
    const wires = [], hits = (pts, b) => polylineHitsRect(pts, b);
    const shared = (P, Q) => { for (let i = 0; i + 1 < P.length; i++) for (let j = 0; j + 1 < Q.length; j++) { const a = P[i], b = P[i + 1], c = Q[j], d = Q[j + 1];
        for (const h of [0, 1]) if (a[h] === b[h] && c[h] === d[h] && Math.abs(a[h] - c[h]) < 6) { const o = 1 - h; if (Math.min(Math.max(a[o], b[o]), Math.max(c[o], d[o])) - Math.max(Math.min(a[o], b[o]), Math.min(c[o], d[o])) > 1) return true; } } return false; };
    const okWire = (e, P) => !obst.some((o) => o.id !== e.from && o.id !== e.to && hits(P, o.b)) && !wires.some((w) => (w.e.from !== e.from) && shared(P, w.P));
    // 1. matrix rows: source → bus → lane → target
    const busX = {}; gapB.forEach((B, c) => B.sort((a, b) => at[b][1] - at[a][1]).forEach((id, i) => { busX[id] = X[c] + 24 + 12 * i; }));
    for (const v of G.nodes) if (dense(v.id)) {
      const E = inE[v.id].slice().sort((a, b) => at[a.from][1] - at[b.from][1] || at[a.from][0] - at[b.from][0]), [tx, ty] = at[v.id], conv = Math.min(120, 30 + lanesH(v.id) / 5);
      let done = null;
      for (const off of [0, 8, -8, 12, -12, 4, -4]) {
        let ly = ty - lanesH(v.id) / 2 + off; const plan = [];
        for (const e of E) { const p = pitch(e), yl = ly + p / 2 + (items.get(e).length ? (block ? 10 : 6) : 0); ly += p; const [x0, y0] = at[e.from], b = busX[e.from];
          plan.push({ e, P: [[x0, y0], [b, y0], [b, yl], [tx - conv, yl], [tx, ty]].filter((q, i, a) => !i || q[0] !== a[i - 1][0] || q[1] !== a[i - 1][1]), lane: true }); }
        if (plan.every((w) => okWire(w.e, w.P))) { done = plan; break; }
      }
      if (!done) return { from: Math.min(...E.map((e) => col(by2[e.from]))), to: col(v) }; wires.push(...done);
    }
    // 2. the rest: straight, else along a row and one diagonal at either end
    const rest = G.edges.filter((e) => !dense(e.to)).sort((a, b) => Math.abs(at[a.from][1] - at[a.to][1]) - Math.abs(at[b.from][1] - at[b.to][1]));
    for (const e of rest) {
      const S = at[e.from], D = at[e.to], cs = col(by2[e.from]), cd = X.findIndex((x) => x >= pos[e.to][0]), out = [[S, D]];
      if (cd - cs > 1) { const xa = X[cd - 1] + 14, xb = X[cs + 1] - 14;
        out.unshift([S, [xa, S[1]], D], [S, [xb, D[1]], D]);
        const ys = Object.values(Y).flatMap((v) => [v + ROW / 2, v - ROW / 2, v + ROW / 4, v - ROW / 4, v]).sort((p, q) => Math.abs(p - S[1]) + Math.abs(p - D[1]) - Math.abs(q - S[1]) - Math.abs(q - D[1]));
        for (const yy of ys) out.push([S, [xb, yy], [xa, yy], D]); }
      const P = out.map(straighten).find((p) => okWire(e, p)); if (!P) return { from: cs, to: Math.max(cs + 1, cd) }; wires.push({ e, P });
    }
    // 3. symbols, each group where it touches no other symbol and no other wire
    const boxes = [], routes = {}, outN = {}; for (const w of rest) if (items.get(w).length) outN[w.from] = (outN[w.from] || 0) + 1;   // a wide fan-out: labels stand where the wires have spread
    const boxesOf = (it, x, yy, ang) => { const a = ang * Math.PI / 180, c = Math.abs(Math.cos(a)), s = Math.abs(Math.sin(a));
      if (it.kind === "label") { const w = it.len / 2; return [[x - w, yy - 24, x + w, yy + 5]]; }
      if (it.kind === "node") return [[x - 8, yy - 8, x + 8, yy + 8]];
      const h = it.kind === "reg" ? (s > 0.7 ? [11, 14] : [14, 11]) : [12 * c + 11 * s, 12 * s + 11 * c], q = [[x - h[0] - 1, yy - h[1] - 1, x + h[0] + 1, yy + h[1] + 1]], lb = labelBox({ ...it, x, y: yy, ang }); if (lb) q.push(lb); return q; };
    const clash = (a, b) => a[0] < b[2] && b[0] < a[2] && a[1] < b[3] && b[1] < a[3];
    const put = (w) => {
      const I = items.get(w.e).length ? items.get(w.e) : [{ kind: "arrow", len: 10 }], arrow = I[0].kind === "arrow";
      const tot = I.reduce((a, c) => a + c.len, 0) + GAP * (I.length - 1), segs = w.P.slice(1).map((q, i) => ({ a: w.P[i], b: q, i, l: Math.hypot(q[0] - w.P[i][0], q[1] - w.P[i][1]) }));
      const use = (w.lane && !arrow ? segs.filter((s) => s.a[1] === s.b[1] && s.i > 0 || segs.length === 1) : segs).filter((s) => s.l > tot + 24).sort((p, q) => q.l - p.l);
      for (const s of use) { const ux = (s.b[0] - s.a[0]) / s.l, uy = (s.b[1] - s.a[1]) / s.l, ang = Math.atan2(uy, ux) * 180 / Math.PI, lo = tot / 2 + 12, hi = s.l - tot / 2 - 12;
        const pref = Math.abs(uy) < 0.01 ? s.l / 2 : (outN[w.e.from] > 3 ? 0.72 : 0.3) * s.l, ts = []; for (let t = lo; t <= hi; t += 4) ts.push(t); ts.push(hi); ts.sort((p, q) => Math.abs(p - pref) - Math.abs(q - pref));
        for (const t of ts) {
          let u = t - tot / 2; const pl = I.map((c) => { const m = u + c.len / 2; u += c.len + GAP; return { ...c, x: s.a[0] + ux * m, y: s.a[1] + uy * m, ang }; });
          const B = pl.flatMap((c) => c.kind === "arrow" ? [[c.x - 5, c.y - 5, c.x + 5, c.y + 5]] : boxesOf(c, c.x, c.y, ang));
          if (B.some((b) => obst.some((o) => clash(b, o.b)) || boxes.some((o) => clash(b, o)) || wires.some((o) => o !== w && hits(o.P, b)))) continue;
          boxes.push(...B); return { pl, seg: s.i, t };
        } }
      return arrow ? { pl: [], seg: 0 } : null; };
    const trim = (P, r0, r1) => { const Q = P.map((q) => q.slice()), sh = (i, j, r) => { const l = Math.hypot(P[j][0] - P[i][0], P[j][1] - P[i][1]) || 1; Q[i] = [P[i][0] + (P[j][0] - P[i][0]) / l * r, P[i][1] + (P[j][1] - P[i][1]) / l * r]; };
      sh(0, 1, r0); sh(P.length - 1, P.length - 2, r1); return Q; };
    const size = (w) => items.get(w.e).reduce((a, c) => a + c.len, 0);
    for (const w of wires.slice().sort((a, b) => size(b) - size(a))) {
      const r = put(w); if (!r) return { from: col(by2[w.e.from]), to: Math.max(col(by2[w.e.from]) + 1, col(by2[w.e.to])) };
      const P = trim(w.P, by2[w.e.from].op || rad[w.e.from] === RAD.adder ? rad[w.e.from] : 0, by2[w.e.to].op || rad[w.e.to] === RAD.adder ? rad[w.e.to] : 0), s = splitOf.get(ekey(w.e));
      const comp = (c) => (c.kind === "arrow" ? { kind: "label", x: c.x, y: c.y, ang: c.ang } : c);
      if (!s) routes[ekey(w.e)] = { pts: P, comps: r.pl.map(comp) };
      else { const i = r.pl.findIndex((c) => c.kind === "node"), q = [r.pl[i].x, r.pl[i].y]; pos[s.id] = q;
        routes[ekey(s.e1)] = { pts: [...P.slice(0, r.seg + 1), q], comps: r.pl.slice(0, i) }; routes[ekey(s.e2)] = { pts: [q, ...P.slice(r.seg + 1)], comps: r.pl.slice(i + 1) }; }
    }
    return { pos, routes, oaX };
  }

  function straighten(pts) {
    const out = [];
    for (const p of pts) {
      if (out.length >= 2) { const a = out[out.length - 2], b = out[out.length - 1];
        if ((Math.abs(a[0] - b[0]) < 0.01 && Math.abs(b[0] - p[0]) < 0.01) || (Math.abs(a[1] - b[1]) < 0.01 && Math.abs(b[1] - p[1]) < 0.01)) { out[out.length - 1] = p; continue; } }
      out.push(p);
    }
    return out;
  }
  const SUB = (k) => String(k).split("").map((d) => "₀₁₂₃₄₅₆₇₈₉"[+d] ?? d).join("");
  /** Branch text: gain (with ① / ② for the stages of a split multiplier) and z⁻ʷ. */
  function sfgLabel(e, edges) {
    // the second stage of a split multiplier is labelled with the coefficient of its first stage: one multiplication in two parts
    const e1 = e.stage === 2 && edges ? edges.find((x) => x.to === e.from && x.stage === 1) : null;
    if (e1) e = { ...e, gain: e1.gain, multiplier: true };
    const g = unitGain(e.gain) && e.multiplier !== true ? "" : String(e.gain).replace(/^\((.*)\)$/, "$1").replace(/([habcd])(\d+)/g, (_, c, k) => c + SUB(k)).replace(/\+ [−-]/g, "− ").replace(/^-1$/, "−1");
    const dl = e.delay ? (e.delay === 1 ? "z⁻¹" : `z⁻${e.delay}`) : "";
    const part = e.stage ? (e.stage === 1 ? "①" : "②") : "";
    return (e.delay_first ? [dl, g, part] : [g, part, dl]).filter(Boolean).join(" ");
  }

  // ------------------------------------------------------------------ router: orthogonal wires that never touch a foreign symbol
  /** Route every edge between given node positions. For each edge the caller's preferred route (the book look) is kept
   *  when it is clean; otherwise the first clean candidate wins (L-shapes, Z-shapes with a bus column / row 1..8 grid
   *  steps away, U-shapes, and only as a last resort a short 45° stub into the target). Clean = no segment through a
   *  node or symbol that is not its own, no stretch shared with a wire from another source, and the edge's symbols fit on
   *  its longest straight run without touching anything. ends(e) → {s: [x, y], d: [x, y], rs, rd} (centres, radii);
   *  pref(e) → preferred polyline. Returns {routes: {key: pts}, clean: Set of keys routed cleanly}. */
  function routeEdges(graph, ends, pref, mode, extraObstacles = []) {
    const mid = multIds(graph), obst = [], segs = [], boxes = [], routes = {}, clean = new Set();
    // clearance: a wire passes a foreign node no closer than 6 units from its symbol, and runs parallel to a wire of
    // another source no closer than 6 units, so every junction and every wire can be told apart by eye
    for (const n of graph.nodes) { const E = ends.node(n.id); if (E) obst.push({ id: n.id, r: E.r + 6, x: E.x, y: E.y }); }
    for (const o of extraObstacles) obst.push(o);
    const hitsBox = (a, b, r) => segHitsRect(a, b, r);
    const oBox = (o) => o.box || [o.x - o.r, o.y - o.r, o.x + o.r, o.y + o.r];
    const collinear = (a, b, c, d) => {
      // shared stretch of two axis-parallel segments (length > 1)
      if (Math.abs(a[1] - b[1]) < 0.01 && Math.abs(c[1] - d[1]) < 0.01 && Math.abs(a[1] - c[1]) < 6)
        return Math.min(Math.max(a[0], b[0]), Math.max(c[0], d[0])) - Math.max(Math.min(a[0], b[0]), Math.min(c[0], d[0])) > 1;
      if (Math.abs(a[0] - b[0]) < 0.01 && Math.abs(c[0] - d[0]) < 0.01 && Math.abs(a[0] - c[0]) < 6)
        return Math.min(Math.max(a[1], b[1]), Math.max(c[1], d[1])) - Math.max(Math.min(a[1], b[1]), Math.min(c[1], d[1])) > 1;
      return false;
    };
    const symBoxes = (e, pts) => placeOnRoute(pts, edgeComps(e, "block", mid, graph.edges)).flatMap((c) => {
      const a = c.ang * Math.PI / 180, h = Math.abs(Math.cos(a)) * c.len + Math.abs(Math.sin(a)) * 22, v = Math.abs(Math.sin(a)) * c.len + Math.abs(Math.cos(a)) * 22;
      const lb = labelBox(c);
      return [[c.x - h / 2, c.y - v / 2, c.x + h / 2, c.y + v / 2], ...(lb ? [lb] : [])]; });
    const ok = (e, pts, E) => {
      for (let i = 0; i + 1 < pts.length; i++) {
        const a = pts[i], b = pts[i + 1];
        if (Math.hypot(b[0] - a[0], b[1] - a[1]) < 0.01) return false;
        for (const o of obst) if (o.id !== e.from && o.id !== e.to && o.ref !== e.to && o.ref !== e.from && hitsBox(a, b, oBox(o))) return false;
        for (const bx of boxes) if (hitsBox(a, b, [bx[0] + 2, bx[1] + 2, bx[2] - 2, bx[3] - 2])) return false;
        for (const s of segs) if (s.from !== e.from && collinear(a, b, s.a, s.b)) return false;
      }
      for (const bx of symBoxes(e, pts)) {
        const sh = [bx[0] + 1, bx[1] + 1, bx[2] - 1, bx[3] - 1];
        for (const o of obst) { const q = oBox(o), r = [q[0] + 2, q[1] + 2, q[2] - 2, q[3] - 2]; if (sh[0] < r[2] && r[0] < sh[2] && sh[1] < r[3] && r[1] < sh[3]) return false; }
        for (const q of boxes) if (sh[0] < q[2] && q[0] < sh[2] && sh[1] < q[3] && q[1] < sh[3]) return false;
        for (const s of segs) if (hitsBox(s.a, s.b, sh)) return false;
      }
      return true;
    };
    const take = (e, pts) => { routes[ekey(e)] = pts; for (let i = 0; i + 1 < pts.length; i++) segs.push({ from: e.from, a: pts[i], b: pts[i + 1] }); boxes.push(...symBoxes(e, pts)); };
    const G = GRID, cands = (E) => {
      const [sx, sy] = E.s, [dx, dy] = E.d, out = [];
      if (sx === dx || sy === dy) out.push([E.s, E.d]);
      out.push([E.s, [dx, sy], E.d], [E.s, [sx, dy], E.d]);
      for (let k = 1; k <= 8; k++) for (const sg of [1, -1]) {
        for (const bx of [sx + sg * k * G, dx + sg * k * G]) out.push([E.s, [bx, sy], [bx, dy], E.d]);
        for (const by of [sy + sg * k * G, dy + sg * k * G]) out.push([E.s, [sx, by], [dx, by], E.d]);
      }
      // three bends: leave sideways on a bus column, run along a bus row, enter the target from the free side
      for (let i = 1; i <= 4; i++) for (let j = 1; j <= 4; j++) for (const a of [1, -1]) for (const c of [1, -1]) for (const bx of [sx + a * i * G, dx + a * i * G]) for (const by of [dy + c * j * G, sy + c * j * G]) {
        out.push([E.s, [bx, sy], [bx, by], [dx, by], E.d]);
        out.push([E.s, [sx, by], [bx, by], [bx, dy], E.d]);
      }
      for (const a of [1, -1]) for (const b of [1, -1]) { const c = [dx + a * G, dy + b * G]; out.push([E.s, [c[0], sy], c, E.d], [E.s, [sx, c[1]], c, E.d]); }
      return out.map(straighten);
    };
    // detours that leave the circuit's bounding box cost more: inner lanes first
    const ob = obst.filter((o) => !o.box), bb = [Math.min(...ob.map((o) => o.x)), Math.min(...ob.map((o) => o.y)), Math.max(...ob.map((o) => o.x)), Math.max(...ob.map((o) => o.y))];
    const outside = (pts) => pts.reduce((a, p) => a + (p[0] < bb[0] || p[0] > bb[2] || p[1] < bb[1] || p[1] > bb[3] ? 150 : 0), 0);
    const todo = [], failed = [], why = {};
    const reason = (e, pts) => {   // first reason a route is not clean (kept for the audit / debugging)
      for (let i = 0; i + 1 < pts.length; i++) { const a = pts[i], b = pts[i + 1];
        for (const o of obst) if (o.id !== e.from && o.id !== e.to && o.ref !== e.to && o.ref !== e.from && hitsBox(a, b, oBox(o))) return "node " + (o.id || o.ref);
        for (const s of segs) if (s.from !== e.from && collinear(a, b, s.a, s.b)) return "shares a stretch with a wire from " + s.from; }
      return "symbols do not fit"; };
    // straight book routes first (they carry most symbols and labels), so the bent ones are routed around them
    const straightFirst = [...graph.edges].sort((a, b) => (pref(a) || []).length - (pref(b) || []).length);
    for (const e of straightFirst) { const E = ends.edge(e), P = pref(e); if (P && ok(e, P, E)) { take(e, P); clean.add(ekey(e)); } else todo.push(e); }
    for (const e of todo) {
      const E = ends.edge(e), C = cands(E).sort((p, q) => cost(p) + outside(p) - cost(q) - outside(q));
      const best = C.find((pts) => ok(e, pts, E));
      if (best) { take(e, best); clean.add(ekey(e)); } else { failed.push(ekey(e)); why[ekey(e)] = reason(e, pref(e) || [E.s, E.d]); take(e, pref(e) || [E.s, E.d]); }
    }
    return { routes, clean, failed, why };
  }
  const cost = (pts) => { let l = 0; for (let i = 0; i + 1 < pts.length; i++) l += Math.hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]); return l + 40 * (pts.length - 2) + (pts.some((p, i) => i && p[0] !== pts[i - 1][0] && p[1] !== pts[i - 1][1]) ? 400 : 0); };

  // ------------------------------------------------------------------ audit: read the drawing back, compare with the graph
  /** items: what the renderer drew, [{role: node|wire|mult|reg|adder, ref, op?, n?, edge?, box?: [x0, y0, x1, y1], pts?}]
   *  (lean.js collects them from the SVG's data-role elements). dfg: GraphMetrics.toDFG(graph). values: the analyzer's
   *  numbers for the same graph (optional). Returns {ok, problems: [..], counts}. */
  function audit(graph, mode, items, dfg, values) {
    const P = [], cnt = (r) => items.filter((x) => x.role === r);
    const mults = multIds(graph), keys = graph.edges.map(ekey), dupE = keys.filter((x, i) => keys.indexOf(x) !== i);
    const once = (role, want, what) => {
      const got = new Map(); for (const x of cnt(role)) got.set(x.ref, (got.get(x.ref) || 0) + 1);
      for (const w of want) { const c = got.get(w) || 0; if (c !== 1) P.push(`${what} ${w} drawn ${c} times`); got.delete(w); }
      for (const [w, c] of got) P.push(`${what} ${w} drawn ${c} times but not in the graph`);
    };
    once("node", graph.nodes.map((n) => String(n.id)), "node");
    if (!dupE.length) once("wire", keys, "edge");
    if (mode === "block") {
      const ops = dfg.nodes.filter((n) => n.op === "mult" || n.op === "mult2").map((n) => n.id);
      const opsDrawn = new Map(); cnt("mult").forEach((x) => opsDrawn.set(x.op, (opsDrawn.get(x.op) || 0) + 1));
      for (const o of ops) { if ((opsDrawn.get(o) || 0) !== 1) P.push(`multiplier ${o} drawn ${opsDrawn.get(o) || 0} times`); opsDrawn.delete(o); }
      for (const [o] of opsDrawn) P.push(`a multiplier symbol ${o} has no operation in the graph`);
      const adds = dfg.nodes.filter((n) => n.op === "add").map((n) => n.id);
      const ad = new Map(); cnt("adder").forEach((x) => ad.set(x.ref, (ad.get(x.ref) || 0) + 1));
      for (const a of adds) { if ((ad.get(a) || 0) !== 1) P.push(`adder ${a} drawn ${ad.get(a) || 0} times`); ad.delete(a); }
      for (const [a] of ad) P.push(`an adder symbol at ${a} has no addition in the graph`);
      for (const e of graph.edges) { const d = cnt("reg").filter((x) => x.edge === ekey(e)).reduce((s, x) => s + x.n, 0);
        if (d !== (e.delay || 0)) P.push(`edge ${ekey(e)} has ${e.delay || 0} delay(s), drawn ${d}`); }
    }
    if (mode === "block") for (const e of graph.edges) { const d = cnt("shift").filter((x) => x.edge === ekey(e)).length, w = shiftOf(e) !== 1 ? 1 : 0;
      if (d !== w) P.push(`shift of ${ekey(e)} drawn ${d} times, expected ${w}`); }
    // a subtracting branch (gain −1 without a multiplier) shows its minus sign at the adder, and no other branch does
    if (mode === "block") for (const e of graph.edges) { const d = cnt("sign").filter((x) => x.edge === ekey(e)).length, w = !(mults.get(e)) && Number(e.gain) === -1 ? 1 : 0;
      if (d !== w) P.push(`minus sign of ${ekey(e)} drawn ${d} times, expected ${w}`); }
    // the drawing against the analyzer's numbers (what the metrics pane shows)
    const counts = { mult: cnt("mult").filter((x) => x.stage !== 2).length, stage2: cnt("mult").filter((x) => x.stage === 2).length,
      adders: cnt("adder").reduce((s, x) => s + Math.max(0, (x.k || 2) - 1), 0), adderSymbols: cnt("adder").length,
      delays: cnt("reg").reduce((s, x) => s + x.n, 0), nodes: cnt("node").length, wires: cnt("wire").length };
    if (mode === "block" && values) {
      if (values.multipliers !== undefined && counts.mult !== values.multipliers) P.push(`drawn multipliers ${counts.mult} ≠ metrics ${values.multipliers}`);
      if (values.adders !== undefined && counts.adders !== values.adders) P.push(`drawn additions ${counts.adders} ≠ metrics ${values.adders}`);
      if (values.delays !== undefined && counts.delays !== values.delays) P.push(`drawn delays ${counts.delays} ≠ metrics ${values.delays}`);
    }
    // geometry: symbols on their own wire, no overlaps, no wire through a symbol that is not its own
    const syms = items.filter((x) => x.box && x.role !== "wire");
    const wires = new Map(cnt("wire").map((w) => [w.ref, w]));
    for (const s of syms) if (s.edge && s.role !== "label" && s.role !== "sign") { const w = wires.get(s.edge); if (w && w.pts && distToPolyline([(s.box[0] + s.box[2]) / 2, (s.box[1] + s.box[3]) / 2], w.pts) > 2.5) P.push(`${s.role} of edge ${s.edge} is not on its wire`); }
    const inter = (a, b, m) => a[0] + m < b[2] && b[0] + m < a[2] && a[1] + m < b[3] && b[1] + m < a[3];
    for (let i = 0; i < syms.length; i++) for (let j = i + 1; j < syms.length; j++) {
      const a = syms[i], b = syms[j];
      if (a.edge && a.edge === b.edge && (a.role === "label" || b.role === "label")) continue;   // a label sits by its own symbol
      if (a.ref && a.ref === b.ref && (a.role === "label" || b.role === "label")) continue;     // a port's name by its ring
      if ((a.role === "sign" || b.role === "sign") && (a.role === b.role || [a, b].some((q) => q.role === "node" || q.role === "adder"))) continue;   // a sign touches the adder it belongs to
      if (inter(a.box, b.box, 1)) P.push(`${desc(a)} overlaps ${desc(b)}`);
    }
    for (const w of cnt("wire")) if (w.pts) {
      const [f, t] = w.ref.split(">");
      for (const s of syms) {
        if (s.edge === w.ref || s.ref === f || s.ref === t || (s.role === "adder" && s.out && s.ref === t)) continue;
        if (s.role === "sign" || (s.role === "node" && !s.box)) continue;
        const sh = [s.box[0] + 3, s.box[1] + 3, s.box[2] - 3, s.box[3] - 3];
        if (sh[0] < sh[2] && sh[1] < sh[3] && polylineHitsRect(w.pts, sh)) P.push(`wire ${w.ref} runs through ${desc(s)}`);
      }
    }
    return { ok: !P.length, problems: [...new Set(P)], counts };
  }
  const desc = (s) => s.role === "label" ? (s.edge ? `the label of ${s.edge}` : `the name of ${s.ref}`) : s.role === "mult" ? `multiplier ${s.op}` : s.role === "sign" ? `the minus sign of ${s.edge}` : s.role === "reg" ? `register on ${s.edge}` : `${s.role} ${s.ref}`;
  function distToPolyline(p, pts) {
    let best = Infinity;
    for (let i = 0; i + 1 < pts.length; i++) {
      const [x1, y1] = pts[i], [x2, y2] = pts[i + 1], dx = x2 - x1, dy = y2 - y1, l2 = dx * dx + dy * dy || 1;
      const t = Math.max(0, Math.min(1, ((p[0] - x1) * dx + (p[1] - y1) * dy) / l2));
      best = Math.min(best, Math.hypot(p[0] - x1 - t * dx, p[1] - y1 - t * dy));
    }
    return best;
  }
  function segHitsRect(a, b, r) {
    // Liang–Barsky clipping of segment ab against rect r = [x0, y0, x1, y1]
    let t0 = 0, t1 = 1; const dx = b[0] - a[0], dy = b[1] - a[1];
    for (const [p, q] of [[-dx, a[0] - r[0]], [dx, r[2] - a[0]], [-dy, a[1] - r[1]], [dy, r[3] - a[1]]]) {
      if (p === 0) { if (q < 0) return false; } else { const t = q / p; if (p < 0) { if (t > t1) return false; if (t > t0) t0 = t; } else { if (t < t0) return false; if (t < t1) t1 = t; } }
    }
    return t0 <= t1;
  }
  function polylineHitsRect(pts, r) { for (let i = 0; i + 1 < pts.length; i++) if (segHitsRect(pts[i], pts[i + 1], r)) return true; return false; }

  const api = { GRID, SYM, RAD, isMult, multIds, edgeComps, needLen, nodeRadius, indegree, contractSplits, openSpace, placeSplits, stretch,
    placeOnRoute, labelBox, multLabel, elkLayout, hasFlow, flowLayout, routeEdges, sfgLabel, audit, ekey };
  if (typeof module !== "undefined" && module.exports) module.exports = api; else root.DrawKit = api;
})(typeof window !== "undefined" ? window : globalThis);
