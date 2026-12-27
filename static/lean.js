"use strict";
/* Lean 4 formalization tab: tree (DSP Algorithms, Foundations), entity pages with the interactive
   SFG editor, the Lean source (served from /lean-src/), the math, and the ontology graph. */
(function () {
  const $ = (s, r = document) => r.querySelector(s);
  const esc = (s) => String(s ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  let CAT = null, ONTO = null, cur = null, editor = null;
  const SRC = {};
  const BADGE = { done: "proved", partial: "in progress", planned: "planned" };

  async function loadSrc(f) {
    if (!SRC[f]) SRC[f] = await fetch("/lean-src/" + f, { credentials: "same-origin", cache: "no-cache" }).then((r) => (r.ok ? r.text() : "-- not found"));
    return SRC[f];
  }

  // ---------------------------------------------------------------- minimal Lean highlighter
  const KW = /\b(namespace|end|def|abbrev|structure|inductive|theorem|lemma|example|where|deriving|variable|import|open|fun|let|if|then|else|match|with|by|at|in|instance|class|section|private|noncomputable|set_option)\b/g;
  function hlLine(line) {
    let code = line, comment = "";
    const i = line.indexOf("--");
    if (i >= 0) { code = line.slice(0, i); comment = line.slice(i); }
    let h = esc(code)
      .replace(KW, '<span class="kw">$1</span>')
      .replace(/\b(Nat|Int|List|Prop|Type|Signal|SFG|Branch|Bool|System)\b/g, '<span class="ty">$1</span>')
      .replace(/\bsorry\b/g, '<span class="so">sorry</span>')
      .replace(/\b(native_decide|decide|simp|funext|rfl|omega|induction|cases|rw|exact|intro|apply|constructor|split)\b/g, '<span class="kw">$1</span>');
    if (comment) h += `<span class="cm">${esc(comment)}</span>`;
    return h;
  }
  function renderCode(text, hlRange) {
    let inBlock = false;
    return text.split("\n").map((ln, i) => {
      let html;
      const t = ln.trim();
      if (inBlock || t.startsWith("/-")) {
        html = `<span class="cm">${esc(ln) || " "}</span>`;
        inBlock = !ln.includes("-/");
      } else html = hlLine(ln) || " ";
      const on = hlRange && i >= hlRange[0] && i <= hlRange[1];
      return `<span class="ln${on ? " hl" : ""}" data-ln="${i}">${html}</span>`;
    }).join("");
  }
  /** Line range of `let <group> ...` up to the line before the next `let`/`{ numNodes`. */
  function groupRange(text, group) {
    const lines = text.split("\n");
    const s = lines.findIndex((l) => l.trim().startsWith(`let ${group} `) || l.trim().startsWith(`let ${group}:`));
    if (s < 0) return null;
    let e = s + 1;
    while (e < lines.length && !/^\s*(let |\{ numNodes)/.test(lines[e])) e++;
    return [s, e - 1];
  }
  /** Line range of a named declaration (`theorem name`, `def name`, …). */
  function declRange(text, name) {
    const lines = text.split("\n");
    const re = new RegExp(`^(theorem|def|abbrev|structure)\\s+${name.replace(/\./g, "\\.")}(\\s|$)`);
    const s = lines.findIndex((l) => re.test(l.trim()));
    if (s < 0) return null;
    let e = s + 1;
    while (e < lines.length && lines[e].trim() !== "" && !/^(theorem|def|abbrev|structure|\/--|\/-!)/.test(lines[e].trim())) e++;
    return [s, e - 1];
  }


  // Lean names inside a fact line ("a, b: text" or "DSP.X.y, DSP.X.z") become links to their source;
  // text that names no declaration stays plain (not blue).
  async function wireFactLinks(D, src, scope = D) {
    const open = async (hit) => { D.querySelector('.subtabs button[data-p="lean"]').click(); await src.set(hit[0], hit[1]); };
    for (const c of scope.querySelectorAll(".fact code")) {
      const txt = c.textContent;
      const ci = txt.indexOf(":");
      const head = ci >= 0 ? txt.slice(0, ci) : txt, rest = ci >= 0 ? txt.slice(ci) : "";
      const parts = head.split(/(,\s*)/);
      const hits = await Promise.all(parts.map((p) => (/^[A-Za-z_][\w.']*$/.test(p.trim()) ? findDecl(p.trim()).then((h) => (h ? [h.file, h.range] : null)) : null)));
      if (!hits.some(Boolean)) continue;
      c.textContent = "";
      parts.forEach((p, i) => {
        if (hits[i]) {
          const a = document.createElement("a"); a.href = "javascript:void 0"; a.className = "declref"; a.textContent = p;
          a.title = "Open " + hits[i][0] + " at this declaration";
          a.addEventListener("click", (ev) => { ev.preventDefault(); open(hits[i]); });
          c.appendChild(a);
        } else c.appendChild(document.createTextNode(p));
      });
      if (rest) c.appendChild(document.createTextNode(rest));
    }
  }

  // ---------------------------------------------------------------- tree
  const all = [];
  // numbers follow the position in the tree, so they never go stale; pages are referred to by title or id, not by number
  function index(n, parent, num) { n.parent = parent; n.num = num || ""; all.push(n);
    (n.children || []).forEach((c, i) => index(c, n, num ? `${num}.${i + 1}` : "")); }
  const find = (id) => all.find((n) => n.id === id);

  // which folders are open is remembered; opening a page opens the folders above it
  const TREE = (() => { try { return JSON.parse(localStorage.getItem("kb-tree-v1")) || {}; } catch (e) { return {}; } })();
  const saveTree = () => { try { localStorage.setItem("kb-tree-v1", JSON.stringify(TREE)); } catch (e) { /* private mode */ } };
  const isOpen = (n) => (n.id in TREE ? TREE[n.id] : !n.collapsed);
  const mark = (n) => (n.status === "done" ? '<span class="tick" title="proved in Lean">✓</span>'
    : n.status ? `<span class="badge ${n.status}">${BADGE[n.status]}</span>` : "");
  function renderTree() {
    const box = $("#leantree"), pane = box.closest(".treepane");
    if (!$("#lt-filter")) {
      box.innerHTML = `<div class="treetop"><input id="lt-filter" type="search" placeholder="Filter pages and concepts" aria-label="Filter pages and concepts">
        <a href="javascript:void 0" data-all="1">Expand all</a> · <a href="javascript:void 0" data-all="0">Collapse all</a></div><div id="lt-body"></div>`;
      $("#lt-filter").addEventListener("input", renderTree);
      box.querySelectorAll("[data-all]").forEach((a) => a.addEventListener("click", (ev) => { ev.preventDefault(); ev.stopPropagation();
        all.forEach((n) => { if (n.children) TREE[n.id] = a.dataset.all === "1"; }); saveTree(); renderTree(); }));
      $("#lt-body").addEventListener("toggle", (ev) => { const d = ev.target; if (!d.dataset.fold || $("#lt-filter").value.trim()) return;
        if (isOpen(find(d.dataset.fold)) !== d.open) { TREE[d.dataset.fold] = d.open; saveTree(); } }, true);
    }
    const words = $("#lt-filter").value.toLowerCase().split(/\s+/).filter(Boolean);
    const text = (n) => { const o = n.onto && ontoNode(n.onto); return [n.title, n.full, n.book && "§" + n.book.section, o && o.label, ...((o && o.aliases) || [])].join(" ").toLowerCase(); };
    const hit = (n) => { const t = text(n); return words.every((w) => t.includes(w)); };
    const shows = (n) => !words.length || hit(n) || (n.children || []).some(shows);
    const item = (n) => {
      if (!shows(n)) return "";
      const row = `<div class="node ${n.status || ""}${n.type === "root" || (!n.parent) ? " top" : ""}${cur === n.id ? " sel" : ""}" data-id="${n.id}" title="${esc(n.full || n.title)}">
        ${n.num ? `<span class="seq">${esc(n.num)}</span>` : ""}<span class="nm">${esc(n.title)}</span>${mark(n)}</div>`;
      if (!(n.children && n.children.length)) return `<div class="leaf">${row}</div>`;
      const kids = words.length && !n.children.some(shows) ? "" : n.children.map(item).join("");
      return `<details data-fold="${n.id}"${words.length || isOpen(n) ? " open" : ""}><summary class="nodewrap">${row}</summary><div class="kids">${kids}</div></details>`;
    };
    $("#lt-body").innerHTML = CAT.roots.map(item).join("") || '<p class="muted small">No page or concept matches.</p>';
    const sel = $("#leantree .node.sel");
    if (sel && pane && renderTree.shown !== cur) { renderTree.shown = cur;
      const a = sel.getBoundingClientRect(), b = pane.getBoundingClientRect();
      if (a.top < b.top + 60 || a.bottom > b.bottom) pane.scrollTop += a.top - b.top - pane.clientHeight / 2; }
  }

  // ---------------------------------------------------------------- pages
  const bookLink = (n) => (n.book ? `<a href="#page/${n.book.pdf_page}">book §${esc(n.book.section)}</a>` : "");
  const path = (n) => { const p = []; for (let q = n.parent; q; q = q.parent) p.unshift(q.num ? `${q.num} ${q.title}` : q.title); return p.map(esc).join(" / "); };
  const ontoNode = (id) => ONTO.nodes.find((x) => x.id === id);
  const statusChip = (s) => `<span class="badge ${s === "proved" ? "done" : s === "checked" ? "partial" : "planned"}">${esc(s)}</span>`;

  function factsHtml(ids) {
    return ids.map((id) => {
      const o = ontoNode(id);
      if (!o) return "";
      return `<div class="fact"><b>${esc(o.label)}</b> <code>${esc(o.lean || "")}</code> ${statusChip(o.status)}
        ${(o.facts || []).length ? `<ul>${o.facts.map((f) => `<li>${/open/.test(f) ? "○" : "✓"} <code>${esc(f)}</code></li>`).join("")}</ul>` : ""}</div>`;
    }).join("");
  }

  function sourcePane(file) {
    return `<div class="leanfiles">${CAT.library.files.map((f) => `<button data-f="${esc(f)}" class="${f === file ? "on" : ""}">${esc(f)}</button>`).join("")}</div>
      <div class="leancode" id="leancode"></div>`;
  }
  function wireSource(D, file0) {
    let file = file0, range = null;
    const show = async () => {
      const txt = await loadSrc(file);
      const box0 = D.querySelector(".leancode"); if (!box0) return; box0.innerHTML = renderCode(txt, range);
      D.querySelectorAll(".leanfiles button").forEach((b) => b.classList.toggle("on", b.dataset.f === file));
      if (range) {
        const l = box0.querySelector(`.ln[data-ln="${range[0]}"]`), box = box0;
        if (l && box) box.scrollTop = Math.max(0, l.offsetTop - box.clientHeight / 3);
      }
    };
    D.querySelectorAll(".leanfiles button").forEach((b) => b.addEventListener("click", () => { file = b.dataset.f; range = null; show(); }));
    show();
    return { set: async (f, r) => { file = f; range = r; await show(); } };
  }
  function wireSubtabs(D) {
    D.querySelectorAll(".subtabs button").forEach((b) => b.addEventListener("click", () => {
      D.querySelectorAll(".subtabs button").forEach((x) => x.classList.toggle("active", x === b));
      D.querySelectorAll(".subpane").forEach((s) => s.classList.toggle("active", s.dataset.p === b.dataset.p));
      if (b.dataset.p === "sfg" && editor) editor.fit();
    }));
  }
  const tabBar = (tabs) => `<div class="subtabs">${tabs.map(([k, l], i) => `<button data-p="${k}" class="${i ? "" : "active"}">${l}</button>`).join("")}</div>`;
  const header = (n) => `<div class="muted">${path(n)}${n.book ? " · " + bookLink(n) : ""}</div>
      <h2>${esc(n.full || n.title)} ${n.status ? `<span class="badge ${n.status === "done" ? "done" : n.status}">${BADGE[n.status]}</span>` : ""}</h2>`;

  const MATH = {
    primitives: `<div class="mathbox">(z⁻¹x)(n) = x(n − 1) &nbsp;&nbsp; (c·x)(n) = c·x(n) &nbsp;&nbsp; (x + y)(n) = x(n) + y(n)</div>
      <p>Each primitive is a <i>system</i> (signal → signal). Linearity, time invariance and causality are defined once for any system,
      proved for each primitive, and proved to be preserved by cascade and parallel connection, so every structure built from the primitives inherits them.
      Properties are proved for integer samples (ℤ, the fixed-point datapath).</p>`,
    conv: `<div class="mathbox">y(n) = x(n) ∗ h(n) = Σ<sub>k</sub> x(k) h(n − k) &nbsp;&nbsp;(1.1)</div>
      <p>For causal signals the sum runs over k = 0…n. Lean: <code>conv h x n = Σ<sub>k=0</sub><sup>n</sup> h(k)·x(n − k)</code>.
      Proved: convolution is linear, time invariant and causal, and h ∗ δ = h (the system is characterised by its unit-sample response).
      FIR: h of finite duration; IIR: h of infinite duration (§1.2.1).</p>
      <p><b>Convolution is a signal-flow graph</b> (proved, finite-duration case): <code>conv_realizable_by_SFG</code>: if h(k) = 0 for k ≥ M, the
      direct-form SFG with taps h(0)…h(M) has response h ∗ x for every input x (also with the transposed SFG). Not covered: an infinite h, which needs
      an SFG with feedback loops (IIR, rational H(z)); the SFG semantics in Lean does not model loops yet.</p>`,
    fir: `<div class="mathbox">y(n) = Σ<sub>k=0</sub><sup>M−1</sup> b(k) · x(n − k) &nbsp;&nbsp;(1.7)</div>
      <p>Proved: <code>firSpec b = conv (coeffs b)</code>: the M-tap FIR filter is the convolution system whose unit-sample response
      is the finite sequence b(0)…b(M−1). Hence it is LTI and causal, and its impulse response is b. Two structures realise it:
      the direct form (Fig. 1.20 / 1.22a) and the transposed, data-broadcast form (Fig. 1.21 / 1.22b).</p>`,
    form: `<p><b>Direct form</b>, Fig. 1.22(a): source s → t<sub>0</sub> … t<sub>M−1</sub> (delay line, z<sup>−1</sup>), taps t<sub>k</sub> → a<sub>k</sub> with b(k),
      adder chain a<sub>0</sub> → … → a<sub>M−1</sub> → sink y. <b>Transposed form</b>, Fig. 1.22(b): every branch reversed and input/output exchanged
      (<code>SFG.transpose</code>). The input is broadcast to all multipliers and the products are accumulated through the delay line: the
      data-broadcast structure of Fig. 1.21. Both use M multipliers, M − 1 adders and M − 1 registers (register and multiplier counts are proved
      invariant under transposition); the transposed form's critical path is T<sub>M</sub> + T<sub>A</sub> instead of T<sub>M</sub> + (M − 1)T<sub>A</sub>.</p>
      <p><b>Proved for every M ≥ 1 and every input</b>: <code>firDirectSFG_correct</code> and <code>firTransposedSFG_correct</code>, both SFGs compute
      the difference equation (1.7). Direct form, by induction along the chain: tap node t<sub>k</sub> carries x(n − k), adder node a<sub>k</sub> carries
      Σ<sub>i≤k</sub> b(i)x(n − i). Transposed form: every node of the reversed adder chain carries x(n) (the broadcast), and delay-line node t<sub>k</sub>
      carries Σ<sub>i</sub> b(k + i)x(n − i), so t<sub>0</sub> = y(n). <code>transpose_transpose</code> is not used: it is a statement about the graph,
      not its signals. The transposed form also follows from the <a href="#lean/transpose-thm">general transposition theorem</a>: <code>firTransposedSFG_correct'</code>.</p>`,
    algrep: `<p>An <b>algorithm</b> is what is computed: a map from input signals to output signals (<code>DSP.Algorithm := System Int</code>), e.g.
      convolution y = h ∗ x. A <b>representation</b> (block diagram, SFG, DFG; §1.4) is a graph that computes it. <code>SFG.Realizes g A</code> and
      <code>OpDFG.Realizes g A</code> say the graph gives A(x) for every input x. One algorithm has many representations ("various DFGs derived for one
      algorithm", printed p. 37). Proved: <code>fir_sfg_dfg_same_algorithm</code>, the direct-form SFG (Fig. 1.22a) and the DFG (Fig. 1.24a) realize the
      same algorithm, convolution with b; <code>conv_realizable_by_SFG</code> and <code>conv_realizable_by_DFG</code> for every finite-duration h.</p>`,
    firdfg: `<p><b>DFG of the direct-form FIR filter</b>, Fig. 1.24(a) (printed p. 38). Nodes: input x, multipliers m<sub>k</sub> = b(k)· (T<sub>M</sub> u.t.),
      adders A<sub>k</sub> (T<sub>A</sub> u.t.). The delay line becomes edge delays: x → m<sub>k</sub> carries k delays. A<sub>k−1</sub> → A<sub>k</sub> and
      m<sub>k</sub> → A<sub>k</sub> carry none (intra-iteration). The DFG gets an executable data-driven semantics (<code>OpDFG.eval</code>: each node applies its
      operation to the data on its incoming edges, an edge with w delays bringing data from iteration n − w). Proved for every M ≥ 1 and input:
      <code>firDFG_correct</code>, the DFG computes the difference equation (1.7), so <code>conv_realizable_by_DFG</code>.</p>`,
    dfgprec: `<p>A <b>data-flow graph</b> (§1.4.3, printed p. 36): nodes are computations with execution times, edges are data paths with a
      nonnegative number of delays. <b>Data-driven property</b> (p. 37): a node can fire whenever all its input data are available, so a node with no
      input edges can fire at any time, and a node with several input edges fires only after all its precedent nodes have fired. Each edge U → V with
      w delays is a <b>precedence constraint</b>: iteration k of U before iteration k + w of V. It is <b>intra-iteration</b> when w = 0 (same iteration)
      and <b>inter-iteration</b> when w ≥ 1 (an earlier iteration feeds a later one). Example, Fig. 1.23(b): A → B has one delay (inter-iteration),
      B → A has none (intra-iteration).</p>`,
    classes: `<p>Parhi (§1.4.3, printed p. 37): "DFGs, as well as block diagrams, can be used to describe both linear single-rate and nonlinear multirate
      DSP systems"; SFGs only linear ones (p. 35). Linearity and rate are independent, so all four combinations exist, proved in <code>four_classes</code>:
      linear single-rate (FIR filter, gain), linear multirate (decimator y(n) = x(Mn), eq. 1.52; expander, eq. 1.53), nonlinear single-rate (squarer,
      compare–select max(x(n), x(n−1)) of the Viterbi ACS), nonlinear multirate (squarer followed by a decimator). Rate change is witnessed by the loss of
      time invariance: <code>decimate_delay</code> proves the noble identity (Fig. 1.14), M·d delays before the decimator equal d after it.
      The book calls decimation and interpolation "nonlinear operations" (p. 23); in the superposition sense they are linear (proved), but not
      time-invariant, so not LTI.</p>`,
    sfg: `<p>An SFG (§1.4.2) is a set of nodes and directed branches; a branch j → k has transmittance c·z<sup>−d</sup>, a source node injects
      the input, every other node is the sum of its incoming branches. So an adder is a node with several incoming branches, a fan-out (pick-off) point is a node with
      several outgoing branches, and a <b>multiplier is a branch, not a node</b>: a "constant gain multiplier (the output of the edge is a constant multiple of the input
      signal)" (<a href="#page/52">p. 35</a>), with the coefficient as its gain; a delay is a branch with gain z<sup>−1</sup>. (In a DFG, by contrast, multipliers are nodes with time T<sub>M</sub>.) <code>SFG.nodeSignal</code> gives the semantics; <code>SFG.transpose</code>
      is flow-graph reversal: every branch reversed, input and output exchanged, gains and delays kept (printed p. 35). Proved: transposition is an
      involution and keeps the register and multiplier counts, and the <b><a href="#lean/transpose-thm">general transposition theorem</a></b>: every single-input single-output
      SFG whose input is a source and whose output is a sink has the same response as its transpose (<code>transpose_response</code>).</p>`,
    power: `<p><b>Two first-order CMOS formulas</b> (§3.4, <a href="#page/91">p. 74</a>). Propagation delay: "T<sub>pd</sub> = C<sub>charge</sub>V<sub>0</sub> / (k(V<sub>0</sub> − V<sub>t</sub>)<sup>2</sup>) (3.9)
      where C<sub>charge</sub> denotes the capacitance to be charged/discharged in a single clock cycle, i.e., the capacitance along the critical path, V<sub>0</sub> is the supply voltage
      and V<sub>t</sub> is the threshold voltage" (<a href="#lean/c-m_tpd">T<sub>pd</sub></a>). Power: "P = C<sub>total</sub>V<sub>0</sub><sup>2</sup>f (3.10)" (<a href="#lean/c-m_power">dynamic power</a>).
      "(3.9) and (3.10) are based on simple approximations and are appropriate only for a 1st-order analysis."</p>
      <p>In Lean they are functions over the rationals (<code>Rat</code>, in Lean core): <code>LowPower.tpd k C V Vt</code> and <code>LowPower.power Ctot V f</code>.
      The one general fact behind both low-power derivations (<a href="#lean/lowpower">Use for low power</a>):</p>
      <ul><li><code>power_scaled</code>: c times the capacitance at 1/c times the clock, supply βV<sub>0</sub>: P = β<sup>2</sup>·P<sub>seq</sub>. Pipelining is c = 1 (<code>power_pipelined</code>, eq. 3.12),
      L-parallel is c = L (<code>power_parallel</code>, eq. 3.24).</li>
      <li><code>voltage_equation</code>: a circuit with critical-path capacitance C<sub>2</sub> at βV<sub>0</sub> meets ρ times the original delay (C<sub>1</sub>, V<sub>0</sub>) iff
      C<sub>2</sub>β(V<sub>0</sub> − V<sub>t</sub>)<sup>2</sup> = ρC<sub>1</sub>(βV<sub>0</sub> − V<sub>t</sub>)<sup>2</sup>. Pipelining (C<sub>2</sub> = C<sub>1</sub>/M, ρ = 1) gives eq. 3.15 (<code>eq315</code>),
      parallel (C<sub>2</sub> = C<sub>1</sub>, ρ = L) eq. 3.23 (<code>eq323</code>).</li></ul>`,
    rules: `<p><b>Why.</b> An e-graph explorer (egg / egglog) saturates a term with rewrite rules and extracts the cheapest equivalent design; an evolutionary
      search (OpenEvolve) mutates designs. Both are only as trustworthy as their rules. Here every rule is a Lean value carrying its proof, the export is generated
      from those values, and a search result can be checked back in Lean.</p>
      <p><b>Terms.</b> <code>Term</code>: Id, Gain c, Delay d, Conv h (taps), Down M, Up L, Sq (squarer, nonlinear), Ffa fs h (h implemented by the nested fast-FIR stages fs),
      Seq a b (a then b), Par a b (same input, outputs added); <code>Term.eval</code> gives the system Signal → Signal, using the definitions of Primitives, Convolution,
      Multirate and FastFIR. <b>Patterns</b> <code>Pat</code> have variables of five sorts (systems a b c, naturals k m n, integers u v, taps h g, FFA lists fs) and arithmetic in numeric positions.</p>
      <p><b>Rules.</b> <code>structure Rule</code> has lhs, rhs, guards and the field <code>sound : ∀ σ, allOk σ guards = true → (lhs.inst σ).eval = (rhs.inst σ).eval</code>.
      Guards are executable (<code>Guard.ok</code>): linear and time-invariant are decided on the matched term by <code>Term.isLinear</code>, <code>Term.isTI</code>, proved by
      <code>isLinear_sound</code>, <code>isTI_sound</code>; numeric guards are M &gt; 0, M | k; FFA guards say the block size divides the tap count. The proofs use the library theorems:
      cascade associativity, fan-out, distributivity over Par (needs a linear block), gain/delay merging, retiming a delay through a time-invariant block, moving a gain
      through a linear block, convolution commutativity, the noble identities (down: <code>decimate_delay</code>; up: <code>noble_up</code>, new), Down·Down, Up·Up, Up then Down = Id,
      and fast-FIR nesting (<code>nested_correct</code>). <code>down_delay_not_comm</code> shows a guard is needed: z⁻¹ then ↓2 is not ↓2 then z⁻¹.</p>
      <p><b>Certificates.</b> <code>tryAt</code> applies one rule at one position and returns the new term <i>with</i> the proof that it has the same <code>eval</code>
      (a subtype); <code>replay</code> chains steps. The matcher and the position search are untrusted: every match is re-checked by instantiating the pattern and comparing
      terms. <code>replay_sound</code>: whatever replay returns is equivalent to the start.</p>
      <p><b>Export.</b> <code>lake exe dspkb-rules export | egglog | fig318 | selftest | check FILE</code> (<code>RulesMain.lean</code>). The JSON and egglog files
      carry the hash of the Lean sources and of their own content; CI regenerates them and fails on any difference, and the server's health check fails (and the
      auto-deploy rolls back) when the served files do not match the deployed Lean sources or were edited by hand. <code>selftest</code> checks every cost-change
      formula against <code>Term.cost</code> on sampled instances and checks that the example certificates pass and three unsound ones are refused.</p>`,
    fastfir: `<p><b>Is (c) really area-efficient?</b> The book argues from multipliers: "more efficient … in the sense that it requires 6 multipliers as opposed to 8"
      (<a href="#page/97">p. 80</a>), because "an adder has much smaller area and computation time than a multiplier" (<a href="#page/244">p. 229</a>). But (c) has one more adder
      (7 vs 6) and one fewer delay (4 vs 5). With the <a href="#lean/c-m_area">area model</a> A<sub>M</sub>·mults + A<sub>A</sub>·adds + A<sub>R</sub>·delays (<code>Area.lean</code>):
      <code>fig318_area</code>: (c) &lt; (b) ⟺ A<sub>A</sub> &lt; 2A<sub>M</sub> + A<sub>R</sub>. In general (<code>ffa2_vs_plain2</code>) a 2-FFA stage over an inner structure with S sub-filters,
      Ad adders and block size B, with n = N/(2B) taps per sub-filter, is smaller iff 2B·A<sub>A</sub> &lt; S·n·A<sub>M</sub> + S(n − 1)·A<sub>R</sub> + Ad·A<sub>A</sub>; for n ≥ 3 it always is
      (<code>ffa2_always_for_long_filters</code>), and it can lose for short sub-filters with expensive adders (<code>ffa2_can_lose</code>). The "nearly 44 %" of p. 268 is the multiplier
      ratio 1 − 9/16 (<code>ffa22_book_44</code>); in area with 16-bit words it is 42.6 % for N = 16 (<code>ffa22_area_W16</code>). See <a href="#lean/errata">E14</a>.</p>
      <p><b>Fig. 3.18(c)</b>, the area-efficient 2-parallel filter: "requires 6 multipliers as opposed to 8 required by the parallel filter in Fig. 3.18(b)" (<a href="#page/97">p. 80</a>).
      It is the 2-parallel fast FIR algorithm (9.18, <a href="#page/275">p. 261</a>): Y<sub>0</sub> = H<sub>0</sub>X<sub>0</sub> + z<sup>−1</sup>H<sub>1</sub>X<sub>1</sub>, Y<sub>1</sub> = (H<sub>0</sub>+H<sub>1</sub>)(X<sub>0</sub>+X<sub>1</sub>) − H<sub>0</sub>X<sub>0</sub> − H<sub>1</sub>X<sub>1</sub>,
      where H<sub>i</sub>, X<sub>l</sub> are polyphase components and z<sup>−1</sup> is one block delay.</p>
      <h4>One theorem for every fast parallel filter</h4>
      <p>An FFA for block size L is a <a href="#lean/c-ffa_valid">bilinear algorithm</a> (A, B, C): sub-filter s filters the tap mix Σ A(s,i)H<sub>i</sub> with the input mix Σ B(s,l)X<sub>l</sub>,
      and output j is Σ C(j,s,d)·z<sup>−d</sup>·(sub-filter s). It is <i>valid</i> when Σ<sub>s</sub> A·B·C equals the coefficient of H<sub>i</sub>X<sub>l</sub>z<sup>−d</sup> in the plain L-parallel filter; a finite check done by <code>decide</code>.
      <code>ffa_correct</code>: every valid FFA computes y(Lk + j), for <b>every N</b>, every tap sequence and every input.</p>
      <table class="mtab"><tr><th>Structure</th><th>Sub-filters (N/L taps)</th><th>Multipliers</th><th>Lean</th></tr>
      <tr><td>Plain L-parallel (Fig. 3.18(b) for L = 2), any L</td><td>L<sup>2</sup></td><td>L·N</td><td><code>plainFFA_valid</code>, <code>fig318b</code></td></tr>
      <tr><td>2-parallel FFA, Fig. 3.18(c), eq. 9.18</td><td>3</td><td>1.5N (adders 1.5N + 1)</td><td><code>ffa2_correct</code>, <code>fig318c</code>, <code>ffa2_counts</code></td></tr>
      <tr><td>3-parallel FFA, eq. 9.25</td><td>6</td><td>2N</td><td><code>ffa3_correct</code></td></tr>
      <tr><td>L = 2<sup>a</sup>3<sup>b</sup>, nested FFAs (§9.2.2.4)</td><td>3<sup>a</sup>·6<sup>b</sup></td><td>3<sup>a</sup>6<sup>b</sup>·N/L</td><td><code>ffa23_correct</code>, <code>ffa23_mults</code></td></tr>
      <tr><td>Any L: FFAs plus plain steps for other factors (e.g. primes)</td><td>Π M<sub>i</sub></td><td>Π M<sub>i</sub>·N/L</td><td><code>nested_any</code></td></tr></table>
      <p><b>Generalizing up</b>: <code>nested_correct</code> implements each sub-filter of one FFA by the next FFA; correctness composes, so any list of valid FFAs gives an
      (Π L<sub>i</sub>)-parallel N-tap filter. Adders follow eq. 9.36: Σ A<sub>i</sub>(Π<sub>j&lt;i</sub>M<sub>j</sub>)(Π<sub>j&gt;i</sub>L<sub>j</sub>) + ΠM<sub>i</sub>(N/L − 1); <code>example921</code> reproduces Example 9.2.1 (72 multipliers; 96 or 98 adders) and
      <code>ffa4_counts</code> the 4-parallel 9N/4 and 20 + 9(N/4 − 1). The minimum of 2L − 1 products (Winograd, quoted on <a href="#page/274">p. 260</a>) is not formalized; the book's integer 3-FFA uses 6, not 5
      (<a href="#lean/errata">E13</a>).</p>
      <p><b>Generalizing down</b>: the proof uses only that the sub-filter operation is <b>bilinear</b> (linear in the taps and in the input), so the trick applies to any LTI sub-filter or sub-DFG with
      polyphase components, not to nonlinear ones: <code>ffa2_nonlinear_fails</code> runs the 2-FFA with a squaring sub-system, and (H<sub>0</sub>+H<sub>1</sub>)(X<sub>0</sub>+X<sub>1</sub>) − H<sub>0</sub>X<sub>0</sub> − H<sub>1</sub>X<sub>1</sub> gives 6 where the plain structure gives 2.</p>
      <p><b>Connection</b>: the validity identity is the polynomial product of the polyphase components with the top L − 1 terms folded back by one block delay; Parhi (Asilomar 2025, in the project files) shows the same
      fast structures serve fast convolution, polynomial modular multiplication (fold with z = ±1) and pointwise DFT/NTT multiplication. The z = ±1 instance is pending.</p>
      <h4>Example 3.4.3: power</h4>
      <p>Fig. 3.18(c) has C<sub>charge</sub> = C<sub>M</sub> + 4C<sub>A</sub> = 12C<sub>A</sub> (3.35) against 9C<sub>A</sub>, so the general factor is a = 2·9/12 = 1.5 and the quadratic is (3.37) (<code>ex343_is_factor</code>);
      β ∈ (0.74501, 0.74502) (<code>ex343_root</code>), power (55/70)β<sup>2</sup> = 43.61 % (book 43.6 %, <code>ex343_ratio</code>). The book's 2.4585 V and 0.0825 V come from the rounded roots (<a href="#lean/errata">E12</a>).</p>`,
    lowpower: `<p>"There are two main advantages of using pipelining and parallel processing: Higher speed, Lower power" (<a href="#page/91">p. 74</a>). Keep the sample rate and spend the
      speed-up on a lower supply βV<sub>0</sub>; power falls to β<sup>2</sup>·P<sub>seq</sub> (formulas: <a href="#lean/power">Power and delay (CMOS)</a>).</p>
      <table class="mtab"><tr><th></th><th>Pipelining (M levels)</th><th>L-parallel</th></tr>
      <tr><td>Capacitance per clock</td><td>C<sub>charge</sub>/M, C<sub>total</sub> unchanged</td><td>C<sub>charge</sub> unchanged, L·C<sub>total</sub></td></tr>
      <tr><td>Clock</td><td>unchanged</td><td>L·T<sub>seq</sub> (f/L)</td></tr>
      <tr><td>Equation for β</td><td>M(βV<sub>0</sub> − V<sub>t</sub>)<sup>2</sup> = β(V<sub>0</sub> − V<sub>t</sub>)<sup>2</sup> (3.15) <code>eq315</code></td><td>L(βV<sub>0</sub> − V<sub>t</sub>)<sup>2</sup> = β(V<sub>0</sub> − V<sub>t</sub>)<sup>2</sup> (3.23) <code>eq323</code></td></tr>
      <tr><td>Power</td><td>β<sup>2</sup>P<sub>seq</sub> (3.12) <code>power_pipelined</code></td><td>(LC)(βV<sub>0</sub>)<sup>2</sup>(f/L) = β<sup>2</sup>P<sub>seq</sub> (3.24) <code>power_parallel</code></td></tr></table>
      <h4>The power reduction factor</h4>
      <p>Both derivations reduce to one quadratic, <code>betaPoly a V₀ V<sub>t</sub> β</code> = a(βV<sub>0</sub> − V<sub>t</sub>)<sup>2</sup> − β(V<sub>0</sub> − V<sub>t</sub>)<sup>2</sup> = 0,
      with speed-up a = M (pipelining), a = L (parallel), and in general a = ρC<sub>1</sub>/C<sub>2</sub> (<code>general_factor</code>). The <a href="#lean/c-vscale">supply scaling factor β</a> is its feasible root
      (<code>PowerFactor</code>: βV<sub>0</sub> &gt; V<sub>t</sub>); the <a href="#lean/c-powerred">power reduction factor</a> is β<sup>2</sup>.</p>
      <ul><li>Exactly one candidate: <code>betaPoly_at_threshold</code> (&lt; 0 at V<sub>t</sub>/V<sub>0</sub>), <code>betaPoly_at_one</code> (&gt; 0 at 1 when a &gt; 1), <code>powerFactor_unique</code> (at most one feasible root).</li>
      <li><code>powerFactor_pos</code>, <code>powerFactor_lt_one</code>, <code>powerReduction_bounds</code>: 0 &lt; β &lt; 1 and 0 &lt; β<sup>2</sup> &lt; 1 whenever a &gt; 1.</li>
      <li><code>bisect</code> with <code>bisect_invariant</code> and <code>bisect_width</code>: the root is irrational in general, so it is bracketed on [V<sub>t</sub>/V<sub>0</sub>, 1] to width (1 − V<sub>t</sub>/V<sub>0</sub>)/2<sup>n</sup>.</li>
      <li>Example 3.4.1 is a = 2 (<code>ex341_is_factor</code>). Example 3.4.2 is a = 2·9/10 = 1.8, not L = 2, because C<sub>charge</sub> rises from 9C<sub>A</sub> to 10C<sub>A</sub> (<code>ex342_is_factor</code>).</li></ul>
      <h4>On any DFG: charging and total capacitance</h4>
      <p>Give every node of a DFG a capacitance (units of one adder, C<sub>A</sub>). Then
      <a href="#lean/c-c_charge">C<sub>charge</sub></a> ("the capacitance along the critical path", <a href="#page/91">p. 74</a>) is the critical path of the capacitance-weighted graph,
      <code>ChargeCap g cap C := (capGraph g cap).CriticalPath C</code>, and <a href="#lean/c-c_total">C<sub>total</sub></a> is the sum over the nodes, <code>totalCap g cap</code>.
      The clock period is T<sub>pd</sub> of C<sub>charge</sub> (<code>clockPeriod</code>, 3.9) and the power is (3.10) of C<sub>total</sub> (<code>circuitPower</code>).</p>
      <ul><li><code>pipelining_keeps_totalCap</code>, <code>pipelining_chargeCap_le</code>: for every DFG and every cut, cutset pipelining keeps C<sub>total</sub> and never increases C<sub>charge</sub>.</li>
      <li><code>lowPower_same_rate</code>: for any two graphs with equal C<sub>total</sub>, G′ at βV<sub>0</sub> meets G's clock iff C<sub>charge</sub>(G′)β(V<sub>0</sub> − V<sub>t</sub>)<sup>2</sup> = C<sub>charge</sub>(G)(βV<sub>0</sub> − V<sub>t</sub>)<sup>2</sup>, and then P(G′) = β<sup>2</sup>P(G).</li>
      <li><code>lowPower_pipelined_M</code>: if the pipelined graph has C<sub>charge</sub>/M, that condition is eq. 3.15.</li></ul>
      <h4>Delay elements have capacitance too</h4>
      <p>The book's model counts only operators; Problem 3.10 says "Neglect the propagation delay and capacitance of delay elements in calculation of critical path or power consumption" (<a href="#page/103">p. 86</a>),
      and Problem 3.11 adds a latch capacitance per stage (<a href="#page/104">p. 87</a>). With <a href="#lean/c-c_reg">C<sub>R</sub> per delay unit</a> (<code>totalCapR</code> = C<sub>nodes</sub> + C<sub>R</sub>·D; C<sub>R</sub> = 0 is the book):</p>
      <ul><li><code>latchCut_totalCapR</code>: pipelining adds C<sub>R</sub>·|C| (k levels: C<sub>R</sub>·k|C|).</li>
      <li><code>power_with_registers</code>: P′/P = β<sup>2</sup>(1 + C<sub>R</sub>·ΔD/C<sub>total</sub>).</li>
      <li><code>breakEven</code>: saves iff C<sub>R</sub>(β<sup>2</sup>(D + ΔD) − D) &lt; C<sub>nodes</sub>(1 − β<sup>2</sup>). If β<sup>2</sup>(D + ΔD) ≤ D it saves for every C<sub>R</sub> (<code>saves_for_all_CR</code>).</li>
      <li>Example 3.4.1: D goes 2 → 5 (<code>delays_37_38</code>) and β<sup>2</sup>·5 ≈ 1.82 &lt; 2, so Fig. 3.8 saves for every C<sub>R</sub>; the ratio rises from 36.4 % (C<sub>R</sub> = 0) to 42.1 % at C<sub>R</sub> = C<sub>A</sub> (<code>ex341_CR_one</code>) and stays below 91.03 % (<code>ex341_registers</code>).</li></ul>
      <h4>Example 3.4.1 computed on the graphs</h4>
      <table class="mtab"><tr><th></th><th>Fig. 3.7 (<code>g37</code>)</th><th>Fig. 3.8 = latchCut of split Fig. 3.7 (<code>g38</code>)</th><th>Book (<a href="#page/93">p. 76</a>)</th></tr>
      <tr><td>Node capacitances</td><td>×: 5, +: 1</td><td>m1: 3, m2: 2, +: 1</td><td>C<sub>M</sub> = 5C<sub>A</sub>, C<sub>m1</sub> = 3C<sub>A</sub>, C<sub>m2</sub> = 2C<sub>A</sub></td></tr>
      <tr><td>C<sub>charge</sub></td><td>6C<sub>A</sub> (<code>g37_chargeCap</code>)</td><td>3C<sub>A</sub> (<code>g38_chargeCap</code>)</td><td>6C<sub>A</sub> (3.16), 3C<sub>A</sub> (3.17) ✓</td></tr>
      <tr><td>C<sub>total</sub></td><td colspan="2">17C<sub>A</sub> both (<code>totalCap_37_38</code>)</td><td>"does not change" ✓</td></tr>
      <tr><td>Same-clock condition</td><td colspan="2">50β<sup>2</sup> − 31.36β + 0.72 = 0, and P′ = β<sup>2</sup>P (<code>ex341_graph</code>)</td><td>(3.18) ✓</td></tr>
      <tr><td>β</td><td colspan="2">0.60333 &lt; β &lt; 0.60334 (<code>ex341_exact</code>)</td><td>0.6033 ✓</td></tr>
      <tr><td>Supply V = 5β</td><td colspan="2">3.01665 &lt; V &lt; 3.0167 V</td><td>3.0165 V: 5 × the rounded β, 0.0002 V low (<code>ex341_tally</code>)</td></tr>
      <tr><td>Power ratio β<sup>2</sup></td><td colspan="2">36.40 % to 36.41 %</td><td>36.4 % ✓</td></tr>
      <tr><td>Other root</td><td colspan="2">0.0238 &lt; β &lt; 0.0239, below V<sub>t</sub>/V<sub>0</sub> (<code>ex341_other_root</code>)</td><td>0.0239, rejected ✓</td></tr></table>
      <h4>Book examples, reproduced</h4>
      <table class="mtab"><tr><th>Example</th><th>Data</th><th>Equation</th><th>Feasible root (βV<sub>0</sub> &gt; V<sub>t</sub>)</th><th>Power</th></tr>
      <tr><td>3.4.1 (<a href="#page/93">p. 76</a>), Fig. 3.8</td><td>M = 2, V<sub>0</sub> = 5, V<sub>t</sub> = 0.6</td><td>50β<sup>2</sup> − 31.36β + 0.72 = 0 (<code>ex341_quadratic</code>)</td>
        <td>0.6032 &lt; β &lt; 0.6034, V ≈ 3.0165 V (<code>ex341_root</code>)</td><td>36.38–36.41 %, book 36.4 % (<code>ex341_ratio</code>)</td></tr>
      <tr><td>3.4.2 (<a href="#page/96">p. 79</a>), 4-tap, L = 2</td><td>V<sub>0</sub> = 3.3, V<sub>t</sub> = 0.45, C<sub>charge</sub> 9C<sub>A</sub> → 10C<sub>A</sub></td><td>98.01β<sup>2</sup> − 67.3425β + 1.8225 = 0 (<code>ex342_quadratic</code>)</td>
        <td>0.6588 &lt; β &lt; 0.6590, V ≈ 2.174 V (<code>ex342_root</code>)</td><td>43.40–43.43 %, book 43.41 % (<code>ex342_ratio</code>)</td></tr></table>
      <p class="muted">The roots are irrational, so Lean pins them between rationals: any β solving the equation with βV<sub>0</sub> &gt; V<sub>t</sub> lies in the interval (<code>root_between</code>).
      The second root (0.0239, 0.0282) is excluded by βV<sub>0</sub> &gt; V<sub>t</sub>, as in the book. Example 3.4.3 (area-efficient 2-parallel, Fig. 3.18(c)) is pending.</p>`,
    iobound: `<p>Book, <a href="#page/88">p. 71</a>: "Why do we want to duplicate so many copies of the hardware? The answer lies in the fact that there is a fundamental limit to pipelining
      imposed by the input/output (I/O) bottlenecks. … If, for example, output-pad delay plus input-pad delay and the wire delay between the two chips is 8 nsec then
      T<sub>clk</sub> has to be greater than or equal to 8 nsec. If the critical path computation time is less than 8 nsec, then the I/O bound dominates and this system is
      <a href="#lean/c-iobound">communication bounded</a>. … once this has been reached, pipelining can no longer increase the speed. At this point, pipelining can be combined
      with parallel processing to further increase the speed" (Fig. 3.14, <a href="#page/90">p. 73</a>).</p>
      <p><b>Definition.</b> <code>SupportsSamplePeriodIO g L Ts Tio</code>: some clock is feasible for the computation, at least T<sub>io</sub>, and at most L·T<sub>s</sub>.
      <code>CommunicationBounded g Tc Tio</code>: critical path Tc &lt; T<sub>io</sub>.</p>
      <table class="mtab"><tr><th>Statement</th><th>Lean</th></tr>
      <tr><td>T<sub>s</sub> is reachable with block size L iff max(CP, T<sub>io</sub>) ≤ L·T<sub>s</sub></td><td><code>supportsIO_iff</code></td></tr>
      <tr><td>Pipelining alone (L = 1): T<sub>s</sub> ≥ T<sub>io</sub>, however short the critical path becomes</td><td><code>pipelining_io_limit</code></td></tr>
      <tr><td>Parallel: T<sub>s</sub> = max(CP, T<sub>io</sub>)/L is reachable, below T<sub>io</sub> for L ≥ 2</td><td><code>parallel_io</code></td></tr>
      <tr><td>Example, T<sub>io</sub> = 8 u.t.: Fig. 3.8 (CP 6) is communication bounded and reaches only T<sub>s</sub> = 8; Fig. 3.10 (L = 3, CP 14) reaches T<sub>s</sub> = 5</td><td><code>io_example</code></td></tr></table>
      <p class="muted">Combining both (Fig. 3.15, eq. 3.8: T<sub>s</sub> = T<sub>clk</sub>/(LM)) is pending in Lean.</p>`,
    converters: `<p><b>What the figures show.</b> Fig. 3.11 (<a href="#page/89">p. 72</a>) is a complete parallel system with block size 4: serial-to-parallel converter, MIMO system at clock T,
      parallel-to-serial converter, samples every T/4. In Fig. 3.12 (S/P) and Fig. 3.13 (P/S, <a href="#page/90">p. 73</a>) every switch is marked <b>T</b>: it closes once per block clock.
      The four switches of a converter share one dashed control line, marked <b>4k + 3</b> (S/P) or <b>4k</b> (P/S): they close in the same instant. The book's text does not name them;
      here a <a href="#lean/c-toggle">toggle switch</a> with period L and phase φ passes x(n) at n = Lk + φ (<code>ToggleSwitch</code>), and a <b>switch group</b> is L switches on one control
      (<code>switchGroup</code>).</p>
      <table class="mtab"><tr><th>Converter</th><th>Structure</th><th>Proved</th></tr>
      <tr><td>Serial-to-parallel (Fig. 3.12)</td><td>delay line x(n), x(n − 1), …, x(n − L + 1) at the sample rate; switch group closing at n = Lk + L − 1; line i takes tap L − 1 − i</td>
        <td><code>s2pSwitch_eq</code>: line i = x(Lk + i), i.e. <code>toBlocks</code></td></tr>
      <tr><td>Parallel-to-serial (Fig. 3.13)</td><td>switch group closing at n = Lk loads y(Lk + 1), …, y(Lk + L − 1) into a shift register (a 0 enters at the end) and passes y(Lk)</td>
        <td><code>p2sSwitch_eq</code>: sample Lk + i is y(Lk + i), i.e. <code>fromBlocks</code></td></tr>
      <tr><td>Fig. 3.11 end to end</td><td>block k is complete only at n = Lk + L − 1, but the P/S group starts emitting it at n = Lk, so one block delay sits between them</td>
        <td><code>complete_system</code>: the whole system is the SISO system delayed by L samples</td></tr></table>`,
    block: `<p><b>Words first.</b> The book uses <i>parallel processing</i> and <i>block processing</i> for the same thing: "Parallel processing systems are also
      referred to as block processing systems" (<a href="#page/87">p. 70</a>). It also says "parallel processing and pipelining techniques are
      <a href="#lean/c-duality">duals</a> of each other, and if a computation can be pipelined, it can also be processed in parallel" (<a href="#page/86">p. 69</a>).
      Chapter 5 gets a J-parallel structure for any DFG by <a href="#lean/c-unfold">unfolding</a>, and Chapter 10 does recursive filters with
      <a href="#lean/c-lookahead">look-ahead</a>. Two different questions hide here: (a) <i>can</i> a system be written as an L-input L-output system? Always
      (<code>blocked_correct</code>). (b) Can that block system be <i>built</i> from block delays, with finite hardware? That depends on the system:</p>
      <table class="mtab"><tr><th>System</th><th>L-parallel structure from block delays?</th><th>Lean</th></tr>
      <tr><td>any SISO system, abstractly</td><td>block delays work iff S commutes with an L-sample delay (<a href="#lean/c-tiby">L-periodic time invariance</a>)</td><td><code>blocked_timeInvariant_iff</code></td></tr>
      <tr><td>time-invariant, linear <i>or nonlinear</i></td><td>yes, every L</td><td><code>blocked_timeInvariant</code></td></tr>
      <tr><td>periodically time-varying, e.g. y(n) = (−1)<sup>n</sup>x(n)</td><td>only when the period divides L (L = 2 yes, L = 1 no)</td><td><code>modulator_by2</code>, <code>modulator_not_by1</code></td></tr>
      <tr><td>FIR = finite convolution</td><td>yes, L·M multipliers per clock</td><td><code>blockFIR_correct</code></td></tr>
      <tr><td><a href="#lean/c-finmem">finite memory</a>, f(x(n), …, x(n − M + 1)), nonlinear allowed (max, median, Volterra)</td><td>yes, L copies of f, same block delays</td><td><code>blockFM_correct</code>, <code>blockMax_correct</code></td></tr>
      <tr><td>infinite convolution (IIR as a convolution)</td><td>correct, but phase i of block k needs Lk + i + 1 taps: no finite structure</td><td><code>blockConv_correct</code></td></tr>
      <tr><td>first-order IIR y(n + 1) = a·y(n) + u(n)</td><td>yes, by look-ahead: y(n + L) = a<sup>L</sup>y(n) + Σ a<sup>L−1−r</sup>u(n + r) (eq. 10.51, <a href="#page/353">p. 340</a>), one block delay in the loop</td><td><code>iir1_lookahead</code>, <code>blockIIR1_correct</code></td></tr>
      <tr><td><b>any DFG</b>: loops, any delays, nonlinear nodes</td><td>yes, by J-unfolding (<a href="#page/137">p. 121</a>); behaviours correspond one-to-one</td><td><code>unfold_sol</code>, <code>fold_sol</code>, <code>unfold_determinate</code></td></tr>
      <tr><td>multirate (decimators, expanders)</td><td>not covered yet: input and output blocks differ in size</td><td>—</td></tr></table>
      <p><b>One identity behind all of it</b> (<code>blockTap</code>): sample x(Lk + i − j) is input line (i − j) mod L, ⌈(j − i)/L⌉ block delays back. The
      <a href="#lean/c-polyphase">polyphase</a> reading (<code>blockDelay_polyphase</code>, <code>inPhase_polyphase</code>): tap j = Lm + r of output phase i reads line
      (i − r) mod L with m + [r > i] block delays, so grouping taps by r gives the pseudo-circulant matrix: H<sub>i−p</sub> for p ≤ i, z<sub>B</sub><sup>−1</sup>H<sub>L+i−p</sub> for p &gt; i.</p>
      <p><b>Unfolding in Lean.</b> A <a href="#lean/c-gdfg">general DFG</a> gives each node its incoming edges (source, delays) and a node function; a behaviour is one
      signal per node satisfying all node equations. <code>GDFG.unfold</code> makes copy q of V read copy <code>inPhase J q w</code> of U through
      <code>blockDelay J q w</code> delays, which is the book's rule U<sub>i</sub> → V<sub>(i+w)%J</sub> with ⌊(i + w)/J⌋ delays (<code>unfold_edge_book</code>).
      Property 5.3.1, "Unfolding preserves the number of delays in a DFG" (<a href="#page/140">p. 124</a>), is <code>unfold_delays</code>.
      Unfolding cannot beat the iteration bound (Property 5.3.3, J·T∞ per clock); look-ahead changes the recursion itself (the pole a becomes a<sup>L</sup>), which is
      why the book treats recursive filters separately.</p>
      <p class="muted">Pending: higher-order IIR and scattered look-ahead, multirate blocking, the critical-path and iteration-bound properties of unfolding (Property 5.3.3, 5.4.1),
      fast parallel FIR (Ch. 9).</p>`,
    parallel: `<p><b>SISO → MIMO.</b> Book, §3.3.1 (<a href="#page/87">p. 70</a>): "To obtain a parallel processing structure, the SISO system must be converted
      into a MIMO (multiple-input multiple-output) system", e.g. with L = 3, y(3k) = ax(3k) + bx(3k − 1) + cx(3k − 2), y(3k + 1) = ax(3k + 1) + bx(3k) + cx(3k − 1),
      y(3k + 2) = ax(3k + 2) + bx(3k + 1) + cx(3k) (eq. 3.5). "Placing a latch at any line produces an effective delay of L clock cycles at the sample
      rate. Each delay element is referred to as a block delay (also referred to as L-slow)."</p>
      <p><b>Lean, for every L ≥ 1.</b> A <a href="#lean/c-s2p">serial-to-parallel converter</a> <code>toBlocks L x i k = x(Lk + i)</code> and a parallel-to-serial converter
      <code>fromBlocks L Y n = Y (n mod L) (n / L)</code> are inverse (<code>fromBlocks_toBlocks</code>, <code>toBlocks_fromBlocks</code>), so <i>any</i> SISO system S equals
      its blocked MIMO version (<code>blocked_correct</code>). The real content is the realization: <code>blockFIR b L</code> computes output phase i at clock k as
      Σ<sub>j</sub> b<sub>j</sub> · X<sub>p</sub>(k − d) with block delay d = ⌈(j − i)/L⌉ = (j + L − 1 − i)/L and input phase p = i + L·d − j, i.e. only latches on the L lines,
      never a sample-rate delay. <b><code>blockFIR_correct</code></b>: for every L ≥ 1, every coefficient list and every input,
      fromBlocks L (blockFIR b L (toBlocks L x)) = FIR b x.</p>
      <h4>Property bounds proved on the way</h4>
      <table class="mtab"><tr><th>Property</th><th>L-parallel M-tap FIR</th><th>Lean</th></tr>
      <tr><td>Function</td><td>the same FIR, for every L</td><td><code>blockFIR_correct</code></td></tr>
      <tr><td>Multipliers</td><td>L·M per clock, i.e. M per sample (no saving, no loss)</td><td><code>blockMults_per_sample</code></td></tr>
      <tr><td>Adders</td><td>L·(M − 1) per clock, i.e. M − 1 per sample</td><td><code>blockAdds_per_sample</code></td></tr>
      <tr><td>Block delays</td><td>each ≤ ⌈(M − 1)/L⌉ = (M − 1 + L − 1)/L clocks</td><td><code>blockDelay_le</code></td></tr>
      <tr><td>Critical path</td><td>unchanged: T<sub>clk</sub> ≥ T<sub>M</sub> + 2T<sub>A</sub> for M = 3 (eq. 3.6, <a href="#page/88">p. 71</a>)</td><td><code>fig310_cp</code></td></tr>
      <tr><td>Sample period</td><td>T<sub>sample</sub> = T<sub>clk</sub>/L (eq. 3.7), effective critical path (T<sub>c</sub>, L)</td><td><code>fig310_effective</code>, <code>fig310_samplePeriod</code></td></tr>
      <tr><td>Throughput</td><td>×L at the same clock: with T<sub>M</sub> = 10, T<sub>A</sub> = 2, T<sub>sample</sub> = 5 works in parallel, not serially</td><td><code>fig310_throughput</code></td></tr></table>
      <h4><a href="#lean/c-fig310">Fig. 3.10</a> (<a href="#page/88">p. 71</a>), L = 3, M = 3</h4>
      <p><code>fig310</code> is the DFG of the figure: 3 input lines, 9 multipliers, 6 adders, delays x(3k − 1), x(3k − 2) as block delays (3 edge delays, 2 registers when
      shared). <code>fig310_blockDelays</code> checks that each of its delays and input lines is exactly <code>blockDelay</code>/<code>inPhase</code> of <code>blockFIR</code>,
      so the figure is an instance of the general theorem; <code>fig310_counts</code> gives 9 = L·M and 6 = L·(M − 1). The book's caveat: "in a parallel system
      T<sub>clk</sub> ≠ T<sub>sample</sub> whereas in a pipelined system T<sub>clk</sub> = T<sub>sample</sub>" (<a href="#page/88">p. 71</a>).</p>
      <p class="muted">Not yet in Lean: the latency of the converters (Fig. 3.12–3.13), and fast (reduced-complexity) parallel FIR (Ch. 9), which beats L·M multipliers per clock.</p>`,
    finegrain: `<p><b>T<sub>M</sub> and T<sub>A</sub>.</b> "T<sub>M</sub> is the time taken for multiplication and T<sub>A</sub> is time needed for addition operation"
      (<a href="#page/81">p. 64</a>). In a DFG they are the execution times of multiplier and adder nodes, in normalized units of time, u.t.
      (<a href="#page/53">p. 36</a>); Lean: <code>DFG.time</code>. See <a href="#lean/c-t_m">T<sub>M</sub></a> and <a href="#lean/c-t_a">T<sub>A</sub></a>.</p>
      <p><b>Fine-grain pipelining</b> (§3.2.2, <a href="#page/86">p. 69</a>): "Let T<sub>M</sub> = 10 units and T<sub>A</sub> = 2 units, and the desired clock period be
      (T<sub>M</sub> + T<sub>A</sub>)/2, i.e., 6 units. In this case the multiplier is broken into 2 smaller units with processing times of 6 units and 4 units,
      respectively. Now by placing the latches on the horizontal cutset across the multiplier, the desired clock speed can be achieved."</p>
      <p>In Lean it is two steps: (1) <b>split</b> an operator node (function f, time T) into a chain m1 → m2 with f = f<sub>2</sub> ∘ f<sub>1</sub> and T = T<sub>1</sub> + T<sub>2</sub>;
      (2) <b>pipeline</b> on a feed-forward cutset that crosses the chain (<a href="#lean/cutset">Cutsets and pipelining</a>, <code>FnDFG.latchCut_response</code>). So fine-grain pipelining is ordinary
      cutset pipelining after a node split.</p>
      <table class="mtab"><tr><th></th><th>Graph</th><th>Function (every a, b, c, every input)</th><th>Critical path (T<sub>M</sub> = 10, T<sub>A</sub> = 2)</th></tr>
      <tr><td>Fig. 3.7</td><td>data-broadcast FIR</td><td>a·x(n) + b·x(n − 1) + c·x(n − 2) (<code>fig37_response</code>)</td><td>12 = T<sub>M</sub> + T<sub>A</sub> (<code>fig37_cp</code>)</td></tr>
      <tr><td>split only</td><td>each × as m1 (6) → m2 (4), no latch</td><td>the same, for any split q ∘ p = × coefficient (<code>fig38Split_response</code>)</td><td>still 12 (<code>fig38Split_cp</code>): splitting alone does not help</td></tr>
      <tr><td><a href="#lean/c-fig38">Fig. 3.8</a></td><td>latches on the horizontal cutset m1 → m2</td><td>the same, one sample later (<code>fig38_response</code>)</td><td><b>6</b> = (T<sub>M</sub> + T<sub>A</sub>)/2 (<code>fig38_cp</code>); T<sub>sample</sub> ≥ 6 (<code>fig38_samplePeriod</code>)</td></tr></table>
      <p class="muted">The book does not say how the multiplier is split inside (bit-level, partial products); the theorem holds for any split whose second stage maps 0 to 0,
      e.g. the trivial one in <code>fig38_response_example</code>. The book also warns that bit-level fine-grain pipelining "may not be desirable, since the hardware
      overhead and the latency increase due to latches may be significant" (<a href="#page/91">p. 74</a>).</p>`,
    cutset: `<p><b>Definitions.</b> Book, <a href="#page/83">p. 66</a>: "<i>Cutset</i>: A cutset is a set of edges of a graph such that if these edges are
      removed from the graph, the graph becomes disjoint. <i>Feed-forward Cutset</i>: A cutset is called a feed-forward cutset if the data move in the
      forward direction on all the edges of the cutset." Chapter 4 says the same on DFGs (<a href="#page/113">p. 97</a>): "a set of edges that can be removed
      from the graph to create 2 disconnected subgraphs" G<sub>1</sub>, G<sub>2</sub>, and a feed-forward cutset has "no edges in the cutset from the subgraph
      G<sub>2</sub> to the subgraph G<sub>1</sub>" (<a href="#page/115">p. 99</a>).</p>
      <p><b>SFG or DFG?</b> Both. A cutset uses only the nodes and the direction of the edges, not what the edges compute, so the definition is the same on an
      SFG (branches) and on a DFG (edges); Lean has <code>SFG.cutset</code> and <code>DFG.cutset</code>. The book uses it on an SFG in Example 3.2.1 and on DFGs
      for retiming in Ch. 4. What the cutset is <i>for</i> splits by level: that latches keep the function needs the signal semantics (an SFG theorem, below);
      that the critical path gets shorter needs node times (a DFG statement).</p>
      <table class="mtab"><tr><th>Concept</th><th>Lean</th><th>Meaning</th></tr>
      <tr><td><a href="#lean/c-cutset">Cut</a></td><td><code>IsCut g S</code></td><td>a node set S = G<sub>1</sub>, non-empty, and missing some node (G<sub>2</sub> = the rest)</td></tr>
      <tr><td><a href="#lean/c-cutset">Cutset</a></td><td><code>cutset g S</code></td><td>the edges with exactly one end in S. <code>cutset_removed_disjoint</code>: removing them leaves no edge between S and the rest</td></tr>
      <tr><td><a href="#lean/c-ffcutset">Feed-forward cutset</a></td><td><code>FeedForward g S</code></td><td>no edge enters S from outside; <code>feedForward_iff</code>: every cutset edge goes S → rest</td></tr>
      <tr><td><a href="#lean/c-pipeline">Pipelining</a></td><td><code>latchCut g S</code></td><td>one latch (z<sup>−1</sup>) on every cutset edge</td></tr></table>
      <h4>Theorem (proved for every SFG)</h4>
      <p><code>latchCut_response</code>: if S is a feed-forward cut with the input in S and the output outside, then after one latch on every cutset edge the output is
      the old output delayed by one sample, for every input. This is the book's "We can arbitrarily place latches on a feed-forward cutset … without affecting
      the functionality" and "the number of delay elements in any path from the input to the output is increased by 1" (<a href="#page/85">p. 68</a>).
      Node by node (<code>latchCut_nodeSignal</code>): nodes in S keep their signal, nodes outside are delayed by 1. Proof: induction on the node signal; an edge
      into a node outside S either crosses the cut (gains the latch) or starts outside S (its source is already delayed), so each term gains exactly one delay;
      an edge into S cannot start outside S because the cut is feed-forward.</p>
      <h4>Example 3.2.1, <a href="#lean/c-fig34">Fig. 3.4</a> (<a href="#page/84">p. 67</a>)</h4>
      <p>Nodes A<sub>1</sub> … A<sub>6</sub>, 1 u.t. each; edges A₁→A₂, A₁→A₃ (D), A₂→A₄ (D), A₃→A₄, A₃→A₅, A₅→A₄, A₄→A₆, A₅→A₆. The dashed line is the cut
      S = {A₁, A₃, A₅}; its cutset is {A₁→A₂, A₃→A₄, A₅→A₄, A₅→A₆} (<code>fig34_cutset</code>), all forward (<code>fig34_feedForward</code>).</p>
      <table class="mtab"><tr><th></th><th>Latches</th><th>Critical path</th><th>Impulse response</th><th>Valid?</th></tr>
      <tr><td>(a) original</td><td>none</td><td>4 u.t., A₃→A₅→A₄→A₆ (<code>fig34_criticalPath</code>)</td><td>4δ(n−1)</td><td>reference</td></tr>
      <tr><td>(b)</td><td>3 of the 4 cutset edges (A₁→A₂ left out)</td><td>2 u.t. (<code>fig34b_criticalPath</code>)</td><td>δ(n−1) + 3δ(n−2)</td><td><b>no</b>: not (a) delayed by any k (<code>fig34b_invalid</code>); the book: "the functionality has been changed"</td></tr>
      <tr><td>(c)</td><td>all 4 cutset edges</td><td>2 u.t. (<code>fig34c_criticalPath</code>)</td><td>4δ(n−2)</td><td><b>yes</b>: (a) delayed by 1 for every input (<code>fig34c_response</code>)</td></tr>
      <tr><td>cut {A₁, A₂, A₄}</td><td>all 4 edges of a cut that is <i>not</i> feed-forward</td><td></td><td>2δ(n−2) + 2δ(n−4)</td><td><b>no</b> (<code>fig34_backCut_invalid</code>): the feed-forward condition is needed</td></tr></table>
      <h4>Which side of the cut does the gain go? Does it matter?</h4>
      <p>A cut crosses edges, so the question is where a multiplier sits relative to the crossed edge.</p>
      <ul><li><b>SFG:</b> the multiplier <i>is</i> the edge (gain c on the branch). A cut through that branch adds z<sup>−1</sup> to the same branch, giving c·z<sup>−1</sup>,
        and c·z<sup>−1</sup> = z<sup>−1</sup>·c (<code>gain_latch_comm</code>): the latch before or after the gain is the same signal. So in an SFG there is no "side".</li>
      <li><b>DFG:</b> the multiplier is a <i>node</i>, so the cut puts it on one side. If it is outside S, the latch lands on its input; if inside S, on its output.
        <b>The function is the same either way</b> (<code>memoryless_latch_comm</code>: a latch moves through any memoryless node f with f(0) = 0, nonlinear
        included), and <code>FnDFG.latchCut_response</code> proves feed-forward pipelining for DFGs with such nodes. The one exception is a node with f(0) ≠ 0:
        a new latch starts at 0, so a latch before "a + 1" outputs 1 at n = 0 but a latch after it outputs 0 (<code>latch_offset_counterexample</code>).</li>
      <li><b>Timing does depend on the side.</b> Example y(n) = 3x(n) + x(n − 1), T<sub>M</sub> = 2, T<sub>A</sub> = 1, critical path ×3 → + = 3 u.t. (<code>whichSide_cp</code>).
        Latch on the multiplier's input: the path ×3 → + is not split, still 3 u.t. (<code>whichSide_before_cp</code>). Latch on its output: the path is split,
        2 u.t. (<code>whichSide_after_cp</code>). Both compute y(n − 1) (<code>whichSide_before_response</code>, <code>whichSide_after_response</code>).</li></ul>
      <p>So the SFG answers "is this pipelining correct?", and the DFG answers "how much faster is it?". That is why the cutset is defined on both.</p>
      <h4><a href="#lean/c-fig33">Fig. 3.3</a>, the pipelined FIR, and variants of its cut (<a href="#page/82">p. 65</a>)</h4>
      <p>y(n) = a·x(n) + b·x(n − 1) + c·x(n − 2) as a DFG: x, multipliers ×a, ×b, ×c (T<sub>M</sub> = 2), adder 1 and adder 2 (T<sub>A</sub> = 1). The delay line is carried by
      edge weights: x → ×b has 1 delay, x → ×c has 2. Every row is proved for all a, b, c and every input unless marked.</p>
      <table class="mtab"><tr><th>Cut</th><th>Latches</th><th>Function</th><th>Critical path</th></tr>
      <tr><td>none</td><td>–</td><td>y(n)</td><td>4 = T<sub>M</sub> + 2T<sub>A</sub> (<code>fig33_cp</code>)</td></tr>
      <tr><td><b>book</b>: S = {x, ×a, ×b, adder 1}</td><td>x → ×c (after its 2 delays), adder 1 → adder 2</td><td>y(n − 1) (<code>fig33_book_response</code>)</td><td>3 = T<sub>M</sub> + T<sub>A</sub> (<code>fig33_book_cp</code>)</td></tr>
      <tr><td>same, latch drawn <i>before</i> the existing 2 delays on x → ×c</td><td>same edge, weight 2 + 1 = 3</td><td colspan="2">identical circuit: delays on one edge have no order (<code>latch_delay_comm</code>)</td></tr>
      <tr><td>×c moved to S</td><td>×c → adder 2, adder 1 → adder 2</td><td>y(n − 1) (<code>fig33_afterMul_response</code>)</td><td>3 (<code>fig33_afterMul_cp</code>)</td></tr>
      <tr><td>at the input: S = {x}</td><td>x → ×a, x → ×b, x → ×c</td><td>y(n − 1) (<code>fig33_input_response</code>)</td><td>4, no gain (<code>fig33_input_cp</code>): the long path ×a → adder 1 → adder 2 is not split</td></tr>
      <tr><td>latch in the delay line <i>before the first D</i> (upstream of the b tap), plus adder 1 → adder 2</td><td>x → ×b, x → ×c, adder 1 → adder 2</td>
        <td><b>wrong</b>: a·x(n − 1) + (b + c)·x(n − 3) (a, b, c = 1, 2, 3: <code>fig33_upstream_invalid</code>)</td><td>–</td></tr></table>
      <p>Why the last one fails: putting the latch before the first D also delays the b tap, but adder 1 (which adds the b product) is on the undelayed side. A dashed
      line for it would have to cross ×b → adder 1 <i>backwards</i>, so it is not a feed-forward cutset (<code>fig33_upstream_not_feedForward</code>). Moving the
      latch along the delay line is fine only while it stays past every tap that feeds the left side.</p>
      <p class="muted">Next: k latches per cutset edge, and cutset retiming (Ch. 4), where delays are also removed from G<sub>2</sub> → G<sub>1</sub> edges.</p>`,
    timing: `<p>Chapter 3 opens with the 3-tap direct-form FIR of Fig. 3.1 (printed <a href="#page/80">p. 63</a>–<a href="#page/81">64</a>):
      "the critical path or the minimum time required for processing a new sample is limited by 1 multiply and 2 add times … the sample period
      (T<sub>sample</sub>) is given by T<sub>sample</sub> ≥ T<sub>M</sub> + 2T<sub>A</sub> (3.2). Therefore, the sampling frequency (f<sub>sample</sub>)
      (also referred to as the throughput or the iteration rate) is given by f<sub>sample</sub> ≤ 1/(T<sub>M</sub> + 2T<sub>A</sub>) (3.3)."
      The critical path itself is defined on <a href="#page/48">p. 31</a>–<a href="#page/49">32</a>: "The critical path of a combinational logic circuit
      is defined as the longest path between inputs and outputs, where the length of a path is proportional to its computation time. DSP systems generally
      are implemented using sequential circuits, where the critical path is defined as the longest path between any two storage elements (or delay elements).
      The critical path computation time determines the minimum feasible clock period."</p>
      <p>So a path has two kinds of ends: it starts at an input x(n) or at the output of a delay, and it ends at an output y(n) or at the input of a delay
      (the input and output ports stand for the registers outside the filter). In Lean every delay-free path counts (<code>DelayFreePath</code>), and I/O
      ports take 0 u.t., so adding them never changes the value; <code>CriticalPath.extend_zero</code> proves that a zero-time port can be added at either
      end. The analyzer and the red path in the graph views always show the <i>whole</i> path, from x(n) or a register to y(n) or a register
      (<code>fig31_criticalPath_io</code>: in Fig. 3.1 that is x(n) → × b(0) → the whole adder chain → y(n)).</p>
      <p class="muted">All times are natural numbers of time units (u.t.). An architecture that produces L outputs per clock of period T<sub>clk</sub>
      has T<sub>sample</sub> = T<sub>clk</sub>/L (eq. 3.7, <a href="#page/88">p. 71</a>). To avoid rationals, "T<sub>clk</sub>/L ≤ T<sub>s</sub>" is written
      T<sub>clk</sub> ≤ L·T<sub>s</sub>.</p>
      <table class="mtab"><tr><th>Concept</th><th>Lean definition</th><th>Meaning</th></tr>
      <tr><td>Delay-free path</td><td><code>DelayFreePath g p</code></td><td>consecutive nodes joined by edges with no delay (no register between them)</td></tr>
      <tr><td>Feasible clock</td><td><code>ClockFeasible g T</code></td><td>every delay-free path computes within T (Σ node times ≤ T)</td></tr>
      <tr><td><a href="#lean/c-m_cp">Critical path</a></td><td><code>CriticalPath g T</code></td><td>T is feasible and some delay-free path takes exactly T; so it is the minimum clock period (<code>CriticalPath.min_clock</code>, <code>unique</code>)</td></tr>
      <tr><td><a href="#lean/c-m_rate">T<sub>sample</sub></a></td><td><code>SupportsSamplePeriod g L Ts</code></td><td>some feasible T<sub>clk</sub> has T<sub>clk</sub>/L ≤ T<sub>s</sub> (eq. 3.2 for L = 1)</td></tr>
      <tr><td><a href="#lean/c-m_rate">f<sub>sample</sub></a></td><td><code>SupportsRate g L s u</code></td><td>rate s/u ≤ L/T<sub>clk</sub> for a feasible clock (eq. 3.3); <code>supportsSamplePeriod_iff_rate</code>: (3.2) ⇔ (3.3)</td></tr>
      <tr><td><a href="#lean/c-m_effcp">Effective critical path</a></td><td><code>EffectiveCriticalPath g L Tc</code></td><td>critical path Tc with L outputs per clock: effective critical path Tc/L, the smallest supported T<sub>sample</sub> (<code>supports_iff</code>)</td></tr>
      </table>
      <h4>Results (all proved, no sorry)</h4>
      <ul><li><b><a href="#lean/c-fig31">Fig. 3.1</a> for every M ≥ 2</b>: <code>fig31_criticalPath</code>, the critical path of the direct-form M-tap FIR is
        T<sub>M</sub> + (M − 1)·T<sub>A</sub> (multiplier b(0) followed by the whole adder chain). So <code>fig31_samplePeriod</code>: the direct form "can only be used
        when (3.2) is satisfied", i.e. exactly when T<sub>sample</sub> ≥ T<sub>M</sub> + (M − 1)T<sub>A</sub>; <code>fig31_rate</code> is the f<sub>sample</sub> form, and
        <code>fig31_three_tap</code> is the book's M = 3 case T<sub>sample</sub> ≥ T<sub>M</sub> + 2T<sub>A</sub>.</li>
      <li><b><a href="#lean/c-fig32">Fig. 3.2</a></b> (<a href="#page/81">p. 64</a>), "the effective critical path can be reduced by using either pipelining or parallel processing":
        (a) two adders in series, critical path 2T<sub>A</sub>, T<sub>sample</sub> ≥ 2T<sub>A</sub>; (b) 2-level pipelined, critical path T<sub>A</sub>, T<sub>sample</sub> ≥ T<sub>A</sub>;
        (c) 2-level parallel, critical path still 2T<sub>A</sub> but L = 2, effective 2T<sub>A</sub>/2, T<sub>sample</sub> ≥ T<sub>A</sub>.
        <code>fig32_pipeline_eq_parallel</code>: (b) and (c) support exactly the same sample periods, an instance of <code>EffectiveCriticalPath.same_rate</code>
        (equal fractions Tc/L give equal rates).</li></ul>
      <p class="muted">Proof method: an arrival-time labelling (<code>clockFeasible_of_arrival</code>): if arr(v) ≥ arr(u) + t(v) on every delay-free edge and arr ≤ B, every
      delay-free path takes at most B. For Fig. 3.1, arr = 0 at x, T<sub>M</sub> at each multiplier, T<sub>M</sub> + k·T<sub>A</sub> at adder A<sub>k</sub>. Next: pipelining
      and L-parallel processing as general Lean transformations (feed-forward cutset, block FIR), with Fig. 3.3 and the 3-parallel FIR.</p>`,
    tmetrics: `<p>Transposition keeps every branch with its gain and delay and only flips its direction (printed <a href="#page/52">p. 35</a>).
      So multipliers and delays stay on the same branches. Adders move: a node with k incoming branches is k − 1 two-input adders
      (<a href="#page/52">p. 35</a>: "adders and multipliers can be described by a node with multiple incoming edges and one outgoing edge"), and after reversal a node's incoming branches are its old outgoing
      ones. Fan-out (pick-off) points become sum points, and sum points become fan-out points (<code>adderCount_transpose</code>).</p>
      <p class="muted">Notation: G is an SFG, Gᵀ its transpose. E = number of branches, V = number of nodes. A source is a node with no incoming branch and
      a sink is a node with no outgoing branch. T<sub>M</sub>, T<sub>A</sub> are the times of one multiplication and one addition. "Book" links open the
      scanned page (printed page number, pdf page in the link). Each metric name opens its concept page.</p>
      <table class="mtab"><tr><th>Metric</th><th>Definition (source)</th><th>What transposition does</th><th>How we know</th></tr>
      <tr><td><a href="#lean/c-m_ops">Multipliers</a></td><td>Multiplications in one iteration; in an SFG, branches whose gain is not 1. Book: one iteration of the 3-tap FIR does "3 multiplications and 2 additions" (<a href="#page/48">p. 31</a>).</td>
        <td>Unchanged. Every gain stays on its branch.</td><td>Proved for every SFG: <code>multiplierCount_transpose</code></td></tr>
      <tr><td><a href="#lean/c-m_ops">Adders</a></td><td>Two-input additions per iteration: Σ over nodes of max(in-degree − 1, 0) (<a href="#page/52">p. 35</a>).</td>
        <td>Changes by exactly <b>#sinks − #sources</b>. For an SFG where every node lies on a path from input to output (one source, one sink) the change is
        <b>0</b>. Every FIR filter is such an SFG, for every M.</td><td>Proved for every SFG: <code>adderCount_transpose_change</code>, <code>adderCount_transpose_trim</code>, <code>fir_adderCount_transpose</code></td></tr>
      <tr><td><a href="#lean/c-m_ops">Operation count</a> (multipliers + adders)</td><td>Sum of the two rows above (<a href="#page/48">p. 31</a>).</td>
        <td>Changes by exactly #sinks − #sources, because multipliers do not change and adders change by that amount. 0 for FIR.</td><td>Proved: <code>opCount_transpose_change</code></td></tr>
      <tr><td><a href="#lean/c-m_delays">Delays (memory)</a></td><td>Total number of unit delays Σ w(e); each z⁻¹ is a register (<a href="#page/50">p. 33</a>).</td>
        <td>Unchanged. Every delay stays on its branch.</td><td>Proved for every SFG: <code>delayCount_transpose</code></td></tr>
      <tr><td><a href="#lean/c-m_delays">Shared registers</a></td><td>Registers when the delays leaving one node share a shift register: Σ over nodes of max w(e) on its outgoing edges, Fig. 4.11 (<a href="#page/123">p. 107</a>).</td>
        <td>Can change, because the fan-out nodes change. In G and in Gᵀ it always lies between the largest single branch delay and the total delay count.
        Example: x → a (z⁻¹), x → b (z⁻²), a, b → y needs 2 shared registers; its transpose needs 3.</td><td>Proved: <code>fanoutRegisters_transpose_bounds</code>, <code>fanoutRegisters_change</code></td></tr>
      <tr><td><a href="#lean/c-m_cp">Critical path</a></td><td>"The longest path between inputs and outputs" (combinational) or "between any two storage elements (or delay elements)" (sequential); it sets the minimum clock period (<a href="#page/48">p. 31</a>–<a href="#page/49">32</a>). Path length = sum of the operation times on it.</td>
        <td>Can change. Upper bound: CP(Gᵀ) ≤ CP(G) + T<sub>A</sub>·A(Gᵀ) + T<sub>M</sub>, with A = adder count. FIR: drops from T<sub>M</sub> + (M − 1)T<sub>A</sub> to T<sub>M</sub> + T<sub>A</sub>, so by exactly (M − 2)T<sub>A</sub> (worked example below).</td>
        <td>Bound: argument below, checked on 600 random SFGs. FIR values: book eq. (3.2) <a href="#page/81">p. 64</a> and <a href="#page/86">p. 69</a>; analyzer test. Not yet in Lean.</td></tr>
      <tr><td><a href="#lean/c-m_tinf">Iteration bound T∞</a></td><td>T∞ = max over loops l of t<sub>l</sub>/w<sub>l</sub> (loop computation time over loop delays), eq. (2.1) (<a href="#page/64">p. 47</a>). 0 when there are no loops.</td>
        <td>Can change. Upper bound: T∞(Gᵀ) ≤ T∞(G) + T<sub>A</sub>·A(Gᵀ). FIR: 0 in both forms. Example: a first-order IIR whose loop node also feeds the output goes from 3 to 4 u.t.</td><td>Argument below, random test. Not yet in Lean.</td></tr>
      <tr><td><a href="#lean/c-m_rate">Sample period / throughput</a></td><td>Iteration period = time for one iteration; sample rate = its reciprocal (<a href="#page/48">p. 31</a>). With L = 1, T<sub>sample</sub> ≥ critical path, eq. (3.2) (<a href="#page/81">p. 64</a>).</td>
        <td>Follows the critical path: T<sub>sample</sub> = CP, so it changes by the same amount.</td><td>Follows from the critical-path row</td></tr>
      <tr><td><a href="#lean/c-m_bw">Data transfer rate</a></td><td>Not a book term. Defined here as L·W bits per clock period: L·W / CP bits per time unit (W = word length).</td>
        <td>Inversely proportional to the critical path. FIR: rises by the factor (T<sub>M</sub> + (M − 1)T<sub>A</sub>) / (T<sub>M</sub> + T<sub>A</sub>).</td><td>Follows from the critical-path row</td></tr>
      <tr><td><a href="#lean/c-m_par">Parallelism L</a></td><td>Number of inputs processed per clock (block size) of a parallel system (<a href="#page/87">p. 70</a>).</td>
        <td>Unchanged for single-input single-output graphs (L = 1 before and after). For multi-input multi-output graphs, inputs and outputs swap.</td><td>By definition</td></tr></table>

      <h4>Worked example: FIR critical path, direct vs. transposed</h4>
      <p><b>Direct form</b> (Fig. 1.22a; Fig. 3.1). Each tap multiplier feeds an adder chain a<sub>0</sub> → a<sub>1</sub> → … → a<sub>M−1</sub> with no delays
      in it. The longest delay-free path starts at the input x(n), goes through the first multiplier b(0) and runs down the whole adder chain to y(n): one multiplication, then M − 1 additions in series.
      CP<sub>direct</sub> = T<sub>M</sub> + (M − 1)T<sub>A</sub>. For M = 3 this is T<sub>M</sub> + 2T<sub>A</sub>, the book's eq. (3.2) on
      <a href="#page/81">p. 64</a> ("limited by 1 multiply and 2 add times").</p>
      <p><b>Transposed (data-broadcast) form</b> (Fig. 1.22b; Fig. 3.7). The input is broadcast to all multipliers and every adder is followed by a delay
      (the old delay line now sits between the adders). So every delay-free path is one multiplier and one adder: CP<sub>transposed</sub> = T<sub>M</sub> + T<sub>A</sub>.
      Book, <a href="#page/86">p. 69</a>: the inputs "are broadcast to all the multipliers simultaneously. Notice that now we have a critical path of T<sub>M</sub> + T<sub>A</sub>".</p>
      <p><b>Difference</b>: (T<sub>M</sub> + (M − 1)T<sub>A</sub>) − (T<sub>M</sub> + T<sub>A</sub>) = (M − 2)T<sub>A</sub>. With T<sub>M</sub> = 2, T<sub>A</sub> = 1 and M = 4
      (the Graph analyzer example) it is 5 → 3 u.t. Same multipliers (M), adders (M − 1) and delays (M − 1) in both forms.</p>

      <h4>Why the adder count changes by #sinks − #sources</h4>
      <p>Summing the in-degree over all nodes counts every branch once: Σ in(v) = E. A node with in(v) ≥ 1 contributes in(v) − 1 adders and a source
      contributes 0, so adders(G) = E − (V − #sources). In Gᵀ the in-degrees are the old out-degrees, so adders(Gᵀ) = E − (V − #sinks). Subtracting gives
      #sinks − #sources. In a single-input single-output SFG with every node on an input → output path, the only source is the input and the only sink
      is the output, so both counts are 1 and nothing changes. A dangling node (fed, but feeding nothing) adds a sink; its transpose has one adder more.</p>

      <h4>Why the timing bounds hold</h4>
      <p>A loop of Gᵀ is a loop of G traversed backwards. It has the same branches, so the same multipliers and the same number of delays w<sub>l</sub>. Only
      the adders on it can differ, and there are at most A(Gᵀ) of them, so t<sub>l</sub> grows by at most T<sub>A</sub>·A(Gᵀ) and w<sub>l</sub> ≥ 1 gives the T∞
      bound. A delay-free path is the same, with one addition: in hardware the multiplier of a branch with delays sits before its registers. Reversing the
      branch moves that multiplier to the other end of the registers, so a delay-free path of Gᵀ can end in one multiplier that the matching path of G
      does not reach. Hence the extra T<sub>M</sub>. Both bounds are checked on 600 random SFGs by <code>tests/test_transpose_metrics.py</code>.</p>`,
    commute: `<div class="mathbox">response ∘ transpose = response &nbsp;&nbsp; (G₁ → G₂)ᵀ = G₂ᵀ → G₁ᵀ ≡ G₁ → G₂ ≡ G₂ → G₁</div>
      <p>Transposition is a one-argument operation, so "commutative" has three precise meanings here, all proved for every SISO SFG whose input is a
      source and output is a sink (FIR is one instance of each):</p>
      <p><b>1. It commutes with the semantics.</b> Transposing the graph and then taking its response gives the same system as taking the response
      directly: <code>transpose_same_system</code> (F7).</p>
      <p><b>2. It is a symmetric relation.</b> <code>TransposePair g h</code> means h = gᵀ. Since transposition is an involution
      (<code>transpose_transpose</code>), <code>TransposePair.symm</code>: if h is the transpose of g, g is the transpose of h; and
      <code>TransposePair.same_response</code>: both realize the same algorithm. <code>fir_transposePair</code>: the FIR direct and transposed forms are such a pair.</p>
      <p><b>3. Cascades commute, so transposing a cascade is safe.</b> <code>response_eq_conv</code>: every SFG computes the convolution of the input
      with its own impulse response, y = (response δ) ∗ x, so every SFG is an LTI system (§1.2.1). Convolution is commutative (<code>conv_comm</code>,
      h ∗ x = x ∗ h) and convolution systems in cascade commute (<code>conv_cascade_comm</code>). Hence <code>cascade_comm</code>: G₁ after G₂
      computes the same as G₂ after G₁. Reversing a cascade x → G₁ → G₂ → y gives x → G₂ᵀ → G₁ᵀ → y (stages in reverse order, each transposed), and
      <code>transpose_cascade</code> proves it computes the same as the original. These need linearity: with the nonlinear counterexample of F7, square
      then ×2 and ×2 then square do not commute.</p>`,
    lookahead: `<div class="mathbox">H(z) = N(z) / D(z) = P(z)·N(z) / (P(z)·D(z)), &nbsp; P(0) = 1</div>
      <p><b>The problem.</b> In a recursive filter the output feeds back into its own computation. Registers cannot be added to a loop (that would change the
      filter), so the time around the loop divided by its registers, the iteration bound T<sub>∞</sub>, limits the sample rate whatever else is pipelined.</p>
      <p><b>The idea</b> (§10.4, <a href="#page/340">p. 327</a>–<a href="#page/348">335</a>). Compute y(n) from outputs that are M samples old instead of one sample old. Multiplying numerator and denominator by the same
      P(z) does this when P·D has no terms z<sup>−1</sup> … z<sup>−(M−1)</sup>. The loop then holds M registers; T<sub>∞</sub> drops by M, and retiming can cut the loop into M pieces.
      <code>LookAheadPipe.lookahead_iff</code>: D·Y = N·U holds exactly when (P·D)·Y = (P·N)·U, so every output is the same, for any order and any commutative ring.</p>
      <table class="mtab"><tr><th></th><th>P(z)</th><th>multipliers, order N</th><th>stable?</th><th>Lean</th></tr>
      <tr><td>clustered (10.30)</td><td>the first M terms of 1/D: r<sub>i</sub> = Σ a<sub>k</sub> r<sub>i−k</sub></td><td>2N + M</td><td>not always: order ≥ 2 can get poles outside the unit circle (Example 10.4.2)</td><td><code>LookAheadPipe.clusterP_clears</code></td></tr>
      <tr><td>scattered, one section per doubling (10.45)</td><td>D(−z)·D₂(−z²)·…, M = 2, 4, 8, …</td><td>2N + 1 + N·log₂ M</td><td>yes: the added poles have the radius of the old ones</td><td><code>LookAheadPipe.scatter2_clears</code>, <code>LookAheadPipe.scatter2_up</code></td></tr>
      <tr><td>scattered, one section (10.36)</td><td>the same P, multiplied out</td><td>N·M + N + 1</td><td>yes</td><td>as above</td></tr></table>
      <p><b>Example.</b> Order 2, T<sub>M</sub> = 2, T<sub>A</sub> = 1: the direct form II has a critical path of 7 u.t. and retiming alone reaches 4. Scattered look-ahead with M = 2, then retiming with one
      sample of latency, reaches 3 u.t. with 7 multipliers instead of 5.</p>
      <p><b>What is proved and what is not.</b> The identity and the cleared terms are Lean theorems. Exact arithmetic is assumed: with rounding, inexact pole–zero cancellation adds small errors (p. 324). Stability of the
      clustered form is a numerical check for the coefficients in use. The block (L-parallel) form of §10.5 is proved in <code>LookAhead.lean</code> and is not a tool yet.</p>`,
    retiming: `<div class="mathbox">w<sub>r</sub>(e) = w(e) + r(V) − r(U) &nbsp; for every edge e = U → V &nbsp; (eq. 4.1)</div>
      <p><b>Book.</b> "Retiming is a transformation technique used to change the locations of delay elements in a circuit without affecting the
      input/output characteristics of the circuit" (§4.1, p. 91 [107]). A retiming gives each node V a value r(V); it is <i>feasible</i> if
      w<sub>r</sub>(e) ≥ 0 for all edges (p. 94 [110]). Fig. 4.1/4.2 (p. 92–93): the IIR filter y(n) = a·y(n−2) + b·y(n−3) + x(n) retimed with
      r(2) = 1 has critical path 2 u.t. instead of 3 (−33 %) and 5 registers instead of 4.</p>
      <p><b>Properties</b> (p. 94–95 [110–111]), all proved for every DFG and every retiming:
      4.2.1 w<sub>r</sub>(p) = w(p) + r(V<sub>k</sub>) − r(V<sub>0</sub>) for a path (<code>retime_path_weight</code>);
      4.2.2 the delays of a cycle do not change (<code>retime_cycle_weight</code>, <code>DFG.retime_cycle</code>);
      4.2.3 the iteration bound does not change: the loops of G<sub>r</sub> are exactly those of G with the same time and delays
      (<code>DFG.retime_cycle_preimage</code>), so a bound T ≥ t(c)/w(c) holds for all loops of G<sub>r</sub> iff for all loops of G (<code>DFG.retime_loopBound</code>);
      4.2.4 adding a constant to every r(V) gives the same graph (<code>retime_shift</code>), so every feasible retiming can be taken with r ≥ 0.
      Registers: D<sub>r</sub> = D + Σ<sub>U→V</sub> (r(V) − r(U)) (<code>DFG.retime_registers</code>).</p>
      <p><b>Function</b> (the definition's claim, on SFGs with the IIR semantics of <a href="#lean/iir">1.2</a>): <code>SFG.retime_isSol</code>: if s is a behaviour
      of G, then V ↦ z<sup>−r(V)</sup>s(V) is a behaviour of G<sub>r</sub>; by uniqueness (<code>sol_unique</code>), <code>retime_iirResponse</code>: with r(input) = 0
      the output of G<sub>r</sub> is the output of G delayed by r(output) samples, and <code>retime_iirResponse_io</code>: identical when r(input) = r(output) = 0.
      So retiming is valid for IIR filters (it moves loop delays, never adds them).</p>
      <p><b>Pipelining is retiming</b> (p. 99 [115]): <code>SFG.latchCut_eq_retime</code>: latches on a feed-forward cutset are the retiming r = 0 inside the cut and
      r = 1 outside, which is feasible (<code>latchCut_retime_feasible</code>) and delays the output by r(output) = 1.</p>
      <p><b>Fig. 4.1</b>: <code>DFG.fig41a_criticalPath</code> (3 u.t.), <code>DFG.fig41b_criticalPath</code> (2 u.t.), <code>DFG.fig41_registers</code> (4, 5),
      <code>DFG.fig41_loops</code> (2 and 3 delays before and after), <code>SFG.fig41_same</code> (same output for every a, b, x), <code>SFG.fig41_impulse</code>.
      Next in the book: solving the inequality system with shortest paths (§4.3) and retiming for minimum clock period / registers (§4.4).</p>`,
    folding: `<div class="mathbox">D<sub>F</sub>(U → V) = N·w(e) − P<sub>U</sub> + v − u &nbsp; (eq. 6.1) &nbsp;·&nbsp; realizable ⇔ D<sub>F</sub> ≥ 0 &nbsp;·&nbsp; retiming: r(U) − r(V) ≤ ⌊D<sub>F</sub>(U → V)/N⌋ &nbsp; (6.5)</div>
      <p><b>Book.</b> "The folding transformation provides a systematic technique for designing control circuits for hardware where several algorithm
      operations are time-multiplexed on a single functional unit" (§6.2, p. 151 [167]). Each operation U gets a unit H<sub>U</sub> (pipelined by P<sub>U</sub> stages)
      and a folding order u ∈ {0, …, N−1}: its l-th iteration runs at N·l + u, its result is ready at N·l + u + P<sub>U</sub>, and V uses it at N(l + w) + v, so the
      edge becomes a path H<sub>U</sub> → H<sub>V</sub> with D<sub>F</sub> registers, switched into H<sub>V</sub> at N·l + v (Fig. 6.2). A <i>folding set</i> lists the N operations of one unit in
      time order (p. 152 [168]).</p>
      <p><b>Proved for every DFG</b> (<code>GDFG</code>: loops, any delays, nonlinear nodes) and every folding with one operation per unit and time partition
      (<code>Fold.Folding.Valid</code>): the hardware is modelled step by step, every unit writing its result on its output bus at N·l + u + P<sub>U</sub>
      (<code>unitOut</code>), every edge a chain of D<sub>F</sub> registers. <code>folded_reads</code>: the value switched into H<sub>V</sub> at N·l + v from edge U → V is exactly
      z<sup>−w</sup>s<sub>U</sub> at iteration l, the DFG's input; <code>folded_correct</code>: so H<sub>V</sub> computes iteration l of V; <code>unit_delivers</code>: and delivers it at
      N·l + v + P<sub>V</sub>. No other node of the same unit can interfere, because the folding orders differ (<code>unitOut_slot</code>).</p>
      <p><b>Retiming for folding</b> (p. 153–154 [169–170]): <code>DF_retime</code>: retiming adds N·(r(V) − r(U)) to D<sub>F</sub>; <code>retime_realizable_iff</code>: the retimed edge is
      realizable iff r(U) − r(V) ≤ ⌊D<sub>F</sub>/N⌋ (6.5). The constraints are solved with the constraint graph of §4.3 (Bellman–Ford in the Explorer's Fold tool);
      a negative cycle means the folding sets are infeasible.</p>
      <p><b>Biquad example</b> (Fig. 6.3–6.5, N = 4, P<sub>A</sub> = 1, P<sub>M</sub> = 2, S₁ = {4, 2, 3, 1}, S₂ = {5, 8, 6, 7}), all by <code>decide</code>:
      <code>biquad_table62</code> (D<sub>F</sub> = −3, 0, 2, 7, 5, 0, 0, 0, −4, −3, −3, Table 6.2, p. 155 [171]), <code>biquad_bounds</code>, <code>biquad_r_feasible</code> (the book's r = −1, 0, −1, 0, −1, −1, −2, −1),
      <code>biquad_retimed</code>, <code>biquad_eq62</code> (eq. 6.2: 1, 0, 2, 3, 5, 0, 0, 0, 0, 1, 1), <code>biquad_registers</code> (6 registers as drawn in Fig. 6.4, 13 with a chain per edge).</p>
      <p><b>Register minimization</b> (§6.3–6.4, p. 157–166 [173–182]): lifetime table (<code>Folding.lifetimes</code>, node U lives u + P<sub>U</sub> → u + P<sub>U</sub> + max D<sub>F</sub>) and the
      maximum number of live variables (<code>maxLive</code>): <code>biquad_lifetimes</code> (Table 6.4, node 1: 4 → 9) and <code>biquad_min_registers</code> = 2 (Fig. 6.14). That this
      count is the minimum number of registers is proved in general on page <a href="#lean/lifetime">Lifetime analysis</a> (<code>Life.min_registers_eq_maxLive</code>). Folding of multirate
      systems (§6.5) is pending. Try it on any FIR in the Explorer: <a href="#explorer">Fold tool</a>.</p>`,
    lifetime: `<div class="mathbox">live in cycles T<sub>input</sub> + 1 … T<sub>output</sub> &nbsp;·&nbsp; minimum registers = max<sub>j &lt; N</sub> #live(j) = maxLive (circular chart)</div>
      <p><b>Book.</b> "A data sample (also called a variable) is live from the time it is produced through the time it is consumed. … A variable occupies one register
      during each time unit that it is live" (§6.3.1, p. 157 [173]); "a variable is not live during the clock cycle in which it is produced, and the variable is live
      during the clock cycle in which it is consumed" (p. 158 [174]). The <i>linear lifetime chart</i> draws one vertical line per variable over the cycles; for a periodic
      program with period N the variables of later iterations overlap, so cycle t also counts cycle t − kN of iteration 0 (Fig. 6.7(c), 6.8). The <i>circular lifetime
      chart</i> wraps time around N points, point i standing for cycles i, i + N, i + 2N, … (Fig. 6.9, p. 160 [176]).</p>
      <p><b>In Lean</b> (<code>DspKb/Lifetime.lean</code>, namespace <code>DSP.Life</code>): a variable is a pair (T<sub>input</sub>, T<sub>output</sub>); <code>linLive</code> is the linear chart,
      <code>liveInst N vars t</code> the instances (variable i of iteration k) live in cycle t, <code>periodicLive</code> their number (the periodic chart), and <code>Fold.liveAt</code> /
      <code>Fold.maxLive</code> the circular chart and its maximum. A register allocation gives every live instance a register in every cycle (data may move between registers, as in
      forward-backward allocation, §6.3.2); <code>ValidAt</code>: distinct instances, distinct registers, all below R.</p>
      <ul>
        <li><code>registers_ge_live</code>: every valid allocation has R ≥ periodicLive in that cycle (pigeonhole, <code>nodup_length_le</code>).</li>
        <li><code>registers_achieve</code>, <code>min_registers_at</code>: the cycle-order allocation is valid with exactly that many registers, so the bound is tight.</li>
        <li><code>periodicLive_steady</code>: once iteration 0's variables are dead, the periodic linear chart equals the circular chart: periodicLive(t) = liveAt(t mod N).</li>
        <li><code>min_registers_eq_maxLive</code>: an allocation valid in every steady-state cycle needs at least maxLive registers, and maxLive registers suffice.</li>
        <li>Book examples by <code>decide</code>: <code>fig67a</code> (1, 2, 2, 2, 2, 2, 2 live, 2 registers ignoring periodicity), <code>fig67c</code> (N = 6: 3 registers),
          <code>fig68</code> (3 × 3 matrix transposer, Table 6.3: 4 live in every partition), <code>fig614</code> (folded biquad, Table 6.4: 2 registers).</li>
      </ul>
      <p class="muted">The book's forward-backward scheme (§6.3.2) is one particular allocation that reaches the bound with a fixed register chain; its step-by-step rules are not yet
      formalized (the proof above uses the simpler cycle-order allocation). Try the charts on any folded FIR: Explorer, Transform › Fold, then the <a href="#explorer">Lifetime chart</a> pane.</p>`,
    ppa: `<div class="mathbox">intrinsics x = (M mults, A adds, R registers, L parallelism, IO words/iteration, cp = cpM·T<sub>M</sub> + cpA·T<sub>A</sub>)</div>
      <div class="mathbox">A = A<sub>M</sub>M + A<sub>A</sub>A + A<sub>R</sub>R + A<sub>IO</sub>IO &nbsp;·&nbsp; C<sub>iter</sub> = C<sub>M</sub>M + C<sub>A</sub>A + C<sub>R</sub>R + C<sub>IO</sub>IO &nbsp;·&nbsp;
        P = C<sub>iter</sub>V² / (L·T<sub>s</sub>) &nbsp;·&nbsp; feasible ⇔ cp·δ(V) ≤ L·T<sub>s</sub></div>
      <div class="mathbox">J<sub>w</sub> = w<sub>P</sub>·P/P<sub>ref</sub> + w<sub>T</sub>·T/T<sub>ref</sub> + w<sub>A</sub>·A/A<sub>ref</sub>, &nbsp; w &gt; 0 &nbsp; ⇒ &nbsp; argmin J<sub>w</sub> is Pareto-optimal</div>
      <p>A parametric PPA model for design-space exploration, built on the book's first-order models: propagation delay T<sub>pd</sub> = C<sub>charge</sub>V<sub>0</sub>/(k(V<sub>0</sub> − V<sub>t</sub>)²) (3.9) and
      P = C<sub>total</sub>V<sub>0</sub>²f (3.10) (<a href="#page/91">p. 74</a>), and the linear area model of Fig. 3.18 (<a href="#lean/fastfir">Fast parallel FIR (FFA)</a>).
      An architecture enters only through its <b>algorithmic intrinsics</b>, per iteration (one clock): (1) operations M, A; (2) memory R (delay elements); (3) degree of parallelism L;
      (4) data transfer IO (words in + out); and the critical path's composition (cpM multipliers, cpA adders). Everything else is an independent technology or operating variable:
      T<sub>M</sub>, T<sub>A</sub>; C<sub>M</sub>, C<sub>A</sub>, C<sub>R</sub>, C<sub>IO</sub> (switched capacitance, activity included); A<sub>M</sub>, A<sub>A</sub>, A<sub>R</sub>, A<sub>IO</sub>;
      V<sub>0</sub>, V<sub>t</sub>; the word length W (<code>Tech.word W</code>: W² per multiplier, W per adder/register); the required sample period T<sub>s</sub> and the supply V.</p>
      <p><b>Three levels</b>, from generic to target-specific: (1) <b>intrinsic</b>, the default: the objectives are the intrinsics themselves (<code>absObj</code>: M, A, R, IO; M/L, A/L, R/L, IO/L; cpM/L, cpA/L),
      compared componentwise (<code>IntrDominates</code>); <code>intrLe_sound</code> proves that a design no worse in these ten numbers is no worse in area, energy per sample, power at any rate and sample period
      for <i>every</i> admissible technology. (2) <b>relative</b>: power, area and time relative to a baseline design; <code>relative_invariant</code> proves only the ratios T<sub>M</sub>:T<sub>A</sub>, C<sub>M</sub>:C<sub>A</sub>:C<sub>R</sub>:C<sub>IO</sub>,
      A<sub>M</sub>:A<sub>A</sub>:A<sub>R</sub>:A<sub>IO</sub>, V<sub>t</sub>/V<sub>0</sub> and β = V/V<sub>0</sub> matter, so voltages and capacitances enter generically, as in the book's Examples 3.4.1–3.4.2.
      (3) <b>target</b>: absolute technology values, for characterisation at synthesis.</p>
      <p><b>Relations, all proved</b> (DSP.PPA):</p>
      <ul><li><code>power_eq_energy_rate</code>: P = (C<sub>iter</sub>V²/L) · (1/T<sub>s</sub>), energy per sample × sample rate.</li>
        <li><code>dataRate_eq</code>, <code>dataRate_block</code>: data rate = (IO/L)/T<sub>s</sub>; a block design (IO = L(n<sub>in</sub> + n<sub>out</sub>)) transfers (n<sub>in</sub> + n<sub>out</sub>)/T<sub>s</sub> words per u.t. whatever L.</li>
        <li><code>area_mono</code>, <code>cap_mono</code>: fewer operations, registers or transfers never cost area or power.</li>
        <li><code>replicate_area</code>, <code>replicate_power</code>, <code>replicate_slack</code>: L-fold parallelism gives L× area, <i>the same</i> power at the same rate and supply, and L× timing slack;
          the saving of eq. 3.24 comes only from the lower supply: <code>scaled_power</code> P(βV<sub>0</sub>) = β²P(V<sub>0</sub>), and <code>beta_meets_rate</code> shows the book's β root
          (a = L·T<sub>s</sub>/cp) makes the critical path exactly L·T<sub>s</sub>.</li>
        <li><code>pipeline_area</code>, <code>pipeline_power</code>: ΔR registers cost A<sub>R</sub>ΔR area and C<sub>R</sub>ΔR·V²/(L·T<sub>s</sub>) power; they buy a shorter critical path (more slack).</li>
        <li><code>Dominates</code>, <code>ParetoOptimal</code>, <code>weighted_min_pareto</code>, <code>pareto_exists</code>, <code>costNorm_eq</code>: the scalarised cost is a sound fitness: its minimiser,
          also inside a constraint-filtered set (budgets, feasibility, data-rate limit), is Pareto-optimal.</li></ul>
      <p>The evaluator (<code>app/ppa.py</code>, <code>POST /api/ppa</code>, MCP <code>ppa_evaluate</code>) transcribes these definitions; CI compares it with the exact rationals Lean prints
      (<code>lake exe dspkb-rules ppa</code> → <a href="static/api/ppa.json">ppa.json</a>). Only the β root is computed numerically (bisection, as <code>PowerFactor.bisect</code>).</p>`,
    runs: `<p>A <b>run file</b> (format <code>dspkb-run</code>, schema <a href="static/api/schemas/run.schema.json">run.schema.json</a>) records one design-space exploration: the problem, the KB version
      and rule-set hash it used, the objective (PPA level, weights), every evaluated candidate with its parent, the operator and parameters that made it, the Lean theorems that cover the step,
      its intrinsics and objectives, and per generation the Pareto front and the best weighted cost. The DSE project writes it; this page only replays it, so experiments stay outside the KB.
      The demo run is a toy search made by <code>tools/demo_run.py</code> with the KB's own operators (<code>apply_global_rewrite</code>) and <code>ppa_evaluate</code>.</p>
      <p>As transformations are added to the catalogue they appear in the "operators" panel automatically: the viewer marks which ones the run used and which the KB offers now, and warns when a run
      was made with an older API version or rule set. Pareto status in a run is <code>DSP.PPA.IntrDominates</code> (intrinsic level) unless the run says otherwise; <code>weighted_min_pareto</code> makes the best
      weighted cost a Pareto point.</p>`,
    iir: `<div class="mathbox">v(n) = Σ<sub>branches b → v</sub> c<sub>b</sub> · v<sub>src(b)</sub>(n − d<sub>b</sub>), &nbsp; v<sub>in</sub>(n) = x(n), &nbsp; every loop has a delay</div>
      <p><b>Book.</b> An IIR filter is a recursive computation with an infinite impulse response (§1.2.3, eq. 1.6, p. 5 [22]). Chapter 3 treats
      pipelining and parallel processing "in the context of nonrecursive digital filters"; "pipelining and parallel processing of recursive digital
      filters using look-ahead techniques are addressed in Chapter 10" (§3.5, p. 82–83 [99–100]). Problems 3.2 and 3.8 (p. 83–85) are IIR filters; loops
      set the iteration bound (§2.3) and retiming moves delays around them (Ch. 4).</p>
      <p><b>The problem.</b> In an IIR SFG a node depends on its own past through a loop, so the FIR semantics (unroll each path once) truncates it.
      <code>Causal g rank</code>: every branch without delay goes up in a rank, i.e. no delay-free loop (§2.2). Then
      <code>nodeSignal_stable</code>: unrolling more than n·N + rank(v) branches no longer changes the signal at (v, n), so
      <code>iirSig g x v n</code> (unroll (n+1)·N branches) is well defined; it satisfies the node equations (<code>iirSig_eq</code>, <code>iirSig_isSol</code>)
      and is their only solution (<code>sol_unique</code>). On acyclic SFGs it is the earlier <code>response</code> (<code>acyclic_response</code>),
      so every FIR theorem still applies.</p>
      <p><b>Example.</b> <code>iir1SFG a</code>: v(n) = x(n) + a·v(n − 1) through the loop 1 → 2 → 1 (one delay). <code>iir1SFG_response</code>: it computes
      the Ch. 10 recursion <code>iir1</code>; impulse response aⁿ (<code>iir1_impulse</code>, values 1, 2, 4, 8, 16, 32 for a = 2).</p>
      <p><b>Transformations</b> (tab "Transformation validity on IIR"): transposition is valid (<code>transpose_iirResponse</code>); feed-forward cutset
      pipelining is valid (<code>latchCut_iirResponse</code>) but never touches a loop (<code>ffCut_loop_uncut</code>, <code>latchCut_fixes_loops</code>), so it
      cannot beat the iteration bound; a cut through a loop is never feed-forward (<code>loop_cut_not_feedForward</code>) and latches on it change the
      function (<code>iir1Cut_invalid</code>: impulse response 0, 1, 0, 0, 2, 0 instead of 1, 2, 4, 8 delayed); block FIR and fast FIR (FFA) cannot
      realize an IIR filter (<code>iir1_not_fir</code>); unfolding and look-ahead are valid (<code>unfold_sol</code>, <code>blockIIR1_correct</code>).</p>`,
    transposethm: `<div class="mathbox">v<sub>k</sub>(n) = Σ<sub>walks p: in → k</sub> (Π gains of p) · (z<sup>−Σ delays of p</sup> x)(n)</div>
      <p><b>Book</b> (§1.4.2, printed p. 35): "Linear SFGs can be transformed into different forms without changing the system functions. Flow graph
      reversal or transposition is one of these transformations and is applicable to single-input—single-output systems … The resulting SFG maintains
      the same system functionality." The book states it without proof and applies it to the FIR filter (Fig. 1.22) and the symmetric FIR of Fig. 1.1.</p>
      <p><b>Proved for every SFG, not only FIR</b>: <code>SFG.transpose_response</code>. Hypotheses: no branch enters the input node (a source) and no
      branch leaves the output node (a sink), as in Parhi's SFGs. No acyclicity is needed. Proof: (1) <code>nodeSignal_eq_walks</code>, the signal at a
      node is the sum over all walks from the input of gain product × delayed input (the formula above, Mason's path form); (2)
      <code>walkSum_front</code>/<code>walkSum_eq_back</code>, a walk can be built from either end; (3) <code>walkSum_swap</code>, the walks of the
      reversed graph from the old output are the original walks into it, read backwards, with the same gains and delays (ℤ multiplication commutes,
      delays add). So the two outputs are the same sum.</p>
      <p><b>FIR is one instance</b>: <code>firTransposedSFG_correct'</code> derives the transposed (data-broadcast) form from the direct form using only
      the general theorem and the source/sink property of Fig. 1.22(a).</p>
      <p><b>DFGs: linear is a property, not a separate type.</b> <code>FnDFG</code> is a DFG whose node v applies any function to the sum of its delayed
      inputs. It is <i>linear</i> when every node multiplies that sum by a constant (<code>IsLinearWith</code>; adders have constant 1). A linear DFG is an SFG
      (<code>toSFG_response</code>: edge U → V with w delays becomes branch c<sub>V</sub>·z<sup>−w</sup>), so it is transposed at the SFG level
      (<code>linear_transpose</code>). For a nonlinear DFG this fails: x → [square] → [×2] → y computes 2x², its reversal computes (2x)² = 4x²
      (<code>transpose_not_preserved_nonlinear</code>; the DFG is proved nonlinear by <code>squareThenDouble_not_linear</code>). Not covered: MIMO
      transposition with symmetric transfer matrices (Ch. 9, p. 35).</p>`,
    dependence: `<div class="mathbox">node I ↦ processor p<sup>T</sup>I, time s<sup>T</sup>I &nbsp;·&nbsp; feasible ⇔ p<sup>T</sup>d = 0 (7.2), s<sup>T</sup>d ≠ 0 (7.3) &nbsp;·&nbsp;
        edge e ↦ p<sup>T</sup>e processors, s<sup>T</sup>e delays &nbsp;·&nbsp; HUE = 1/|s<sup>T</sup>d|</div>
      <p><b>Book.</b> "A dependence graph (DG) is a directed graph that shows the dependence of the computations in an algorithm. The nodes in a DG represent
      computations and the edges represent precedence constraints among nodes … no node in a DG is ever reused on a single computation basis" (§1.4.4, p. 39 [56]).
      A DFG covers one iteration and repeats it, with delays between iterations; a DG covers all iterations and has no delays. Systolic arrays are derived from
      regular DGs by linear mapping (Ch. 7, p. 190–192 [205–207]).</p>
      <p><b>Dependence graphs</b> (<code>DG.DepGraph</code>): precedence edges between computations. A schedule S with S<sub>Y</sub> ≥ S<sub>X</sub> + T<sub>X</sub> on every edge (7.16,
      <code>Respects</code>) and positive times proves the DG has no cycle (<code>acyclic_of_schedule</code>, via <code>path_lt</code>).
      <b>The DG of a DFG</b> (<code>ofGDFG</code>, any <code>GDFG</code>): node (v, n) is iteration n of v; the edge u → v with w delays becomes (u, n) → (v, n + w), so the delay turns into
      an iteration offset (<code>ofGDFG_reads</code>). A periodic schedule T·n + t(v) respects it iff t(u) + T<sub>u</sub> ≤ t(v) + T·w on every DFG edge (<code>ofGDFG_periodic_iff</code>),
      the condition behind the iteration bound (§2.3) and retiming (Ch. 4).</p>
      <p><b>Regular DG of the FIR filter</b> (Fig. 7.2, p. 191 [206]): node (i, j) adds w<sub>j</sub>·x(i) into y(i + j); fundamental edges weight [1 0]ᵀ, input [0 1]ᵀ, result [1 −1]ᵀ
      (<code>firDG</code>, <code>firFund</code>). <code>firDG_correct</code>: following the result edges from j = N − 1 down to j = 0 (<code>firAccIdx_step</code>) gives exactly
      <code>firSpec</code>, y(n) = Σ w<sub>j</sub>x(n − j), for every number of taps.</p>
      <p><b>Linear mapping</b> (<code>Mapping</code> d, p, s, p. 191–192): <code>injective</code>: a feasible mapping never runs two nodes on one processor at the same time (2×2 determinant
      [p; s] ≠ 0 follows from p<sup>T</sup>d = 0, s<sup>T</sup>d ≠ 0, p ≠ 0); <code>edge_uniform</code>: every DG edge maps to the same link (p<sup>T</sup>e, s<sup>T</sup>e) at every node, which is what makes the
      array systolic; <code>proc_along</code>, <code>time_along</code>: nodes I + k·d share a processor and are k·s<sup>T</sup>d apart, so HUE = 1/|s<sup>T</sup>d|; <code>respects</code>: s<sup>T</sup>e ≥ T on every
      fundamental edge makes the schedule respect the DG.</p>
      <p><b>FIR systolic designs</b> (§7.3, p. 192–201 [207–216]), by <code>decide</code>: B1, B2, F, R1, R2, dual R2, W1, W2, dual W2 and Example 7.4.1 are feasible and causal and use the FIR edges
      (reversed where the book reverses them, p. 198) (<code>designs_feasible</code>); edge-mapping Tables 7.1–7.8 (<code>table71</code> … <code>table78</code>); HUE 1 except R1, W1 (1/2) and
      Example 7.4.1 (1/8) (<code>designs_hue</code>); broadcast inputs in B1/B2 and fan-in results in F (<code>broadcast_fanin</code>).
      <b>Scheduling inequalities</b> (§7.4, p. 202–205 [217–220]): sᵀe + γ<sub>Y</sub> − γ<sub>X</sub> ≥ T<sub>X</sub> per RDG edge (7.20, <code>SchedOK</code>); Example 7.4.1 with T<sub>mult</sub> = 5, T<sub>add</sub> = 2,
      T<sub>com</sub> = 1: s = (9, 1) works (<code>ex741_sched</code>) and every linear schedule has s₂ ≥ 1, s₁ ≥ s₂ + 8 (<code>ex741_min</code>).</p>
      <p>The array itself, clock by clock, 2D arrays for matrix multiplication (§7.5) and DGs with delays (§7.6) are on <a href="#lean/systolic">Systolic arrays</a>.
      Try it: Explorer › View › Panes › <a href="#explorer">Dependence graph</a>.</p>`,
    systolic: `<div class="mathbox">run: arr(q, t) = f(arr(q − Pᵀe<sub>k</sub>, t − sᵀe<sub>k</sub>) or host feed, k = 1…K) &nbsp;·&nbsp; every run ⇒ arr(PᵀI, sᵀI) = DG value of I
        &nbsp;·&nbsp; delays: sᵀe + w·N′·|sᵀd| ≥ T<sub>x</sub> (7.24)</div>
      <p><b>Book.</b> The systolic designs of §7.3 are "derived" by drawing the array that the mapping gives (p. 192–201 [207–216]); §7.5 maps the 3D DG of matrix multiplication to
      2D arrays, Solutions 1–7 (p. 205–210 [220–225]); §7.6 adds delays to the space representation, eq. (7.24) and Example 7.6.1 (p. 210–212 [225–227]).</p>
      <p><b>Execution of a projected DG</b> (<code>DG.Exec</code>): node I runs on processor proc I at clock time I; input link k of a processor comes from the processor that link
      points back to, through lat k registers (lat = sᵀe; 0 = broadcast or fan-in). <code>Exec.Run arr</code>: at every scheduled (processor, clock) the cell applies its operation to what
      its links carry, and a link whose producer is idle at that clock carries what the host feeds. <code>Exec.run_correct</code>: if the space-time map is one-to-one, the links are
      uniform, the host feeds the DG boundary values and the DG is acyclic, then <i>every</i> run outputs at (proc I, time I) the value of DG node I; <code>Exec.run_exists</code>: such a run exists.
      The theorem does not depend on the dimension: the same proof serves 1D (FIR) and 2D (matrix) arrays.</p>
      <p><b>FIR arrays</b> (§7.3): the FIR DG in each edge orientation the book uses (input or result edge reversed, p. 198) has closed-form node values (<code>firNode_solves</code>);
      <code>firArray_correct</code>: every run of the array of a feasible design outputs y(n) = Σ w<sub>j</sub>x(n − j) for any taps; <code>designs_compute_fir</code>: B1, B2, F, R1, R2, dual R2, W1, W2,
      dual W2 and Example 7.4.1 all compute the filter.</p>
      <p><b>Matrix multiplication</b> (§7.5): node (i, j, t) does c += a·b with edges a = (0,1,0), b = (1,0,0), c = (0,0,1). A mapping (d, Pᵀ, s) with Pᵀd = 0, sᵀd ≠ 0 and rank Pᵀ = 2 makes
      [Pᵀ; sᵀ] nonsingular (<code>Mapping3.det_ne_zero</code>, by Cramer's rule), so no two nodes share a processor and a clock (<code>Mapping3.injective</code>); <code>matArray_correct</code>: every
      feasible mapping gives a 2D array that computes C = AB. Solutions 1–6 are feasible with HUE 1, 1, 1/2, 1/3, 1, 1/4 (<code>matSols_feasible</code>, <code>matSols_hue</code>) and Table 7.9 holds
      (<code>table79</code>). The printed Solutions 2 and 7 have Pᵀd ≠ 0 (<code>sol2_printed_bad</code>, <code>sol7_printed_bad</code>, <a href="#lean/errata">E15, E16</a>); Solution 2 with Pᵀ row (0 1 1) matches Table 7.9.</p>
      <p><b>DGs with delays</b> (§7.6): iteration l of node I runs at sᵀI + l·N′·|sᵀd|. An edge e with w delays is met in every iteration iff sᵀe + w·N′·|sᵀd| ≥ T<sub>x</sub> (<code>delaySched_iff</code>, (7.24)).
      Example 7.6.1 (d = (0, 1), N′ = 4, T = 1): the inequalities are s₂ ≥ 1, s₁ ≥ 1, 15s₂ − s₁ ≥ 1 (<code>ex761_ineq</code>); s = (1, 1), p = (1, 0) give link delays 1, 1, 14 (<code>table710</code>; the header
      |sᵀe| of Table 7.10 should read |sᵀd|, <a href="#lean/errata">E17</a>).</p>
      <p><b>Tools.</b> MCP <code>systolic_matmul</code> / POST /api/systolic/matmul runs any mapping clock by clock on A and B and compares with A·B; MCP <code>systolic_delays</code> /
      POST /api/systolic/delays evaluates (7.24). Not yet in Lean: the clock-level theorem for DGs with loops (the schedule condition above is proved).</p>`,
    generality: `<div class="mathbox">every transformation at the widest scope it is proved for &nbsp;·&nbsp; GDFG α: loops, nonlinear multi-input nodes, any value type α with a zero</div>
      <p><b>Why.</b> A rule is only as useful to the design-space explorer as its scope: a theorem proved for the FIR filter, for linear SFGs or for one figure cannot be applied to a new circuit.
      This page records the audit of every formalized transformation (Dec 2026): what each theorem needed, which hypotheses were not essential, and the widened theorems.</p>
      <table class="mtab"><tr><th>Transformation</th><th>Before</th><th>Now proved for</th><th>Lean</th></tr>
      <tr><td>Retiming (Ch. 4)</td><td>function only on linear SFGs</td><td>every DFG: loops, nonlinear nodes, any value type; node v delayed by r(v). Nonlinear nodes with r(v) &gt; 0 must map zeros to zero (registers start at 0); a counterexample shows this cannot be dropped</td><td><code>GDFG.retime_sol</code>, <code>retime_sol_io</code>, <code>retime_unique</code>, <code>retime_needs_zero</code></td></tr>
      <tr><td>Cutset pipelining (§3.2)</td><td>linear SFGs, single-input DFG nodes</td><td>every DFG with a feed-forward cut, k levels; exactly k delays per cutset edge</td><td><code>GDFG.pipeline_sol</code>, <code>pipeline_ins_cut</code></td></tr>
      <tr><td>Fine-grain pipelining (§3.2.2)</td><td>Fig. 3.8 instance + separate pieces</td><td>every DFG: node split then pipelining, as one theorem</td><td><code>GDFG.fineGrain_sol</code></td></tr>
      <tr><td>Look-ahead / parallel IIR (§10.5)</td><td>first order only</td><td>any state recursion (linear or not, any order) for correctness; linear recursions of any order N get the fixed loop matrix A<sup>L</sup>; every N-th order scalar recursion via the companion form (Example 10.5.3 is N = 2, L = 3)</td><td><code>LookAhead.blockRec_correct</code>, <code>lin_lookahead</code>, <code>blockLin_correct</code>, <code>blockScalar_correct</code></td></tr>
      <tr><td>Cascade reordering</td><td>FIR (convolution) semantics; IIR open</td><td>any two causal LTI systems, recursive SFGs included: every causal LTI system is the convolution with its impulse response</td><td><code>lti_eq_conv</code>, <code>lti_cascade_comm</code>, <code>SFG.iir_cascade_comm</code></td></tr>
      <tr><td>Fast FIR (FFA, nested)</td><td>N a multiple of the block size</td><td>any N (zero-padding to ⌈N/L⌉ taps per sub-filter)</td><td><code>FastFIR.ffa_any_length</code>, <code>nested_any_length</code></td></tr>
      <tr><td>Polyphase decomposition, parallel and fast FIR, nesting, transposed fast FIR (§9.2)</td><td>integers, finite impulse responses, integer tables</td><td>any commutative ring (e.g. W-bit two's-complement words), infinite impulse responses, tables with fractions or delays when the ring has them</td><td><code>Polyphase.polyphase_matrix</code>, <code>PFA.correct</code>, <code>PFA.implS_correct</code>, <code>PFA.transpose_valid</code>, <code>PFA.ofConv_valid</code></td></tr>
      <tr><td>Block replacement (Fig. 9.13)</td><td>not formalized</td><td>any block with the same function, in any circuit, clocked and recursive ones included, over any commutative ring</td><td><code>Arch.Ctx.replace</code>, <code>Arch.clocked_replace</code></td></tr>
      <tr><td>Unfolding, folding, node split, block processing of any time-invariant or finite-memory system</td><td>integer signals</td><td>any value type α with a zero (fixed-point words, floating point, bit vectors, tuples)</td><td><code>unfold_sol</code>, <code>Fold.Folding.folded_correct</code>, <code>GDFG.split_sol</code>, <code>blocked_timeInvariant_iff</code>, <code>blockFM_correct</code></td></tr>
      </table>
      <p><b>Already at full scope</b> (no change needed): transposition (every SISO SFG with a source input and a sink output, loops included; nonlinear DFGs fail: <code>squareThenDouble</code>);
      unfolding and folding (any DFG); the systolic mapping (any dimension); Cook–Toom (any N, L, distinct points) and Winograd (any coprime moduli).</p>
      <p><b>Hypotheses that are essential</b> (each has a counterexample in Lean): linearity for transposition and for FFAs (<code>ffa2_nonlinear_fails</code>); a feed-forward cut for pipelining
      (<code>SFG.iir1Cut_invalid</code>); zero-preserving nodes for retiming/pipelining nonlinear DFGs (<code>GDFG.retime_needs_zero</code>, <code>FnDFG.latch_offset_counterexample</code>);
      a finite impulse response for FIR block structures and FFAs (<code>SFG.iir1_not_fir</code>).</p>
      <p><b>Still narrower than possible.</b> The remaining linear theorems (SFG transposition, the serial FIR SFG, linear look-ahead, LTI) are proved over the integers ℤ; the identities hold in every
      commutative ring (e.g. W-bit two's-complement words, ℤ/2<sup>W</sup>), but the Lean proofs are not yet stated for a general ring. Fast convolution is over ℚ (any field would do).
      The clock-level systolic theorem for DGs with loops, and the metric formulas of a combined cascade graph, are still open.</p>`,
    strengthfir: `<div class="mathbox">H(z) = Σ<sub>i</sub> z<sup>−i</sup> H<sub>i</sub>(z<sup>L</sup>) &nbsp;·&nbsp; Y = <b>H</b> X, <b>H</b> pseudocirculant &nbsp;·&nbsp; fast: <b>H</b> = Q · diag(A H) · P with fewer than L² sub-filters</div>
      <p><b>Strength reduction</b> replaces a costly operation by cheaper ones (§9.1, p. 255 [269]). In a parallel FIR filter the costly part is the set of sub-filters, so an algorithm with fewer sub-filters and a few more
      additions saves area and power at the same sample rate.</p>
      <p><b>General setting.</b> Signals are power series over <i>any commutative ring</i> R (<code>Ser R</code>, z is the delay): integers, rationals, W-bit two's-complement words. Impulse responses may be infinite.
      <code>Ser.mul_eq_conv</code> ties the product of series to the convolution used on the other pages.</p>
      <table class="mtab"><tr><th>Step</th><th>Statement, for every L ≥ 1</th><th>Lean</th></tr>
      <tr><td>Polyphase decomposition (p. 256–260 [270–274])</td><td>every f is Σ z<sup>i</sup>·f<sub>i</sub>(z<sup>L</sup>), with f<sub>i</sub>(m) = f(Lm + i)</td><td><code>Polyphase.polyphase_decomp</code></td></tr>
      <tr><td>Block filter as a matrix</td><td>phase j of h·x is row j of the pseudocirculant matrix of the h<sub>i</sub> times the phases of x; the entries above the diagonal carry one block delay</td><td><code>Polyphase.polyphase_matrix</code>, <code>pseudoCirc_flip</code></td></tr>
      <tr><td>Sub-filters</td><td>phase i of an N-tap filter has ⌈(N − i)/L⌉ taps; together N, so plain L-parallel needs L·N multipliers, also when L does not divide N</td><td><code>Polyphase.phase_support</code>, <code>subLen_sum</code>, <code>plain_mults</code></td></tr>
      <tr><td>Parallel filter algorithm</td><td>tables (P, A, Q) with entries in Ser R; the finite check <code>Valid</code> implies the right output for all h and x</td><td><code>PFA.correct</code>, <code>PFA.correct_serial</code></td></tr>
      <tr><td>Transposition (p. 264–266 [278–280])</td><td>reversing a valid algorithm gives a valid algorithm with the same sub-filters</td><td><code>PFA.transpose_valid</code>, <code>transpose_subfilters</code></td></tr>
      <tr><td>From a fast convolution</td><td>every valid L × L linear convolution (Cook–Toom, Winograd, fractions allowed when R contains them) gives a parallel filter</td><td><code>PFA.ofConv_valid</code></td></tr>
      <tr><td>Nesting</td><td>any list of valid algorithms, applied one inside the other</td><td><code>PFA.implS_correct</code></td></tr></table>
      <p><b>Book algorithms.</b> The 2-parallel filter with H₀ + H₁, the 3-parallel one with 6 sub-filters, and the version with H₀ − H₁ (p. 262 [276], <code>FastFIR.ffa2d_valid</code>), which can have smaller coefficients when neighbouring
      taps are alike. All of them, and their transposed forms, are in the Explorer under <a href="#explorer">Fast FIR</a>, which also lists the taps of every sub-filter.</p>`,
    multiplier: `<div class="mathbox">p = a·b = Σ<sub>dots</sub> 2<sup>column</sup>·bit &nbsp;·&nbsp; a + b + c = sum + 2·carry &nbsp;·&nbsp; dots → adder tree → final adder</div>
      <p><b>Every parallel multiplier has three parts.</b> (1) The <i>dots</i>: one bit a<sub>i</sub>·b<sub>j</sub> per AND gate, in column i + j, so it is worth 2<sup>i+j</sup>. (2) The <i>adder tree</i>: full adders take three dots of one column and give back a sum in the same column and a carry in the next one. (3) When only two rows are left, one ordinary <i>final adder</i> adds them.</p>
      <div class="dk-kb" data-n="4" data-tree="wallace" data-pick="signed"></div>
      <p><b>Why it is right.</b> A full adder keeps the weighted total, because a + b + c = sum + 2·carry (<code>Mul.fa_value</code>). So the total is the same after every stage (<code>Mul.Reduces.value</code>), it starts as a·b (<code>Mul.andMatrix_value</code>), and a number has only one binary form (<code>Mul.trees_agree</code>). This is <code>Mul.multiplier_correct</code>, proved for every wordlength and every order of adding. The Explorer shows these totals for numbers you choose, in the pane Weighted totals, and the dots in the pane Dependence graph.</p>
      <table class="mtab"><tr><th>part</th><th>choices</th><th>page</th></tr>
      <tr><td>dots</td><td>AND rows, signed (Baugh–Wooley) rows, Booth rows</td><td><a href="#lean/booth-rows">Booth and signed rows</a></td></tr>
      <tr><td>adder tree</td><td>carry-save array, Wallace, Dadda, or any other wiring</td><td><a href="#lean/adder-tree">Array, Wallace and Dadda trees</a></td></tr>
      <tr><td>final adder</td><td>ripple-carry (small, slow) or a fast one such as the tree adder of Fig. E.4</td><td></td></tr></table>
      <p><b>As a data flow architecture.</b> The product is a sum of rows, p = Σ a·b<sub>i</sub>·2<sup>i</sup>, and for given b it is linear in a. So a multiplier has a signal-flow graph, like an FIR filter with the bits of b as coefficients: a branch b<sub>i</sub>·2<sup>i</sup> is one row of AND gates and a shift, a node adds two rows. The Explorer starts there, and Transpose, Pipeline cut, Retime, Unfold and Fold work on it. Inside a row adder are full adders. A full adder is not linear (its carry is a majority), so at that level there is a data-flow graph and a block diagram, but no signal-flow graph.</p>
      <table class="mtab"><tr><th>order of the additions</th><th>recursion</th><th>longest path, N rows</th><th>Lean</th></tr>
      <tr><td>row after row (array)</td><td>s ← s + d<sub>i</sub>·2<sup>i</sup>·a</td><td>N − 1 additions</td><td><code>Mul.shiftAdd_correct</code></td></tr>
      <tr><td>Horner's rule, (13.5)</td><td>s ← 2·s + d<sub>i</sub>·a, most significant first</td><td>N − 1 additions</td><td><code>Mul.horner_correct</code></td></tr>
      <tr><td>tree of row adders</td><td>any two rows first</td><td>⌈log₂N⌉ additions</td><td><code>Mul.SumTree.multiplies</code></td></tr></table>
      <p>All three are proved for any digits and any base, so they hold for AND rows (bits, base 2) and for Booth rows (digits −2 … 2, base 4). Horner's form folded onto one adder is the classic shift-and-add multiplier.</p>
      <p><b>Can one form be turned into another?</b> Yes, with rules that never change the product: <a href="#lean/mul-rules">Multiplier conversion rules</a>.</p>
      <p class="muted">Book: App. E.3 (p. 758–761 [766–769]), §13.2 (p. 478–489 [489–500]). Delays are in XOR gate delays: AND ½, half adder 1, full adder 2 (1 from its fast input), final adder w + 1 (ripple) or 2⌈log₂w⌉ + 2 (fast). This is a common gate model, not from the book.</p>`,
    addertree: `<div class="mathbox">height h → ⌈2h/3⌉ per stage at best &nbsp;·&nbsp; full adders = dots in − dots left &nbsp;·&nbsp; Dadda heights 2, 3, 4, 6, 9, 13, …</div>
      <p>The three classical forms add the same dots. They differ only in which wires meet in which adder.</p>
      <div class="dk-kb" data-n="8" data-tree="wallace" data-pick="tree"></div>
      <table class="mtab"><tr><th>tree</th><th>rule</th><th>8 × 8: full / half adders</th><th>stages</th><th>final adder</th></tr>
      <tr><td><b>Carry-save array</b> (§13.2.1.2, p. 483 [494])</td><td>one row more in every stage</td><td>42 / 7</td><td>7</td><td>7 bits</td></tr>
      <tr><td><b>Wallace</b> (Fig. E.5, E.6, p. 758 [766])</td><td>rows in groups of three, as early as possible</td><td>38 / 15</td><td>4</td><td>10 bits</td></tr>
      <tr><td><b>Dadda</b> (Fig. E.7, p. 759 [767])</td><td>only as many adders as the next height 6, 4, 3, 2 needs</td><td>35 / 7</td><td>4</td><td>14 bits</td></tr></table>
      <p>The Wallace and Dadda numbers are the book's (p. 759–761), counted again on the graphs of the Explorer. The book counts the last two rows as a stage of their own (<a href="#lean/errata">erratum E20</a>).</p>
      <ul><li><code>Mul.adder_count</code>: every full adder removes exactly one dot, so <b>full adders = dots in − dots left</b>, whatever the wiring. Dadda needs fewer only because it leaves more dots to the final adder: 64 − 35 = 29 against 64 − 38 = 26.</li>
      <li><code>Mul.stage_height</code>, <code>Mul.stage_capacity</code>: one stage brings height h to ⌈2h/3⌉ at best, and it can reach d exactly from h ≤ ⌊3d/2⌋. Backwards from 2 this gives 2, 3, 4, 6, 9, 13, …</li>
      <li>Dadda, N × N unsigned: N² − 4N + 3 full adders, N − 1 half adders, a final adder of 2N − 2 bits (tested for N = 4 to 16).</li></ul>
      <p>Turn one tree into another in the Explorer with ⟱ Reduce › Convert to, step by step. The rules are on <a href="#lean/mul-rules">Multiplier conversion rules</a>.</p>`,
    boothrows: `<div class="mathbox">b′<sub>i</sub> = −2b<sub>2i+1</sub> + b<sub>2i</sub> + b<sub>2i−1</sub> &nbsp;(13.10) &nbsp;·&nbsp; b = Σ b′<sub>i</sub>·4<sup>i</sup> &nbsp;(13.11) &nbsp;·&nbsp; −x = (1 − x) − 1</div>
      <p><b>Booth</b> reads the multiplier b in overlapping groups of three bits. Every group gives a digit −2, −1, 0, 1 or 2 (Table 13.1), so there is one row per two bits. A row is digit·a: a shifted left for ±2, inverted plus 1 for a negative digit. Fewer rows need fewer adders and fewer stages; each row needs an encoder and each dot a selector instead of an AND gate.</p>
      <div class="dk-kb" data-n="8" data-tree="dadda" data-rows="booth" data-pick="rows"></div>
      <table class="mtab"><tr><th>b<sub>2i+1</sub> b<sub>2i</sub> b<sub>2i−1</sub></th><th>000</th><th>001</th><th>010</th><th>011</th><th>100</th><th>101</th><th>110</th><th>111</th></tr><tr><td>digit</td><td>0</td><td>+1</td><td>+1</td><td>+2</td><td>−2</td><td>−1</td><td>−1</td><td>0</td></tr></table>
      <ul><li><code>Mul.string_rule</code>: x·2ᵏ = x·2ᵏ⁺¹ − x·2ᵏ. A run of ones is one subtraction and one addition at its ends; that is (13.8).</li>
      <li><code>Mul.boothS_correct</code>, <code>Mul.booth_correct</code>: the digits add up to b, signed, and unsigned with one more digit.</li>
      <li><code>Mul.booth_multiplies_signed</code>, <code>Mul.booth_multiplies_unsigned</code>: the rows, with their sign bits and constants, add up to a·b. Proved for every wordlength.</li></ul>
      <p><b>Signed numbers without Booth (Baugh–Wooley, §13.2.2).</b> The top bit of a two's-complement number has weight −2<sup>N−1</sup>, so some dots count negative. Rule N turns each into an inverted dot, −x = (1 − x) − 1, and all the −1s add up to a few constant 1s (<code>Mul.complement_rule</code>, <code>Mul.baughWooley_correct</code>). Every dot is positive again and any tree can add them.</p>
      <p class="muted">Book: §13.2.2 (p. 484–486 [495–497]), §13.2.3, (13.8)–(13.11), Table 13.1 (p. 486–488 [497–499]). In the drawing: violet = Booth row bit, hollow = inverted, 1 = constant.</p>`,
    mulrules: `<div class="mathbox">W: exchange two wires of one column &nbsp;·&nbsp; Z: x + 0 + 0 = x &nbsp;·&nbsp; S: x·2ᵏ = x·2ᵏ⁺¹ − x·2ᵏ &nbsp;·&nbsp; N: −x = (1 − x) − 1</div>
      <p><b>Is there a general rule that turns one multiplier form into another?</b> Yes. Two rules are enough for the adder tree, and two more change the rows.</p>
      <table class="mtab"><tr><th>rule</th><th>what it does</th><th>why the product stays</th><th>Lean</th></tr>
      <tr><td><b>W</b> exchange</td><td>two wires of the same column change places, as long as no loop appears</td><td>they have the same weight, so the total does not notice</td><td><code>Mul.conserve</code></td></tr>
      <tr><td><b>Z</b> idle adder</td><td>put in or take out an adder with one used input; a half adder is a full adder with one input 0</td><td>x + 0 + 0 = x, carry 0</td><td><code>Mul.idle_fa</code>, <code>Mul.ha_is_fa</code></td></tr>
      <tr><td><b>S</b> string</td><td>x·2ᵏ becomes x·2ᵏ⁺¹ − x·2ᵏ</td><td>2 − 1 = 1</td><td><code>Mul.string_rule</code></td></tr>
      <tr><td><b>N</b> complement</td><td>a negative dot becomes an inverted dot and a constant</td><td>−x = (1 − x) − 1</td><td><code>Mul.complement_rule</code></td></tr></table>
      <h4>Whole rows: any order of the additions</h4>
      <p>Drawn in whole rows, the multiplier is a signal-flow graph, and its forms differ only in the order in which the rows are added (<code>Mul.SumTree.multiplies</code>, <code>Mul.horner_correct</code>). Here the general rules for linear circuits apply as well. ⊞ Full adders then opens the row adders, and the rules W and Z work on their single wires.</p>
      <h4>Any tree to any other tree: W and Z</h4>
      <p><code>Mul.swaps_connect</code>: two valid trees with the same number of adders in every column are connected by exchanges alone. Rule Z first makes the numbers equal. So array ↔ Wallace ↔ Dadda, and every tree in between, form one family. The proof is also the method: go through the columns from the right, and for each adder of the target bring its inputs in by exchanges. Every state on the way is a correct multiplier.</p>
      <table class="mtab"><tr><th>8 × 8 unsigned</th><th>exchanges (W)</th><th>idle adders (Z)</th></tr><tr><td>array → Wallace</td><td>65</td><td>6</td></tr><tr><td>array → Dadda</td><td>58</td><td>7</td></tr><tr><td>Wallace → Dadda</td><td>47</td><td>11</td></tr></table>
      <p class="muted">Counts of this method, not the smallest possible numbers. Watch them one by one in the Explorer: ⟱ Reduce › Convert to.</p>
      <h4>AND rows to Booth rows: S and N</h4>
      <p>Exchanges never change the dots, and Booth has other dots. So Booth needs the string rule on the bits of b, then the complement rule for the negative rows. After that W and Z work again on the new dots.</p>
      <h4>What else the rules give</h4>
      <p>⇅ Rewire uses W to feed late bits into the last adders: the 8 × 8 Dadda tree goes from 8.5 to 6.5 gate delays with the same adders. An adder tree has no feedback, so registers can be put between any two stages, also with inverters and constant 1s; only the first products after a reset are then not valid (<code>GDFG.retime_comb</code>).</p>
      <p class="muted">Not the same as replacing a block by an equal block (<a href="#lean/archmap">Algorithm-architecture transformation</a>): after an exchange the single sum and carry bits are different, only their weighted total is the same.</p>`,
    archmap: `<div class="mathbox">block a ≡ block b &nbsp;⇒&nbsp; C[a] ≡ C[b] for every surrounding circuit C &nbsp;·&nbsp; a<b>u</b> ± b<b>v</b>, b<b>u</b> ∓ a<b>v</b>: 4 multipliers → 3</div>
      <p><b>Idea.</b> An algorithm (a factorization of a matrix) and an architecture (a circuit) are two views of one object. A change of the algorithm that keeps the function is a legal change of the circuit, wherever the block sits
      (§9.3.1, Fig. 9.13, p. 281 [295]).</p>
      <p><b>The object.</b> <code>Arch R</code>: matrix stages (gain 0, ±1 or a multiplier per branch), arbitrary boxes, one after the other (<code>seq</code>) or side by side (<code>par</code>). It has a function (<code>eval</code>), and
      multiplier and adder counts read off the structure. R is any commutative ring.</p>
      <table class="mtab"><tr><th>Result</th><th>Statement</th><th>Lean</th></tr>
      <tr><td>Replacement</td><td>equivalent blocks can be exchanged in any context, any number of times</td><td><code>Arch.Ctx.replace</code>, <code>Arch.Derives.sound</code></td></tr>
      <tr><td>Also inside a clocked circuit</td><td>with registers and feedback around the block, every output in every clock stays the same</td><td><code>Arch.clocked_replace</code></td></tr>
      <tr><td>Exact saving</td><td>the total changes by exactly the difference of the two blocks, for multipliers and for adders</td><td><code>Arch.Ctx.replace_mults</code>, <code>Ctx.replace_adds</code>, <code>strength_in_context</code></td></tr>
      <tr><td>When it pays</td><td>area drops iff A<sub>M</sub> · (multipliers saved) &gt; A<sub>A</sub> · (adders added)</td><td><code>Arch.strength_pays_iff</code></td></tr>
      <tr><td>Completeness of the check</td><td>two linear architectures are equivalent as soon as they have the same transfer matrix; this is what the tool computes, exactly</td><td><code>Arch.equiv_of_implements</code></td></tr>
      <tr><td>Transposition</td><td>the reversed circuit has the transposed matrix, the same multipliers, and adders + inputs = the old adders + outputs</td><td><code>Arch.toMat_transpose</code>, <code>mults_transpose</code>, <code>adds_transpose</code></td></tr></table>
      <p><b>Seeing the equivalence.</b> Every output of a linear circuit is a weighted sum of its inputs (<code>Arch.eval_eq</code>). The weight of one input in one output is found by following every path between them, multiplying the gains
      along each path and adding the paths. Example: after the 3-multiplier rule the path a = c<sub>3</sub> has become two paths, (c<sub>3</sub> − c<sub>5</sub>) and c<sub>5</sub>. They add up to c<sub>3</sub> again, because c<sub>5</sub> cancels.
      The <a href="#lean/transfer-matrix">Transfer matrix</a> page explains this; the pane of that name in the <a href="#explorer">Explorer</a> shows the table of all weights next to the drawing; click a weight to light up its paths and see what cancels. On MCP: <code>transfer_matrix</code>.</p>
      <p><b>Mapping rules of Fig. 9.13.</b> Rotator and XC blocks in 4- and 3-multiplier form (<code>Arch.xc_eq_xc3</code>, <code>rot_eq_rot3</code>, <code>rot_eq_xc_reversed</code>), merging two rotators (<code>rot_rot</code>), a rotation by π/4
      (<code>rot_quarter</code>), and the two shapes the tool looks for in any graph: symmetric [a b; b d] (<code>sym4_eq_sym3</code>) and rotating [a −b; b d] (<code>skew4_eq_skew3</code>), each with 3 multipliers and 3 adders instead of 4 and 2.</p>
      <p><b>Orthogonal transforms</b> (<code>Arch.OrthTransform</code>): a matrix with orthogonal rows and invertible weights. The inverse is the weighted transpose (<code>inv_fwd</code>, <code>fwd_inv</code>), energy is preserved (<code>parseval</code>),
      separable 2-D transforms invert (<code>inv2_fwd2</code>), and an architecture of the transform, reversed, computes the inverse (<code>inverse_by_transposition</code>).</p>
      <p><b>Use it:</b> <a href="#explorer">Explorer</a> › Alg–arch map, MCP <code>apply_global_rewrite</code> with op <code>archmap</code>.</p>`,
    tmatrix: `<div class="mathbox">y = M·x &nbsp;·&nbsp; M<sub>oi</sub> = Σ<sub>paths i → o</sub> Π (gains on the path) · z<sup>−delays</sup> &nbsp;·&nbsp; M<sub>A</sub> = M<sub>B</sub> ⇒ A ≡ B</div>
      <p><b>In words.</b> Every output of a linear circuit is a weighted sum of its inputs. The transfer matrix is the table of these weights: one row per output, one column per input. Two circuits with the same table give the same outputs
      for every input, however different they look. So to understand an equivalence, compare the tables.</p>
      <p><b>How to read a weight off a circuit.</b> Follow every path from the input to the output, multiply the gains along each path, and add the paths. A delay on the path multiplies by z<sup>−1</sup>.</p>
      <p><b>Worked example: 4 multipliers → 3</b> (Fig. 9.13, p. 281 [295]). The block computes p = a·u + b·v and q = b·u − a·v.</p>
      <table class="mtab"><tr><th>Weight</th><th>4 multipliers: one path</th><th>3 multipliers: paths through the shared product b·(u + v)</th><th>Sum</th></tr>
      <tr><td>u in p</td><td>a</td><td>(a − b) + b</td><td>a, because b cancels</td></tr>
      <tr><td>v in p</td><td>b</td><td>b</td><td>b</td></tr>
      <tr><td>u in q</td><td>b</td><td>b</td><td>b</td></tr>
      <tr><td>v in q</td><td>−a</td><td>b − (a + b)</td><td>−a, because b cancels</td></tr></table>
      <p>Same table, so the blocks are interchangeable; the two new gains a − b and a + b are constants computed once, so one multiplication is saved for one more addition (<code>Arch.xc_eq_xc3</code>).</p>
      <table class="mtab"><tr><th>Result</th><th>Statement</th><th>Lean</th></tr>
      <tr><td>The table is enough</td><td>the outputs are the matrix times the inputs, over any commutative ring</td><td><code>Arch.eval_eq</code></td></tr>
      <tr><td>Equal tables</td><td>two linear architectures with the same matrix compute the same function</td><td><code>Arch.equiv_of_implements</code></td></tr>
      <tr><td>One after the other</td><td>the matrix of a cascade is the product of the matrices</td><td><code>Arch.Implements.seq</code></td></tr>
      <tr><td>Reversed circuit</td><td>the matrix is transposed</td><td><code>Arch.toMat_transpose</code></td></tr></table>
      <p><b>Try it.</b> The Transfer matrix pane of the <a href="#explorer">Explorer</a> shows this table next to the drawing of any design. Click a weight to light up its paths and see which terms cancel. On MCP: <code>transfer_matrix</code>.
      The pane computes the table exactly; that program is tested, not itself proved in Lean. Recursive designs have endless weights, so they are compared over the first 8 clocks.</p>
      <p>Used in <a href="#lean/archmap">Algorithm-architecture transformation</a> and <a href="#lean/dctarch">DCT architectures</a>.</p>`,
    dct: `<div class="mathbox">X(k) = e(k) Σ<sub>n</sub> x(n) cos((2n + 1)kπ/2N) &nbsp;·&nbsp; x(n) = (2/N) Σ<sub>k</sub> e(k) X(k) cos((2n + 1)kπ/2N) &nbsp;·&nbsp; e(0) = 1/√2, e(k) = 1</div>
      <p><b>The problem</b> (§9.3, (9.46)–(9.48), p. 277 [291]): given N samples, produce the N outputs X(k), one block per clock. The matrix is <code>DCT.D C r</code>, with r in the place of 1/√2.</p>
      <p><b>What a cosine is here.</b> The proofs use only the algebra of cosines, so they hold for real numbers and for exact symbolic ones. <code>CosSeq R N</code> is a sequence c(i) in a commutative ring with c(0) = 1, c(N) = 0 and the product formula
      2·c(a)·c(b) = c(a + b) + c(a − b); c(i) stands for cos(iπ/2N). Such a sequence follows from one number t with T<sub>N</sub>(t) = 0, T<sub>N</sub> the Chebyshev polynomial (<code>CosSeq.ofRoot</code>), and exists for every N = 2ᵏ
      (<code>exists_pow_two</code>, by adjoining square roots), so the theorems are not about nothing.</p>
      <p><b>Inverse.</b> <code>DCT.orth</code>: the rows of D are orthogonal, which makes the DCT an orthogonal transform in the sense of <a href="#lean/archmap">Algorithm-architecture transformation</a>, and <code>DCT.idct_dct</code>: (9.47) undoes (9.46). The proof is the telescoping sum of
      2·sin·cos terms. It needs the sines to be cancellable (<code>CosSeq.Regular</code>), which is proved for every N = 2ᵏ when 2 is invertible (<code>regular_pow_two</code>).</p>
      <p><b>Reversed circuits.</b> <code>DCT.idct_of_dct</code>: any architecture of the DCT, transposed and with the output scaled by 2/N, is an inverse DCT. So each structure of <a href="#lean/dctarch">DCT architectures</a> gives an inverse DCT with the same number of multipliers.</p>
      <p><b>Use it:</b> <a href="#explorer">Explorer</a> › Design ▾ › DCT (N = 2, 4, 8, 16, forward or inverse), MCP <code>dct_design</code>.</p>`,
    dctarch: `<div class="mathbox">8-point DCT: 57 → 22 → 16 → 13 multiplications &nbsp;·&nbsp; N = 2ᵏ: N(N − 1) + 1 → (N² + 2)/3 → (N/2)·log₂N + 1</div>
      <table class="mtab"><tr><th>Architecture</th><th>N</th><th>Multipliers</th><th>N = 8: M / A</th><th>Lean</th></tr>
      <tr><td>Direct form (9.46)</td><td>any</td><td>N(N − 1) + 1</td><td>57 / 56</td><td><code>DCT.direct_correct</code>, <code>direct_cost</code></td></tr>
      <tr><td>Even–odd decomposition, applied again to the even half (Fig. 9.10, 9.12, p. 278–280 [292–294])</td><td>2ᵏ</td><td>(N² + 2)/3</td><td>22 / 28</td><td><code>DCT.evenOdd_correct</code>, <code>evenOdd_cost</code></td></tr>
      <tr><td>Rotators with 4 multipliers (Fig. 9.13)</td><td>8</td><td>16</td><td>16 / 28</td><td><code>DCT.fig914With_rot</code></td></tr>
      <tr><td>Rotators with 3 multipliers (Fig. 9.14, p. 282 [296])</td><td>8</td><td>13</td><td>13 / 31</td><td><code>DCT.fig914_correct</code>, <code>fig914_cost</code></td></tr>
      <tr><td>Fast DCT, decimation in frequency (§9.3.2, Fig. 9.16, 9.17, p. 281–286 [295–300])</td><td>2ᵏ</td><td>(N/2)·log₂N + 1</td><td>13 / 29</td><td><code>DCT.fast_correct</code>, <code>fast_cost</code></td></tr></table>
      <p>Every row is proved equal to the matrix of the definition, for every ring with a cosine sequence; the counts are proved for the same objects. The "+ 1" is the multiplier for e(0) = 1/√2.</p>
      <p><b>The mapping step.</b> <code>DCT.fig914_derives</code> obtains the 13-multiplier circuit from the 16-multiplier one by replacing its three rotators, one at a time, with the rule of Fig. 9.13. The Explorer does the same on the drawing.</p>
      <p><b>Fast DCT.</b> Splitting the outputs into even and odd k and writing the odd half with 1/(2c(2n + 1)) leaves two DCTs of half the size and a chain of additions. The reciprocals must exist: <code>CosSeq.exists_secants</code> shows it for every N = 2ᵏ.</p>
      <p><b>Book check.</b> The book counts 56 multiplications for the direct form (p. 277 [291]). The matrix has 57 gains different from ±1 when e(0) is counted once; see erratum E19.</p>
      <p><b>Graphs.</b> <code>lake exe dspkb-rules dct</code> writes these Lean values as signal-flow graphs into <a href="static/api/dct.json">dct.json</a> (checked at /healthz). The server recomputes the transfer matrix of every graph in exact arithmetic
      with x<sup>2N</sup> = −1, not with rounded cosines.</p>`,
    fastconv: `<div class="mathbox">s = C · diag(A h) · (D x) &nbsp;·&nbsp; valid ⇔ Σ<sub>i</sub> C[k][i]·A[i][a]·D[i][b] = τ(k, a, b) &nbsp;·&nbsp; Cook–Toom: L + N − 1 mults &nbsp;·&nbsp;
        Winograd: s ≡ Σ s<sub>i</sub>N<sub>i</sub>M<sub>i</sub> (mod m)</div>
      <p><b>Book.</b> "the general form of these fast convolution algorithms" is s = C H D x (8.19), with the coefficient pre-additions precomputed (Ch. 8, p. 227–251 [242–266]).
      Cook–Toom evaluates h and x at L + N − 1 points and interpolates (Algorithm 8.2.1, p. 229 [244]); Winograd reduces modulo coprime factors of m(p) and reconstructs with the
      Chinese remainder theorem (Theorem 8.3.2, p. 238 [253]; Algorithm 8.3.1, p. 240 [255]).</p>
      <p><b>Normal form</b> (<code>FastConv.FC</code>): A (mults × N), D (mults × L), C (n × mults) with rational entries; <code>FC.Valid τ</code> is the finite trilinear identity above, where τ is the
      target: linear [a + b = k], cyclic [a + b ≡ k mod n], or the product mod pⁿ + 1. <code>FC.eval_correct</code>: a valid algorithm computes the target for <i>all</i> h and x.
      A concrete algorithm is checked by <code>FC.check</code> in exact rationals (<code>decide +kernel</code>).</p>
      <p><b>Cook–Toom</b> (§8.2): <code>cookToom N L β</code> builds A, D from the Vandermonde rows βᵢᵃ and C from the Lagrange basis polynomials. <code>cookToom_valid</code>: for every N, L and
      every L + N − 1 distinct points the algorithm is valid, with L + N − 1 multiplications (<code>cookToom_mults</code>). The proof is the Lagrange identity Σᵢ βᵢᵉ·Lᵢ(p) = pᵉ (e &lt; n), from
      "a polynomial of degree &lt; n with n distinct roots is zero" (<code>coeff_zero_of_roots</code>). <code>modCookToom_valid</code>: Algorithm 8.2.2, L + N − 2 points plus h<sub>N−1</sub>x<sub>L−1</sub>.</p>
      <p><b>Winograd</b> (§8.3): polynomials over ℚ (<code>RPoly</code>) form a commutative ring in Lean. <code>crt_poly</code> is Theorem 8.3.2 for any number of pairwise coprime moduli with Bézout
      NᵢMᵢ + nᵢmᵢ = 1 (8.37); <code>winograd_correct</code>: with m monic of degree ≥ N + L − 1, the CRT reconstruction equals h·x; <code>modWinograd_correct</code> (Algorithm 8.3.2): with deg m = N + L − 2,
      h·x = r + h<sub>N−1</sub>x<sub>L−1</sub>·m.</p>
      <p><b>Iterated and cyclic convolution</b> (§8.4, §8.5): <code>nest_valid</code>: nesting two valid linear-convolution algorithms is valid for all sizes (multiplication counts multiply);
      Example 8.4.1 is 2 × 2 inside 2 × 2, 9 multiplications for 4 × 4 (<code>ex841_valid</code>). Example 8.5.1, the 4-point cyclic convolution over (p − 1)(p + 1)(p² + 1), needs 5 (<code>ex851_valid</code>).</p>
      <p><b>Book instances, all checked</b>: (8.2) complex multiplication, Examples 8.2.1–8.2.4, 8.3.3, 8.3.4 (with their CRT tables), 8.4.1, 8.5.1, 8.5.2 and 8.6.1 (<code>ex821_valid</code> … <code>ex861_valid</code>);
      the general constructions reproduce Examples 8.2.1–8.2.4 (<code>ex821_general</code> … <code>ex824_general</code>).</p>
      <p><b>Normalization and tools.</b> <code>lake exe dspkb-rules fastconv</code> renders every instance, sample constructions, the CRT tables and the §7.5/§7.6 tables from these Lean values into
      <a href="static/api/fastconv.json">fastconv.json</a> (checked at /healthz). MCP <code>fast_convolution</code> / POST /api/fastconv builds Cook–Toom, Winograd, cyclic or iterated algorithms of any size
      with the same construction, checks FC.Valid in exact rationals and reports the multiplication and addition counts; tests/test_fastconv.py compares it with the Lean export.
      The same bilinear form underlies the fast parallel FIR filters of <a href="#lean/fastfir">Fast parallel FIR (FFA)</a>.</p>`,
  };

  async function open(id) {
    const n = find(id);
    if (n) { for (let q = n.parent; q; q = q.parent) TREE[q.id] = true; saveTree(); }
    cur = id; renderTree();
    if (!n) { $("#leandetail").innerHTML = `<p class="muted">There is no page “${esc(id)}”. Pick one from the menu on the left.</p>`; return; }
    const D = $("#leandetail");
    editor = null;
    if (n.type === "root" || n.type === "group") {   // a folder: what is in it, one line per page
      const line = (c) => `<li><a href="#lean/${c.id}">${esc(c.title)}</a>${c.full && c.full !== c.title ? ` <span class="muted">${esc(c.full)}</span>` : ""} ${mark(c)}
        ${c.children ? `<ul>${c.children.map(line).join("")}</ul>` : ""}</li>`;
      D.innerHTML = `${n.parent ? `<div class="muted">${path(n)}</div>` : ""}<h2>${esc(n.title)}</h2><p>${esc(n.note)}</p><ul class="kb-index">${n.children.map(line).join("")}</ul>
        <p class="muted small">✓ = proved in Lean ${esc(CAT.library.lean_version)}, library <code>${esc(CAT.library.name)}</code>, without Mathlib.</p>`;
      return;
    }
    if (n.status === "planned") { D.innerHTML = header(n) + `<p>Not formalized yet. Source: ${bookLink(n)}.</p>`; return; }
    if (n.type === "ontology") return openOntology(D, n);
    if (n.type === "metrics") return openMetrics(D, n);
    if (n.type === "concept") return openConcept(D, n);
    if (n.type === "conceptindex") return openConceptIndex(D, n);
    if (n.type === "xforms") return openXforms(D, n);
    if (n.type === "errata") return openErrata(D, n);

    const facts = { algrep: ["algorithm", "conv"], firdfg: ["fig124a", "dfg"], dfgprec: ["dfg", "datadriven", "prec", "intra", "inter"], classes: ["c_lsr", "c_lmr", "c_nsr", "c_nmr", "decim", "sq", "sqdec"], primitives: ["delay", "mult", "adder", "lti"], conv: ["conv", "sfg"], fir: ["fir", "direct", "transposed"],
      form: [n.onto, "transpose"], sfg: ["sfg", "transpose"], transposethm: ["transpose", "pathsum", "lin_dfg", "sqdbl"], commute: ["transpose", "cascade", "conv", "sfg"], tmetrics: ["transpose", "m_ops", "m_delays", "m_cp", "m_tinf", "m_bw", "m_par"], timing: ["m_cp", "m_rate", "m_effcp", "fig31", "fig32", "pipeline", "parallel"], cutset: ["cutset", "ffcutset", "pipeline", "fig34", "fig33"], finegrain: ["t_m", "t_a", "finegrain", "fig38", "nodesplit"], parallel: ["parallel", "s2p", "fig310", "m_par", "blockdelay"], block: ["tiby", "finmem", "polyphase", "lookahead", "unfold", "gdfg", "duality"], power: ["m_power", "m_tpd", "c_charge", "c_total", "vscale", "powerred"], lowpower: ["lowpower", "c_charge", "c_total", "vscale", "powerred", "c_reg", "m_power"], iobound: ["iobound"], converters: ["s2p", "toggle"], fastfir: ["fastfir", "ffa_valid", "m_area", "parallel", "lowpower"], rules: ["rewrite_rule", "fastfir", "transpose", "lti"], iir: ["iir", "loop", "causal_sfg", "transpose", "pipeline", "m_tinf", "lookahead", "unfold"], retiming: ["retime", "loop", "m_tinf", "pipeline", "cutset", "m_cp", "iir"], folding: ["fold", "folding_set", "lifetime", "retime", "unfold", "dfg"], lifetime: ["lifetime", "linear_lifetime_chart", "circular_lifetime_chart", "fold", "folding_set"], ppa: ["ppa", "intrinsics", "pareto", "m_power", "m_area", "vscale"], runs: ["pareto", "ppa", "rewrite_rule", "transpose", "pipeline", "unfold", "retime"] }[n.type] || [];
    if (n.type === "dependence" && !facts.length) facts.push("dg", "regular_dg", "systolic", "hue", "sched_ineq", "dfg", "fold");
    if (n.type === "systolic" && !facts.length) facts.push("systolic_exec", "systolic", "systolic_2d", "dg_delays", "hue", "sched_ineq", "dg");
    if (n.type === "generality" && !facts.length) facts.push("retime", "pipeline", "finegrain", "nodesplit", "gdfg", "lookahead", "cascade", "lti", "iir", "fastfir", "unfold", "fold");
    if (n.type === "strengthfir" && !facts.length) facts.push("strength_reduction", "polyphase", "subfilter", "fastfir", "transpose", "fast_conv");
    if (n.type === "archmap" && !facts.length) facts.push("archmap", "transfer_matrix", "strength_reduction", "rotator", "orth_transform");
    if (n.type === "tmatrix" && !facts.length) facts.push("transfer_matrix", "archmap", "orth_transform", "transpose");
    if (n.type === "dct" && !facts.length) facts.push("dct", "idct", "orth_transform");
    if (n.type === "multiplier" && !facts.length) facts.push("multiplier", "dot_matrix", "adder_tree");
    if (n.type === "addertree" && !facts.length) facts.push("adder_tree", "array_multiplier", "wallace", "dadda");
    if (n.type === "boothrows" && !facts.length) facts.push("booth", "baugh_wooley", "dot_matrix");
    if (n.type === "mulrules" && !facts.length) facts.push("wire_swap", "booth", "baugh_wooley", "adder_tree");
    if (n.type === "lookahead" && !facts.length) facts.push("lookahead", "retime", "iir");
    if (n.type === "dctarch" && !facts.length) facts.push("fast_dct", "dct", "archmap", "rotator", "strength_reduction");
    if (n.type === "fastconv" && !facts.length) facts.push("fast_conv", "cook_toom", "mod_cook_toom", "crt_poly", "winograd", "mod_winograd", "iterated_conv", "cyclic_conv", "conv_inspection", "fastfir");
    const hasSfg = n.type === "form" || n.type === "fir";
    const hasFig = n.type === "fastfir", hasRules = n.type === "rules", hasIir = n.type === "iir", hasPpa = n.type === "ppa", hasRuns = n.type === "runs";
    const tabs = [...(hasSfg ? [["sfg", "Interactive SFG"]] : []), ...(hasFig ? [["cfg", "Configure taps & parallelism"], ["fig", "Fig. 3.18 graphs"]] : []), ...(hasRules ? [["rs", "Rule set"]] : []), ...(hasIir ? [["iv", "Transformation validity on IIR"]] : []), ...(hasPpa ? [["px", "Pareto explorer"]] : []), ...(hasRuns ? [["rv", "Run viewer"]] : []), ["math", "Definition & proofs"], ["lean", "Lean 4 source"]];
    D.innerHTML = header(n) + tabBar(tabs) +
      (hasSfg ? `<div class="subpane active" data-p="sfg"><div id="sfghost"></div><p style="margin-top:14px"><button id="xl-open">Transform this filter in the Explorer ›</button>
        <span class="muted">pipeline cuts, retiming, unfolding, parallel and fast-FIR structures, each checked by the KB, plus systematic exploration</span></p></div>` : "") +
      (hasFig ? `<div class="subpane active" data-p="cfg" id="ffacfg"><p class="muted">Loading…</p></div><div class="subpane" data-p="fig" id="fig318"><p class="muted">Loading the graphs…</p></div>` : "") +
      (hasRules ? `<div class="subpane active" data-p="rs" id="ruleset"><p class="muted">Loading the rules…</p></div>` : "") +
      (hasIir ? `<div class="subpane active" data-p="iv" id="iirverdicts"><p class="muted">Loading…</p></div>` : "") +
      (hasPpa ? `<div class="subpane active" data-p="px" id="ppaexp"><p class="muted">Loading…</p></div>` : "") +
      (hasRuns ? `<div class="subpane active" data-p="rv" id="runview"><p class="muted">Loading…</p></div>` : "") +
      `<div class="subpane${hasSfg || hasFig || hasRules || hasIir || hasPpa || hasRuns ? "" : " active"}" data-p="math">${MATH[n.type] || ""}<h4>Lean facts <span class="muted">(click a name to open its source)</span></h4>${factsHtml(facts)}
         ${(n.techniques || []).length ? `<h4>Related techniques</h4>${n.techniques.map((t) => `<div class="src"><a href="#${t}">${t}</a></div>`).join("")}` : ""}</div>
       <div class="subpane" data-p="lean">${sourcePane(n.file)}</div>`;
    wireSubtabs(D);
    addToolLines(D, (t) => t.tool && (t.tool.pages || []).includes(n.id));
    const src = wireSource(D, n.file);
    if (hasFig) { await renderFig318($("#fig318")); await renderFfaConfig($("#ffacfg")); }
    if (hasRules) await renderRuleSet($("#ruleset"));
    if (hasIir) await renderIirVerdicts($("#iirverdicts"));
    if (hasPpa) await renderPpa($("#ppaexp"));
    if (hasRuns) { $("#runview")._wire = () => wireFactLinks(D, src); await renderRuns($("#runview")); }
    D.querySelectorAll(".dk-kb").forEach(renderDots);
    wireFactLinks(D, src);
    if (hasSfg) {
      editor = new window.SFGEditor($("#sfghost"), {
        h: [1, -2, 3, 4], form: n.form || "direct",
        onSelect: async (info) => { if (info) await src.set("DspKb/FIR.lean", groupRange(await loadSrc("DspKb/FIR.lean"), info.group)); },
      });
      $("#xl-open").onclick = () => { sessionStorage.setItem("xl-start", JSON.stringify({ h: editor.h.slice(), form: editor.form })); location.hash = "explorer"; };
    }
  }

  // ---------------------------------------------------------------- Transformation lab under the FIR editor (1.1.1 / 1.1.2)
  /** Symbolic FIR SFG with the node names of graphs.fir_sfg / DSP.firDirectSFG (x, t_k, a_k, y). */
  function firGraphJS(N) {
    const R = (k) => Array.from({ length: k }, (_, i) => i);
    return { kind: "sfg", name: `${N}-tap FIR, direct form (Fig. 1.22a)`,
      nodes: [{ id: "x", op: "input" }, ...R(N).map((k) => ({ id: "t" + k })), ...R(N).map((k) => ({ id: "a" + k })), { id: "y", op: "output" }],
      edges: [{ from: "x", to: "t0", delay: 0, gain: 1 }, ...R(N - 1).map((i) => ({ from: "t" + i, to: "t" + (i + 1), delay: 1, gain: 1 })),
        ...R(N).map((k) => ({ from: "t" + k, to: "a" + k, delay: 0, gain: "h" + k, multiplier: true })),
        ...R(N - 1).map((i) => ({ from: "a" + i, to: "a" + (i + 1), delay: 0, gain: 1 })), { from: "a" + (N - 1), to: "y", delay: 0, gain: 1 }] };
  }
  /** Order-P IIR filter as an SFG, direct form II (Parhi eq. 1.6 with feedback a_k, §1.2.3): w(n) = x(n) + Σ a_k·w(n−k),
   *  y(n) = Σ b_k·w(n−k). Nodes: w (loop adder), d_0 its branch point (as in the book's figure: down into the delay line,
   *  right into b_0), d_k = w(n−k) (delay line), s_k feedback accumulators, v_k feed-forward accumulators. Every loop
   *  w → d_0 → d_1 → … → s_1 → w holds a delay, so the IIR semantics SFG.iirSig applies (iirSig_isSol). */
  function iirGraphJS(P) {
    const R = (k) => Array.from({ length: k }, (_, i) => i + 1), e = (from, to, delay, gain, m) => ({ from, to, delay, gain, ...(m ? { multiplier: true } : {}) });
    return { kind: "sfg", name: `order-${P} IIR, direct form II`,
      nodes: [{ id: "x", op: "input" }, { id: "w" }, { id: "d0" }, ...R(P).map((k) => ({ id: "d" + k })), ...R(P).map((k) => ({ id: "s" + k })), { id: "v0" }, ...R(P).map((k) => ({ id: "v" + k })), { id: "y", op: "output" }],
      edges: [e("x", "w", 0, 1), e("s1", "w", 0, 1), e("w", "d0", 0, 1), ...R(P).map((k) => e("d" + (k - 1), "d" + k, 1, 1)),
        ...R(P).map((k) => e("d" + k, "s" + k, 0, "a" + k, true)), ...R(P - 1).map((k) => e("s" + (k + 1), "s" + k, 0, 1)),
        e("d0", "v0", 0, "b0", true), ...R(P).map((k) => e("d" + k, "v" + k, 0, "b" + k, true)), ...R(P).map((k) => e("v" + k, "v" + (k - 1), 0, 1)), e("v0", "y", 0, 1)] };
  }
  /** Value of a branch gain ("h3", "(h0 + h1)", "−h2", "-1", 2, IIR "a1", "b0") for the coefficients h
   *  (an FIR tap array, {a, b} for an IIR filter, {a: [], b, d} = the bits and Booth digits of b for a multiplier drawn in rows, or {N} for an N-point DCT, whose gains are c<i> = cos(iπ/2N), e.g.
   *  "c4", "(c7 − c1)", "1/(2c3)"). */
  function gainValue(g, h) {
    if (typeof g === "number") return g;
    const t = String(g).replace(/−/g, "-").replace(/·/g, "*")
      .replace(/([habd]\d+|\b\d+)([⁰¹²³⁴⁵⁶⁷⁸⁹]+)/g, (_, v, k) => `(${Array(+[...k].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹".indexOf(c)).join("")).fill(v).join("*")})`)
      .replace(/(\d)(?=[ab]\d)/g, "$1*").replace(/h(\d+)/g, (_, i) => `(${+h[+i] || 0})`)
      .replace(/\b([abd])(\d+)\b/g, (_, c, i) => `(${+((h[c] || [])[+i]) || 0})`)
      .replace(/c(\d+)/g, (_, i) => `(${h.N ? Math.cos((+i * Math.PI) / (2 * h.N)) : NaN})`).replace(/([\d)])\s*\(/g, "$1*(");
    if (!/^[-+*/(). 0-9e]*$/.test(t)) return NaN;
    try { return Function(`"use strict";return (${t});`)(); } catch (e) { return NaN; }
  }
  /** Simulate any SFG (L inputs x_j(k) = x(Lk + j), outputs y_j(k) = y(Lk + j)) for T clock cycles. */
  function simulateSFG(g, h, x, T) {
    // samples go to the inputs in order: x_j (phase j) or x<i>, and x<i>_<j> = input i of phase j of an unfolded block transform
    const num = (id) => { const m2 = /(\d+)_(\d+)$/.exec(id); if (m2) return +m2[2] * 1e4 + +m2[1]; const m = /(\d+)$/.exec(id); return m ? +m[1] : 0; };
    const ins = g.nodes.filter((n) => n.op === "input").map((n) => n.id).sort((a, b) => num(a) - num(b));
    const outs = g.nodes.filter((n) => n.op === "output").map((n) => n.id).sort((a, b) => num(a) - num(b));
    const L = ins.length, inc = Object.fromEntries(g.nodes.map((n) => [n.id, []]));
    if (!Array.isArray(h) && !h.a && !h.N) h = { N: L };
    for (const e of g.edges) inc[e.to].push([e.from, e.delay || 0, gainValue(e.gain ?? 1, h)]);
    const order = [], st = {};
    const dfs = (v) => { if (st[v] === 2) return; if (st[v] === 1) throw new Error("zero-delay loop"); st[v] = 1; for (const [f, d] of inc[v]) if (!d) dfs(f); st[v] = 2; order.push(v); };
    g.nodes.forEach((n) => dfs(n.id));
    const val = Object.fromEntries(g.nodes.map((n) => [n.id, new Array(T).fill(0)]));
    for (let k = 0; k < T; k++) for (const v of order) {
      const j = ins.indexOf(v);
      val[v][k] = j >= 0 ? x(L * k + j) : inc[v].reduce((a, [f, d, c]) => a + c * (k - d >= 0 ? val[f][k - d] : 0), 0);
    }
    const y = new Array(L * T).fill(0);
    outs.forEach((o, j) => { for (let k = 0; k < T; k++) y[L * k + j] = val[o][k]; });
    return { y, L, val };
  }

  /** Run a folded architecture (graph kind 'folded', app/folding.py) step by step, as Fold.Folding models it (Fig. 6.2(b)):
      unit H_U puts iteration l of U on its bus at N·l + u + P_U; edge U → V hands H_V the bus value of D_F steps earlier at N·l + v. */
  function simulateFolded(g, h, x, T) {
    const N = g.N, ops = g.ops, io = g.io, ins = {};
    for (const e of g.folded_edges) (ins[e.to] = ins[e.to] || []).push(e);
    const unit = (v) => (ops[v] ? ops[v].unit : v), order = (v) => (ops[v] ? ops[v].order : 0), bus = new Map();
    const read = (e, l) => bus.get(unit(e.from) + "@" + (N * l + order(e.to) - e.DF)) * (e.sign || 1) || 0;
    // several terminals (a block transform): iteration l takes samples x(Ll + j) at input j and gives y(Ll + j) at output j
    const num = (v) => +(/(\d+)$/.exec(v) || [0, 0])[1], port = (k) => Object.keys(io).filter((v) => io[v] === k).sort((a, b) => num(a) - num(b));
    const xs = port("input"), ys = port("output"), L = Math.max(1, xs.length);
    if (!Array.isArray(h) && !h.a && !h.N) h = { N: L };
    const ev = Object.keys(ops).sort((a, b) => ops[a].order - ops[b].order), y = new Array(L * T).fill(0);
    for (let l = 0; l < T; l++) {
      xs.forEach((v, j) => bus.set(v + "@" + N * l, x(L * l + j)));
      for (const v of ev) {
        const o = ops[v], vals = (ins[v] || []).map((e) => read(e, l)), key = o.unit + "@" + (N * l + o.order + g.P[o.op]);
        if (bus.has(key)) throw new Error("two results on one unit's bus at the same time");
        bus.set(key, o.op === "mult" ? gainValue(o.gain, h) * vals[0] : vals.reduce((a, b) => a + b, 0));
      }
      ys.forEach((v, j) => { y[L * l + j] = (ins[v] || []).reduce((a, e) => a + read(e, l), 0); });
    }
    return { y, L, folded: true };
  }
  const simAny = (g, h, x, T) => (g.kind === "folded" ? simulateFolded(g, h, x, T) : simulateSFG(g, h, x, T));

  /** Lifetime charts (Parhi §6.3.1, DSP.Life in Lean). vars: [{id, tin, tout, label, title}], a variable is live in cycles
      tin+1 … tout (not in the cycle it is produced, p. 158). Linear chart (Fig. 6.7, 6.8): one column per variable, one row per
      cycle; with `periodic`, later iterations add lin(t − kN) (Fig. 6.7(c), DSP.Life.periodicLive). Circular chart (Fig. 6.9):
      N time partitions; partition j counts every live cycle ≡ j (mod N) (DSP.Fold.liveAt); its maximum is the minimum
      number of registers (DSP.Fold.maxLive, DSP.Life.min_registers_at). */
  function lifetimeData(vars, N) {
    const T = Math.max(0, ...vars.map((v) => v.tout));
    const lin = (t) => vars.filter((v) => v.tin < t && t <= v.tout).length;
    const prev = (t) => { let s = 0; for (let k = 1; t - k * N >= 0; k++) s += lin(t - k * N); return s; };
    const circ = Array.from({ length: N }, (_, j) => vars.reduce((a, v) => { let c = 0; for (let t = v.tin + 1; t <= v.tout; t++) if (t % N === j) c++; return a + c; }, 0));
    return { T, lin, prev, circ, max: Math.max(0, ...circ) };
  }
  function lifetimeLinearSVG(vars, N, periodic) {
    const D = lifetimeData(vars, N), CW = 30, RH = 17, X0 = 46, Y0 = 70, W = X0 + vars.length * CW + 96, H = Y0 + (D.T + 1) * RH + 10;
    const y = (t) => Y0 + t * RH + RH / 2;
    const rows = Array.from({ length: D.T + 1 }, (_, t) => { const l = D.lin(t), p = periodic ? D.prev(t) : 0, tot = l + p, mx = periodic ? D.max : Math.max(...Array.from({ length: D.T + 1 }, (_, u) => D.lin(u)));
      return `<g data-cycle="${t}" data-part="${t % N}"><rect class="lt-row" x="0" y="${Y0 + t * RH}" width="${W}" height="${RH}" fill="${tot === mx && tot ? "#fff3d6" : t % 2 ? "#fafafa" : "#fff"}"/>
        <text x="${X0 - 10}" y="${y(t) + 4}" text-anchor="end" font-size="11" fill="#555">${t}</text>
        <text x="${X0 + vars.length * CW + 10}" y="${y(t) + 4}" font-size="11"${tot === mx && tot ? ' font-weight="bold"' : ""}>${periodic && p ? `${l}+${p}=${tot}` : tot}</text></g>`; }).join("");
    const sep = periodic ? Array.from({ length: Math.floor(D.T / N) }, (_, k) => `<line x1="0" x2="${W}" y1="${Y0 + (k + 1) * N * RH}" y2="${Y0 + (k + 1) * N * RH}" stroke="#1f6fb2" stroke-dasharray="4 3"/>`).join("") : "";
    const cols = vars.map((v, i) => { const x = X0 + i * CW + CW / 2;
      return `<g class="lt-var" data-var="${esc(v.id)}" style="cursor:pointer"><title>${esc(v.title)}</title>
        <rect x="${x - CW / 2 + 2}" y="${Y0 - 66}" width="${CW - 4}" height="${H - Y0 + 62}" fill="transparent"/>
        <text transform="translate(${x + 4},${Y0 - 6}) rotate(-60)" font-size="11">${esc(v.label)}</text>
        ${v.tout > v.tin ? `<line class="lt-bar" x1="${x}" x2="${x}" y1="${y(v.tin) + 3}" y2="${y(v.tout)}" stroke="#1f6fb2" stroke-width="3"/>` : ""}
        <circle cx="${x}" cy="${y(v.tin)}" r="3.5" fill="#fff" stroke="#1f6fb2" stroke-width="1.5"/>
        ${v.tout > v.tin ? `<circle cx="${x}" cy="${y(v.tout)}" r="3.5" fill="#1f6fb2"/>` : ""}</g>`; }).join("");
    return `<svg class="lt-svg" width="${W}" height="${H}" style="display:block;background:#fff">
      <text x="${X0 - 10}" y="${Y0 - 8}" text-anchor="end" font-size="11" font-weight="bold">cycle</text>
      <text x="${X0 + vars.length * CW + 10}" y="${Y0 - 8}" font-size="11" font-weight="bold"># live</text>${rows}${sep}${cols}</svg>`;
  }
  function lifetimeCircularSVG(vars, N) {
    const D = lifetimeData(vars, N), turns = vars.map((v) => Math.max(1, Math.ceil((v.tout - v.tin) / N)));
    const ringsN = turns.reduce((a, b) => a + b, 0), R0 = 34, gap = Math.max(5, Math.min(14, 120 / Math.max(1, ringsN))), RMAX = R0 + ringsN * gap;
    const S = 2 * (RMAX + 46), c = S / 2, ang = (t) => -Math.PI / 2 + 2 * Math.PI * (t / N);
    const pt = (r, t) => `${(c + r * Math.cos(ang(t))).toFixed(1)} ${(c + r * Math.sin(ang(t))).toFixed(1)}`;
    let ring = 0;
    const arcs = vars.map((v, i) => { const r0 = R0 + ring * gap + gap / 2; ring += turns[i];
      let d = "";
      if (v.tout > v.tin) { const steps = Math.max(8, Math.ceil((v.tout - v.tin) * Math.max(12, 96 / N)));
        for (let s = 0; s <= steps; s++) { const t = v.tin + ((v.tout - v.tin) * s) / steps, r = r0 + Math.floor(Math.max(0, t - v.tin - 1e-9) / N) * gap; d += (s ? " L" : "M") + pt(r, t); } }
      const rEnd = r0 + Math.floor(Math.max(0, v.tout - v.tin - 1e-9) / N) * gap;
      return `<g class="lt-var" data-var="${esc(v.id)}" style="cursor:pointer"><title>${esc(v.title)}</title>
        ${d ? `<path d="${d}" fill="none" stroke="transparent" stroke-width="${gap}"/><path class="lt-bar" d="${d}" fill="none" stroke="#1f6fb2" stroke-width="2.6"/>` : ""}
        <circle cx="${pt(r0, v.tin).split(" ")[0]}" cy="${pt(r0, v.tin).split(" ")[1]}" r="3" fill="#fff" stroke="#1f6fb2" stroke-width="1.4"/>
        ${d ? `<circle cx="${pt(rEnd, v.tout).split(" ")[0]}" cy="${pt(rEnd, v.tout).split(" ")[1]}" r="3" fill="#1f6fb2"/>` : ""}
        ${d ? `<text x="${pt(r0, v.tin + Math.min(0.5, (v.tout - v.tin) / 2)).split(" ")[0]}" y="${pt(r0, v.tin + Math.min(0.5, (v.tout - v.tin) / 2)).split(" ")[1]}" font-size="9" fill="#333" dy="-3">${esc(v.label)}</text>` : ""}</g>`; }).join("");
    const parts = Array.from({ length: N }, (_, j) => { const [x, yv] = pt(RMAX + 22, j).split(" "), [x1, y1] = pt(R0 - 6, j).split(" "), [x2, y2] = pt(RMAX + 6, j).split(" ");
      return `<g data-part="${j}"><line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="#ccc"/>
        <text x="${x}" y="${+yv + 4}" text-anchor="middle" font-size="11"${D.circ[j] === D.max ? ' font-weight="bold" fill="#b35c00"' : ""}>${j} (${D.circ[j]})</text></g>`; }).join("");
    return `<svg class="lt-svg" width="${S}" height="${S}" style="display:block;background:#fff">
      <circle cx="${c}" cy="${c}" r="${R0 - 6}" fill="none" stroke="#ddd"/><circle cx="${c}" cy="${c}" r="${RMAX + 6}" fill="none" stroke="#ddd"/>
      ${parts}${arcs}<text x="${c}" y="${c + 4}" text-anchor="middle" font-size="11">N = ${N}</text></svg>`;
  }

  function initTransformLab(host, init, wire) {
    // design problem (ribbon's ▾ menu, right): "fir" (default) or "iir"; each problem keeps its own recipe tree while you switch
    const st = { problem: "fir", iir: { b: [1, 2, 1], a: [0, 0.5, -0.25] }, dct: { N: 8, inverse: false }, dctInfo: null, mul: MulPane.start(), am: { rule: "structure", structure: "evenodd", blocks: null }, amPrev: null, ft: false, saved: {}, h: init.h, form: init.form, custom: null, steps: [], tool: "design", cut: new Set(), split: new Set(), m1: 0.5, gpos: "before", FN: 2, fpip: true, fsets: null, cmp: null, k: 1, r: {}, J: 2, L: 2, F: "2", fc: { method: "modified_cook_toom", L: 2, points: "", moduli: "", instance: "ex861" }, fcPrev: null, la: { method: "scattered", M: 2 }, mv: null, opt: null, olive: null, optOpen: true, sy: { design: "W2", d: "1,0", p: "0,1", s: "1,2" }, syPrev: null,
      mm: { solution: "sol1", R: 3, C: 3, K: 3, res: null }, dl: { s1: 1, s2: 1, N1: 4, res: null },
      results: null, nb: null, view: -1, live: null, inp: "impulse", clk: 0, clocked: false, vals: true, playing: null, gaText: null, gaRes: null,
      gv: { mode: "sfg", lay: "grid", cp: true }, lt: { circ: false, per: true }, rtab: "transform", mcache: new Map() };
    // dockable panes: left / right column or the bottom row; drag a title bar or use its dock buttons; kept in localStorage
    const PANES = { tool: "Tool", metrics: "Graph metrics", tech: "Technology & spec", editor: "JSON editor", sim: "Simulation", life: "Lifetime chart", recipe: "Recipe", dg: "Dependence graph", matrix: "Transfer matrix" };
    const DEF_LAYOUT = { left: [["matrix", "editor"]], right: [["tool"], ["metrics", "tech"]], bottom: [["sim", "life"], ["recipe", "dg"]], hidden: [], collapsed: [], act: {} };
    const ZONES = ["left", "right", "bottom"];
    // each zone is a list of stacks; a stack with several panes shows them as tabs (drop a pane on another pane's title bar to stack it)
    st.layout = (() => { try { const l = JSON.parse(localStorage.getItem("xl-layout-v1"));
      if (l && ZONES.every((z) => Array.isArray(l[z]))) { l.hidden = l.hidden || []; l.collapsed = l.collapsed || []; l.act = l.act || {};
        const seen = new Set();
        for (const z of ZONES) l[z] = l[z].map((x) => (Array.isArray(x) ? x : [x]).filter((id) => PANES[id] && !seen.has(id) && seen.add(id))).filter((x) => x.length);
        for (const id of Object.keys(PANES)) if (!seen.has(id)) {
          // a pane added since the layout was saved: the matrix goes next to the drawing, as a tab in front of the JSON editor
          const k = id === "matrix" ? ZONES.flatMap((z) => l[z]).find((x) => x.includes("editor")) : null;
          if (k) { k.unshift(id); k.forEach((x) => { l.act[x] = x === id; }); } else l[id === "matrix" ? "left" : "right"].push([id]); }
        return l; } } catch (e) { /* default */ }
      return JSON.parse(JSON.stringify(DEF_LAYOUT)); })();
    const saveLayout = () => { try { localStorage.setItem("xl-layout-v1", JSON.stringify(st.layout)); } catch (e) { /* private mode */ } };
    const visible = (id) => !st.layout.hidden.includes(id);
    const stackOf = (id) => { for (const z of ZONES) for (const k of st.layout[z]) if (k.includes(id)) return k; return null; };
    const activate = (id) => { const k = stackOf(id); if (k) k.forEach((x) => { st.layout.act[x] = x === id; }); };
    const activeOf = (k) => { const v = k.filter(visible); return v.find((x) => st.layout.act[x]) || v[0]; };
    const showPane = (id) => { st.layout.hidden = st.layout.hidden.filter((x) => x !== id); st.layout.collapsed = st.layout.collapsed.filter((x) => x !== id); activate(id); saveLayout(); };
    const zoneOf = (k) => ZONES.find((z) => st.layout[z].includes(k));
    // move a pane. to = { join: paneId, tabBefore? }  → a tab in that pane's stack (before tab `tabBefore`, else last)
    //              to = { near: paneId, after? }      → its own pane just before / after the stack holding `near`
    //              to = { zone }                      → its own pane at the end of that zone
    const movePane = (id, to) => {
      const tgt = to.join ? stackOf(to.join) : to.near ? stackOf(to.near) : null;
      if (tgt && tgt.length === 1 && tgt[0] === id) return showPane(id);   // dropped on itself
      const zone = (tgt && zoneOf(tgt)) || to.zone;
      for (const z of ZONES) { st.layout[z].forEach((k) => { const i = k.indexOf(id); if (i >= 0) k.splice(i, 1); }); st.layout[z] = st.layout[z].filter((k) => k.length); }
      if (to.join && tgt) { let i = to.tabBefore && to.tabBefore !== id ? tgt.indexOf(to.tabBefore) : -1; if (i < 0) i = tgt.length; tgt.splice(i, 0, id); }
      else { const a = st.layout[zone], i = tgt ? a.indexOf(tgt) : -1; if (i >= 0) a.splice(i + (to.after ? 1 : 0), 0, [id]); else a.push([id]); }
      showPane(id); };
    // technology parameters (shared by every design compared) and the target spec of the scenario; kept in localStorage
    const DEF_TECH = { tm: 2, ta: 1, ns: 1, W: 16, am: null, aa: null, ar: null, cm: null, cr: 1, v0: 5, vt: 0.6, vscale: true, tkind: "none", tval: 100 };
    st.tech = (() => { try { return { ...DEF_TECH, ...JSON.parse(localStorage.getItem("xl-tech-v1") || "{}") }; } catch (e) { return { ...DEF_TECH }; } })();
    const saveTech = () => { try { localStorage.setItem("xl-tech-v1", JSON.stringify(st.tech)); } catch (e) { /* private mode */ } };
    const tw = () => { const t = st.tech, W = +t.W || 16; return { AM: t.am ?? W * W, AA: t.aa ?? W, AR: t.ar ?? W, CMr: t.cm ?? W, CRr: t.cr ?? 1 }; };
    // analyzer parameters from the technology pane
    const TP = () => { const t = st.tech, a = tw(); return { t_mult: +t.tm, t_add: +t.ta, unit_ns: +t.ns, word_bits: +t.W, area_mult: a.AM, area_add: a.AA, area_reg: a.AR }; };
    const post = (url, body) => fetch(url, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) }).then((r) => r.json()).catch((e) => ({ error: String(e) }));
    const KEYS = [["multipliers", "M"], ["adders", "A"], ["delays", "R"], ["critical_path", "CP (u.t.)"], ["parallelism", "L"], ["sample_period", "T_clk/L"]];
    // a binary multiplier has two levels: whole rows (an SFG like any other; its "multipliers" are rows of AND gates) and full adders (cells.js, dots.js, mul.js)
    const BITKEYS = [["full_adders", "FA"], ["half_adders", "HA"], ["final_adder_bits", "final adder bits"], ["delays", "R (bits)"], ["critical_path", "CP (XOR)"], ["parallelism", "L"]];
    const ROWKEYS = [["multipliers", "rows"], ["adders", "row adders"], ...KEYS.slice(2, 3), ["critical_path", "CP (row additions)"], ...KEYS.slice(4)];
    const bit = (g) => DotKit.is(g), rowLevel = () => st.problem === "mult" && !st.custom, isBits = (v) => !!v && v.full_adders !== undefined, keysOf = (v) => (isBits(v) ? BITKEYS : rowLevel() ? ROWKEYS : KEYS);
    const fmt = (v) => (v === undefined || v === null ? "—" : Number.isInteger(v) ? String(v) : (+v).toFixed(2));
    const RND = Array.from({ length: 512 }, (_, i) => ((i * 7919 + 13) % 17) - 8);
    const INPUTS = { impulse: ["impulse δ(n)", (n) => (n === 0 ? 1 : 0)], step: ["step u(n)", (n) => (n >= 0 ? 1 : 0)], ramp: ["ramp n", (n) => (n >= 0 ? n : 0)],
      alt: ["alternating (−1)ⁿ", (n) => (n >= 0 ? (n % 2 ? -1 : 1) : 0)], rand: ["random (fixed)", (n) => (n >= 0 && n < 512 ? RND[n] : 0)] };
    const xin = () => (rowLevel() ? MulPane.ain(st.mul) : INPUTS[st.inp][1]);
    // the tools of the ribbon; every transformation follows the same flow: set it up in the side pane → Check → Apply
    const TOOLS = {
      design: { ic: "✎", name: "Design", group: "Start", why: "Start here: pick the number of taps, the coefficients and the form. Every other tool works on this design." },
      transpose: { ic: "⇄", why: "A faster clock for free: in the transposed form each output adder waits for only one multiply-add, so the critical path drops from T_M + (N−1)·T_A to T_M + T_A with the same multipliers, adders and registers.", name: "Transpose", group: "Structure", op: "transpose", book: "Fig. 1.21, §6.4", lean: "SFG.transpose_response",
        what: "Reverse every branch and swap input and output (flow-graph reversal). Same response for a single-input single-output linear SFG; turns the direct form into the data-broadcast form." },
      pipeline: { ic: "✂", why: "Higher clock speed and throughput: registers placed along a cut break the longest path. Costs extra registers and a few samples of delay (latency); the multipliers and adders stay the same.", name: "Pipeline cut", group: "Timing", op: "pipeline", book: "§3.2", lean: "SFG.pipeline_response",
        what: "Place k delays on every edge of a feed-forward cutset you choose. The output is the same, k samples later; the critical path can shrink." },
      finegrain: { ic: "⫶", why: "When the multiplier itself is the slowest part, a register inside it lets the clock tick faster than one whole multiplication. Costs one register per split multiplier and one sample of latency; no extra multipliers.", name: "Fine-grain", group: "Timing", op: "split", book: "§3.2.2, Fig. 3.8", lean: "GDFG.split_sol, SFG.pipeline_response",
        what: "Pipeline inside the multipliers: split each selected multiplier into two stages (m1 + m2 = T_M, a node split f = f₂ ∘ f₁, same response), then put a pipelining cut between the stages, so the clock can drop below T_M." },
      retime: { ic: "⟳", why: "Moves the registers you already have to balance the paths: a faster clock or fewer registers, usually with no new hardware.", name: "Retime", group: "Timing", op: "retime", book: "§4.2", lean: "SFG.retime_iirResponse",
        what: "Move delays across nodes: w_r(e) = w(e) + r(v) − r(u). Legal when no edge gets a negative delay; the input keeps r = 0, the output is delayed by r(output)." },
      lookahead: { ic: "↻", why: "Recursive (IIR) filters that must run faster than their feedback loop allows. No register can be added to a loop, so its delay limits the clock; look-ahead computes the loop M samples ahead, which puts M registers in it. Retiming then spreads them and the clock gets shorter. Costs a few extra multipliers.", name: "Look-ahead", group: "Timing", op: "lookahead", book: "§10.4, eq. 10.30–10.45", lean: "LookAheadPipe.lookahead_iff",
        what: "Multiply numerator and denominator of H(z) = N(z)/D(z) by the same polynomial P(z), chosen so that the first M − 1 delays vanish from the loop. The output stays exactly the same." },
      unfold: { ic: "⧉", why: "Handles J samples per clock: J times the data rate, or the same rate at a lower clock and supply voltage (lower power). Costs about J times the hardware.", name: "Unfold", group: "Parallelism", op: "unfold", book: "Ch. 5", lean: "J-unfolding",
        what: "J copies of every node; an edge with w delays from U to V becomes edges from U_i to V_(i+w) mod J with ⌊(i+w)/J⌋ delays. Processes J samples per clock." },
      parallel: { ic: "∥", why: "Higher data rate (samples per second) by processing L samples at once, or the same rate at a lower clock and voltage for low power. Costs L times the multipliers.", name: "Parallel", group: "Parallelism", op: "parallel", book: "§3.3, Fig. 3.18(b)", lean: "FastFIR (plainFFA)",
        what: "Plain L-parallel block FIR (the straightforward way): L samples per clock using L² sub-filters of N/L taps, so L·N multipliers. Applies to the direct form; L must divide N." },
      fastfir: { ic: "⚡", why: "The same data-rate gain as plain parallel with fewer of the expensive multipliers (25 % fewer for L = 2, 33 % for L = 3), paid with some cheap adders: less area and power, especially for long filters.", name: "Fast FIR", group: "Parallelism", op: "fastfir", book: "§9.2, Fig. 3.18(c)", lean: "FastFIR.ffa_correct",
        what: "Fast FIR algorithm (FFA), the cheaper way to the same L samples per clock: 3 sub-filters instead of 4 for L = 2 (1.5·N multipliers instead of 2N), 6 instead of 9 for L = 3 (2N instead of 3N), paid for with pre- and post-adders. Applies to the direct form." },
      fold: { ic: "⤓", why: "Less hardware: one multiplier and one adder can do the work of many by taking turns, N operations each per sample. Good when the required sample rate is far below what the circuit could do (audio, sensors, control). Costs N clocks per sample, some registers and switches.", name: "Fold", group: "Resources", op: "fold", book: "§6.2, eq. 6.1, Table 6.2", lean: "Fold.Folding.folded_correct",
        what: "Folding (Parhi Ch. 6): every operation gets a unit and a time slot (folding sets); edge U → V with w delays becomes D_F = N·w − P_U + v − u registers between the units, switched in at N·l + v. Negative D_F is fixed by retiming first (r(U) − r(V) ≤ ⌊D_F/N⌋). The folded hardware computes the same outputs, one sample every N clocks." },
      fastconv: { ic: "⊛", why: "Fewer multipliers for a block of L outputs: a fast convolution algorithm (Cook–Toom, Winograd, or one nested inside another) computes an L × L convolution with fewer than L² products, so the L-parallel filter needs fewer sub-filters. 3 instead of 4 for L = 2, 9 instead of 16 for L = 4: less area and power for the same data rate.", name: "Fast conv.", group: "Algorithms", op: "fastconv", book: "Ch. 8, §8.2–8.4; §9.2", lean: "FastConv.cookToom_valid, FastConv.nest_valid, FastFIR.ffa_correct",
        what: "Choose a fast convolution algorithm s = C·diag(A h)·(D x); it becomes an L-parallel fast FIR: m sub-filters of N/L taps, pre-additions D on the inputs, post-additions C on the outputs. The KB checks the algorithm (FC.Valid) and the filter (FFA.check)." },
      systolic: { ic: "▦", why: "A regular, modular chip: identical processors that only talk to their neighbours, so the layout is simple, wires are short and the design scales to any number of taps by adding cells. Choose how inputs and partial sums move (broadcast, pipelined, fan-in) to trade clock speed against registers.", name: "Systolic", group: "Algorithms", op: "systolic", book: "Ch. 7, §7.2–7.3", lean: "DG.firArray_correct, DG.designs_compute_fir",
        what: "Map the dependence graph of the FIR (Fig. 7.2) onto a linear array with a projection vector d, processor vector p and scheduling vector s (§7.2): each processor keeps one weight; the input edge gets sᵀe registers per hop, the result edge too. Every run of the array computes the filter (DG.firArray_correct)." },
      archmap: { ic: "⇆", why: "Same function, cheaper circuit: swap a piece of the algorithm for an equivalent one with fewer multipliers. A multiplier costs roughly as much area and power as a whole word of adders (W adders), so trading one multiplication for one or a few additions is a clear win. The 8-point DCT goes from 57 multipliers to 13 this way.", name: "Alg–arch map", group: "Algorithms", op: "archmap", book: "§9.1, §9.3, Fig. 9.13, 9.14", lean: "Arch.Ctx.replace, Arch.xc_eq_xc3, DCT.fig914_correct",
        what: "Algorithm-architecture transformation: replace a block by another block with the same transfer matrix, anywhere in the circuit. Two ways: turn 4-multiplier rotator and butterfly blocks (a·u ± b·v, b·u ∓ a·v) into 3-multiplier ones, or rebuild a whole DCT as another proved structure." },
      reduce: { ic: "⟱", name: "Reduce", group: "Arithmetic", op: "reduce", book: "§13.2.1, eq. 13.5; App. E.3, Fig. E.5–E.7", lean: "Mul.shiftAdd_correct, Mul.horner_correct, Mul.SumTree.multiplies, Mul.conserve", why: "A faster multiplier for about the same adders: a tree adds N rows in about log N steps instead of N − 1.",
        what: "Choose the order in which the rows are added. On the signal-flow graph of rows: one after another, by Horner's rule, or in a tree. In full adders: a carry-save array, a Wallace tree or a Dadda tree." },
      rewire: { ic: "⇅", name: "Rewire", group: "Arithmetic", op: "rewire", book: "App. E.3", lean: "Mul.conserve, Mul.idle_fa", why: "A shorter critical path with the same adders: let the bits that arrive last enter the last adders. This is also the rule behind every conversion between trees.",
        what: "Exchange two wires of equal weight (rule W), or put in and take out idle adders (rule Z)." },
      recode: { ic: "±", name: "Recode", group: "Arithmetic", op: "recode", book: "§13.2.3, Table 13.1", lean: "Mul.booth_multiplies_signed, Mul.booth_multiplies_unsigned", why: "About half as many rows to add, so fewer adders and fewer stages, most of all for signed numbers. Costs a Booth encoder per row and a selector per dot instead of an AND gate.",
        what: "Read the multiplier b in radix-4 Booth digits −2 … 2 instead of single bits. This changes the rows; the same kind of tree then adds them." },
      expand: { ic: "⊞", name: "Full adders", group: "Arithmetic", op: "expand", book: "§13.2.1.2, Fig. 13.6; App. E.3", lean: "Mul.multiplier_correct, Mul.conserve", why: "To look inside the row adders: carries that wait between rows, Wallace and Dadda trees, single wires, and registers between the full-adder stages all need this level.",
        what: "Draw the same multiplier in full and half adders: every row becomes its N bits, every row adder its full adders. From here on the design is a data-flow graph." },
      explore: { ic: "⌕", why: "Not sure what to try next? Lists every legal next step with its cost and speed and marks the best trade-offs.", name: "Explore", group: "Explore",
        what: "Try every applicable transformation on the current design (systematic parameters, pipelining at every arrival-time cutset) and compare them. MCP explore_rewrites." },
    };
    const opLabel = (s) => s.label || (s.op === "pipeline" ? `pipeline cut (${s.params.edges.length} edges, k = ${s.params.k}${s.params.gain === "after" ? ", registers before the multipliers" : ""})` : s.op === "retime" ? `retime ${Object.entries(s.params.r).map(([v, r]) => `r(${v}) = ${r > 0 ? "+" : ""}${r}`).join(", ")}`
      : s.op === "split" ? `split ${s.params.edges.length} multiplier${s.params.edges.length === 1 ? "" : "s"} in two parts (${+s.params.m1} + ${+st.tech.tm - s.params.m1} u.t.)`
      : s.op === "fold" ? `fold N = ${s.params.N}${s.params.sets ? " (your folding sets)" : ""}`
      : s.op === "fastconv" ? `fast FIR from ${s.params.instance ? "book " + s.params.instance : FCM[s.params.method] + " L = " + s.params.L}`
      : s.op === "systolic" ? `systolic array ${s.params.design || `d = (${s.params.d}), p = (${s.params.p}), s = (${s.params.s})`}`
      : s.op === "archmap" ? (s.params.rule === "three_mult" ? `3-multiplier rule on ${s.params.blocks ? s.params.blocks.length : "every"} block${s.params.blocks && s.params.blocks.length === 1 ? "" : "s"}` : `map to ${DCTS[s.params.structure] || s.params.structure}`)
      : MulPane.params(st)[s.op] ? MulPane.label(s)
      : s.op === "lookahead" ? `look-ahead: ${LAM[s.params.method]}, M = ${s.params.M}`
      : s.op === "unfold" ? `unfold J = ${s.params.J}` : s.op === "parallel" ? `${s.params.ffa.slice(5)}-parallel (plain block)` : s.op === "fastfir" ? `${s.params.transposed ? "transposed " : ""}fast FIR ${String(s.params.ffa)[0]}-parallel (FFA${s.params.ffa === "2d" ? ", H₀ − H₁" : ""})` : s.op);
    const LAM = { scattered: "scattered", scattered_direct: "scattered, one section", clustered: "clustered" };
    const iirValues = () => (st.problem === "iir" && !st.custom ? { values: Object.fromEntries([...st.iir.a.slice(1).map((v, i) => ["a" + (i + 1), v]), ...st.iir.b.map((v, i) => ["b" + i, v])]) } : {});
    const paramsOf = (t) => t === "lookahead" ? { method: st.la.method, M: st.la.M, ...iirValues() } : t === "fold" ? { N: st.FN, pipelined: st.fpip, ...(st.fsets ? { sets: st.fsets } : {}) } : t === "pipeline" ? { edges: [...st.cut].map((s) => s.split(">")), k: st.k, ...(st.gpos === "after" ? { gain: "after" } : {}) } : t === "finegrain" ? { edges: [...st.split].map((s) => s.split(">")), m1: st.m1 * st.tech.tm } : t === "retime" ? { r: { ...st.r } }
      : t === "fastconv" ? fcParams() : t === "systolic" ? syParams()
      : MulPane.params(st)[t] ? MulPane.params(st)[t]
      : t === "unfold" ? { J: st.J } : t === "parallel" ? { ffa: "plain" + st.L } : t === "fastfir" ? { ffa: st.F, ...(st.ft ? { transposed: true } : {}) }
      : t === "archmap" ? (st.am.rule === "three_mult" ? { rule: "three_mult", blocks: [...(st.am.blocks || [])] } : { rule: "structure", structure: st.am.structure }) : {};
    const DCTS = { direct: "direct form", evenodd: "even–odd decomposition", rotators: "4-multiplier rotators", fig914: "3-multiplier rotators (Fig. 9.14)", fast: "fast DCT (decimation in frequency)" };
    const FCM = { modified_cook_toom: "modified Cook–Toom", cook_toom: "Cook–Toom", winograd: "Winograd", modified_winograd: "modified Winograd", iterated: "iterated", cyclic: "cyclic", book: "book example" };
    const FCBOOK = { ex823: ["Example 8.2.3: 2 × 2 modified Cook–Toom", 2], ex861: ["Example 8.6.1: 3 × 3 by inspection", 3], ex841: ["Example 8.4.1: 4 × 4 iterated", 4] };
    const nums = (t) => String(t || "").split(",").map((v) => v.trim()).filter(Boolean);
    function fcParams() { const f = st.fc;
      if (f.method === "book") return { instance: f.instance, L: FCBOOK[f.instance][1] };
      if (f.method === "cyclic") return { method: "cyclic", n: +f.L };
      return { method: f.method, L: +f.L, ...(f.method === "iterated" ? { block: 2 } : {}),
        ...(/cook_toom/.test(f.method) && nums(f.points).length ? { points: nums(f.points) } : {}),
        ...(/winograd/.test(f.method) && nums(f.moduli).length ? { moduli: nums(f.moduli) } : {}) }; }
    function syParams() { const y = st.sy; return y.design !== "custom" ? { design: y.design } : { d: nums(y.d).map(Number), p: nums(y.p).map(Number), s: nums(y.s).map(Number) }; }
    const keepScroll = async (f) => {
      let sc = host.parentElement; while (sc && !/(auto|scroll)/.test(getComputedStyle(sc).overflowY)) sc = sc.parentElement;
      sc = sc || document.scrollingElement || document.documentElement;
      const y = sc.scrollTop; host.style.minHeight = host.offsetHeight + "px";
      try { await f(); } finally { sc.scrollTop = y; setTimeout(() => { host.style.minHeight = ""; sc.scrollTop = y; }, 400); }
    };
    // the recipe is a tree: every Apply adds a child of the current design; going up or clicking another node keeps all branches
    let nid = 0;
    const mkNode = (step, parent) => ({ id: ++nid, step, parent, kids: [], values: null, r: null, ok: true });
    st.tree = mkNode(null, null); st.node = st.tree; st.fold = new Set();
    const pathOf = (n) => { const p = []; for (let x = n; x && x.parent; x = x.parent) p.unshift(x); return p; };
    const findNode = (id, n = st.tree) => { if (n.id === id) return n; for (const k of n.kids) { const f = findNode(id, k); if (f) return f; } return null; };
    const clearValues = (n = st.tree) => { n.values = null; n.r = null; n.ok = true; n.kids.forEach((k) => clearValues(k)); };
    const goTo = (n) => { st.node = n; st.steps = pathOf(n).map((x) => x.step); reset(); return render(); };
    const newTree = () => { st.tree = mkNode(null, null); st.node = st.tree; st.steps = []; st.fold.clear(); };
    // coefficients the simulation evaluates the symbolic gains with: FIR taps h_k, or IIR {b_k, a_k}
    const coef = () => (st.problem === "iir" ? st.iir : st.problem === "dct" ? { N: st.dct.N } : rowLevel() ? MulPane.coef(st.mul) : st.h);
    const PROBLEMS = { fir: ["FIR filter", "N-tap FIR filter y(n) = Σ h(k)·x(n − k), direct or transposed form (Parhi §1.2.3, Fig. 1.22)"],
      iir: ["IIR filter", "Order-P recursive (IIR) filter, direct form II: w(n) = x(n) + Σ a(k)·w(n − k), y(n) = Σ b(k)·w(n − k) (Parhi §1.2.3, eq. 1.6; loops need retiming / look-ahead, Ch. 4 and 10)"],
      dct: ["DCT", "N-point discrete cosine transform X(k) = e(k)·Σ x(n)·cos((2n + 1)kπ/2N) and its inverse, one block of N samples per clock (Parhi §9.3, eq. 9.46–9.48)"],
      mult: ["Binary multiplier", "N × N bit multiplier p = a·b, signed or unsigned: a signal-flow graph of partial-product rows (row by row, Horner, tree; AND or Booth rows), and the data-flow graph of its full adders (array, Wallace, Dadda) (Parhi §13.2, App. E.3)"] };
    const fetchDCT = async () => { const { N, inverse } = st.dct, key = N + (inverse ? "i" : "");
      if (!st.dctInfo || st.dctInfo.key !== key) st.dctInfo = { key, ...(await post("/api/dct", { N, inverse, structure: "direct" })) };
      return st.dctInfo; };
    const fetchMul = async () => { const { N, signed } = st.mul, key = N + (signed ? "s" : "u");
      if (!st.mulInfo || st.mulInfo.key !== key) st.mulInfo = { key, ...(await post("/api/multiplier", { N, signed })) };
      await MulPane.info(st, { post }, { N, signed, adder: "fast" });
      return st.mulInfo; };
    // switch the design problem; the recipe tree of the other problem is kept and comes back when you switch back
    const setProblem = (p) => {
      if (p === st.problem || !PROBLEMS[p]) return;
      st.saved[st.problem] = { tree: st.tree, node: st.node, fold: st.fold, custom: st.custom, form: st.form };
      st.problem = p; const s = st.saved[p];
      if (s) { st.tree = s.tree; st.node = s.node; st.fold = s.fold; st.custom = s.custom; st.form = s.form; st.steps = pathOf(st.node).map((x) => x.step); }
      else { st.custom = null; st.form = "direct"; st.fold = new Set(); newTree(); }
      if (p === "mult") showPane("dg");   // the dots of the multiplier
      st.tool = "design"; st.mcache.clear(); popup(null); reset(); showPane("tool"); render(); };
    const x3 = (s) => s.params.blocks || null;   // the blocks a 3-multiplier step replaced (null = every block)
    async function replay() {
      // the start design (direct / transposed FIR, or any graph from the analyzer); every step is re-applied and re-checked by the KB
      const seq = st.seq = (st.seq || 0) + 1;   // a newer change of the design makes this run out of date
      let g = st.custom || (st.problem === "iir" ? iirGraphJS(st.iir.b.length - 1) : st.problem === "dct" ? (await fetchDCT()).graph : st.problem === "mult" ? (await fetchMul()).sfg : firGraphJS(st.h.length));
      const base = !st.custom && st.form === "transposed" ? [{ op: "transpose", params: {}, label: "transposed form (start)" }] : [];
      const res = [{ graph: g, values: (await post("/api/graph/analyze", { graph: g, params: TP() })).values, label: st.custom ? `${st.custom.name || "your graph"} (start)` : st.problem === "iir" ? "direct form II (start)" : st.problem === "dct" ? `${st.dct.N}-point ${st.dct.inverse ? "inverse DCT" : "DCT"}, direct form (start)` : st.problem === "mult" ? `${st.mul.N} × ${st.mul.N} ${st.mul.signed ? "signed" : "unsigned"}, row after row (start)` : "direct form (start)" }];
      for (const s of [...base, ...st.steps]) {
        if (s.op === "lookahead" && s.params.values) s.params = { ...s.params, ...iirValues() };   // the stability check follows the coefficients
        const r = await post("/api/rules/global", { op: s.op, graph: g, params: s.op === "split" && s.share ? (s.params = { ...s.params, m1: s.share * st.tech.tm }) : s.params, t_mult: +st.tech.tm, t_add: +st.tech.ta });
        res.push({ step: s, r, graph: r.graph, values: r.graph ? (await post("/api/graph/analyze", { graph: r.graph, params: TP() })).values : r.after, ok: !!(r.valid && r.graph) });
        if (!(r.valid && r.graph)) break;
        g = r.graph;
      }
      if (seq !== st.seq) return;
      st.results = res; st.cur = g; st.view = -1;
      // remember each design's metrics on its tree node, so other branches show them without being replayed
      const path = pathOf(st.node), off = 1 + base.length;
      st.tree.values = res[off - 1].values; st.tree.label = res[off - 1].step ? res[off - 1].step.label : res[0].label;
      path.forEach((n, j) => { const x = res[off + j]; if (x) { n.values = x.values; n.r = x.r; n.ok = x.ok; } else { n.ok = false; } });
    }
    const reset = () => { st.results = null; st.nb = null; st.live = null; st.mv = null; st.opt = null; st.olive = null; st.cut.clear(); st.r = {}; st.am.blocks = null; MulPane.clear(st); st.clk = 0; st.clocked = false; st.gaText = null; st.gaRes = null; };
    const addStep = (s) => {
      const key = JSON.stringify([s.op, s.params]);
      let c = st.node.kids.find((k) => JSON.stringify([k.step.op, k.step.params]) === key);   // the same step again: reuse that branch
      if (!c) { c = mkNode(s, st.node); st.node.kids.push(c); }
      st.fold.delete(st.node.id);
      return goTo(c);
    };
    /** A ready-made option: several steps at once (each one is its own node of the recipe). */
    const addSteps = (list) => {
      let n = st.node;
      for (const s of list) {
        const key = JSON.stringify([s.op, s.params]);
        let c = n.kids.find((k) => JSON.stringify([k.step.op, k.step.params]) === key);
        if (!c) { c = mkNode(s, n); n.kids.push(c); }
        st.fold.delete(n.id); n = c;
      }
      if (list.some((s) => s.op === "fold")) st.gv.mode = "block";
      return goTo(n);
    };
    const WHY = { ...MulPane.WHY,
      recursive_siso: "Look-ahead needs a recursive filter with one input and one output whose loops all pass through one node (choose IIR filter with ▾ at Design; apply it before unfolding).",
      levels: "Choose another number of loop registers M: scattered look-ahead doubles at every step, so M must be 2, 4, 8 or 16; clustered takes any M ≥ 2.", method: "Unknown look-ahead method.",
      order: "The filter order is too high for this tool.", loop_cleared: "The loop still has a path with fewer than M registers.",
      coefficients: "The new coefficients become very long expressions; choose a smaller M.",
      stable: "Clustered look-ahead would make this filter unstable: the added poles lie outside the unit circle. Use the scattered form, which never does that.",
      multipliers: "Fine-grain splits multipliers only: pick multiplier branches (with a coefficient) that are not split yet.",
      stage_times: "The two stages must share the multiplier time: m1 + m2 = T_M with both > 0.",
      no_conflict: "Two operations are on the same unit in the same time slot: a unit can do only one operation per clock. Move one to another slot or unit.",
      orders: "A time slot must be between 0 and N − 1.", unit_kinds: "Multiplications must go on multipliers (M…) and additions on adders (A…).",
      all_assigned: "Every operation needs a unit and a time slot.", N_positive: "N must be at least 1.",
      retiming: "No retiming can make every folded edge non-negative with these folding sets (the constraints r(U) − r(V) ≤ ⌊D_F/N⌋ contain a negative cycle). In a recursive (IIR) design every loop needs N × (its delays) ≥ the clock cycles of work around it (the iteration bound, in clocks): below that no folding sets work, so pick a larger N. Otherwise try other time slots.",
      not_folded: "This design is already folded; folding is the last step here. Go up in the recipe to transform the design before folding.", edges_given: "Select at least one multiplier.",
      feed_forward: "Not a forward cutset: some path crosses this cut in the other direction, or the cut does not separate the graph. Adding delays here would change what the filter computes.",
      io_sides: "The input and the output must be on opposite sides of the cut, otherwise the cut does not pipeline the path from input to output.",
      edges_exist: "A selected edge is not in the current design.", cut_given: "Select at least one edge.", k_positive: "k must be at least 1.",
      legal: "Illegal retiming: an edge would get a negative number of delays (w(e) + r(v) − r(u) < 0). Registers cannot be borrowed from the future.",
      inputs_fixed: "The input node must keep r = 0; retiming the input would shift what the filter sees.", nodes_exist: "A retimed node is not in the current design.",
      siso: "Transposition is proved for one input and one output; this design has several. Reversing it computes the transposed transfer matrix, which is another function: a transposed DCT is the inverse DCT (choose Inverse in Design), and a parallel filter can be transposed with the option in Fast FIR.",
      is_dct: "Rebuilding as another structure needs a design that computes a DCT or inverse DCT. Choose the problem DCT (▾ at Design), or use the 3-multiplier rule, which works on any circuit.",
      structure_exists: "This structure is not available for this N (the rotator forms of Fig. 9.12 to 9.14 are for N = 8).", blocks_exist: "No such 4-multiplier block here. The rule needs two nodes that feed the same two adders through the gains a, b, b, ±a.",
      fir_direct: "This structure is built from an N-tap FIR in direct form; apply it before other steps (or start from the direct form).",
      block_divides: "The block size must divide the number of taps N.", sfg: "This is not a signal-flow graph.",
      algorithm_valid: "The algorithm does not compute the convolution: its trilinear identity fails.", algorithm: "The algorithm could not be built from these parameters.",
      integer_table: "This algorithm has fractions (like 1/2 or 1/6) in its pre- or post-additions. It is proved as a convolution, but the Lean fast-FIR theorem covers integer tables only: choose modified Cook–Toom (L = 2), the book's 3 × 3 by inspection or the iterated 4 × 4.",
      weights_stay: "In this design the coefficients travel through the array; a filter with fixed multipliers needs a design where each processor keeps its own weight (B1, F, W2, dual W2).",
      full_rate: "This design takes a new sample only every |sᵀd| clocks (HUE < 1), so it is not the same filter at the clock rate. Choose a design with sᵀd = 1.",
      p_orthogonal_d: "pᵀd ≠ 0: nodes along the projection direction would land on different processors (7.2).", s_not_orthogonal_d: "sᵀd = 0: one processor would have two jobs at the same time (7.3).", mapping: "The mapping is not valid.",
      source: "A branch enters the input node.", sink: "A branch leaves the output node.", J_positive: "J must be at least 1.", ffa_valid: "Unknown FFA table.",
    };
    function popup(L) {
      const old = host.querySelector(".xl-pop"); if (old) old.remove();
      if (!L) return;
      const bad = (L.checks || []).filter((c) => !c.ok), anchor = host.querySelector("#xl-check"), r = host.getBoundingClientRect(), a = anchor ? anchor.getBoundingClientRect() : r;
      const box = document.createElement("div"); box.className = "xl-pop";
      Object.assign(box.style, { position: "absolute", left: Math.max(0, Math.min(a.left - r.left - 40, r.width - 430)) + "px", top: a.bottom - r.top + 8 + "px", width: "410px", zIndex: 20,
        padding: "10px 12px", borderRadius: "6px", boxShadow: "0 4px 14px rgba(0,0,0,.18)", fontSize: "13px", cursor: "pointer",
        background: L.valid ? "#eef8ee" : "#fdeeee", border: `1px solid ${L.valid ? "#7bb87b" : "#d77"}` });
      box.innerHTML = (L.valid ? `<b>✓ Valid</b>: ${esc(L.relation || "")}. Press Apply to add it to the recipe.`
        : `<b>✗ Not valid</b>${bad.map((c) => `<div style="margin-top:5px">${esc(WHY[c.id] || c.id)}<div class="muted small">${esc(c.detail)}</div></div>`).join("")}${!bad.length && L.error ? `<div>${esc(L.error)}</div>` : ""}`)
        + `<div class="muted small" style="margin-top:6px">click to close</div>`;
      box.onclick = () => box.remove();
      host.appendChild(box);
    }
    host.style.position = "relative";
    const check = async () => { const T = TOOLS[st.tool]; const r = await post("/api/rules/global", { op: T.op, graph: st.cur, params: paramsOf(st.tool), t_mult: +st.tech.tm, t_add: +st.tech.ta }); st.live = { ...r, graph: undefined, preview: r.graph }; };
    function verdict() {
      const L = st.live; if (!L) return "";
      const m = L.valid && L.before && L.after ? [...keysOf(L.before), ["iteration_bound", "T∞"]].filter(([k]) => L.before[k] !== L.after[k] && L.after[k] !== undefined).map(([k, l]) => `${l} ${fmt(L.before[k])} → <b>${fmt(L.after[k])}</b>`).join("<br>") : "";
      return `<div style="background:${L.valid ? "#eef8ee" : "#fdeeee"};border-radius:6px;padding:6px 8px;margin-top:8px">
        <b>${L.valid ? "✓ Valid" : "✗ Not valid"}</b>${L.valid ? ` — ${esc(L.relation || "")}` : ""}
        ${(L.checks || []).map((c) => `<div class="small">${c.ok ? "✓" : "✗"} <b>${esc(c.id)}</b>: ${esc(c.detail)}</div>`).join("")}
        ${L.valid ? `<div class="small" style="margin-top:4px">Lean: <span class="fact"><code>${(L.lean || []).map(esc).join(", ")}</code></span></div>${m ? `<div class="small" style="margin-top:4px"><b>If applied</b><br>${m}</div>` : ""}` : ""}</div>`;
    }
    // the catalogue entries whose systematic options a tool lists (POST /api/moves); fast convolution and mapping have their own lists
    const MOVES = { pipeline: ["pipeline"], finegrain: ["finegrain", "nodesplit"], retime: ["retime"], lookahead: ["lookahead"], unfold: ["unfold"], parallel: ["parallel"], fastfir: ["fastfir"], fold: ["fold"],
      systolic: ["systolic"], transpose: ["transpose"], fastconv: ["mod_cook_toom", "iterated_conv"], archmap: ["archmap"], reduce: ["tree_reduce"], rewire: ["wire_swap"], recode: ["booth_recode"], expand: ["bit_level"] };
    const isMulTool = (t) => !!MulPane.params(st)[t];
    const hasMoves = () => !!MOVES[st.tool] && !(MulPane.not(st.cur, st.tool) || (isMulTool(st.tool) && !(st.cur && st.cur.mult))) && !(st.tool === "transpose" && st.problem === "dct" && !st.custom) && !(st.tool === "fastconv" && st.fc.method === "cyclic");
    const sidePane = () => sidePane0() + (hasMoves() ? `<div id="xl-opts"></div>` : "");
    /** What the Dependence graph pane shows for a multiplier: the dots of the design on the canvas, or, for a design drawn in rows, the dots of the
        last design before registers, copies or folding (one row = N dots). */
    async function dotsOf(res, shown) {
      if (!rowLevel()) return bit(shown.graph) ? { graph: shown.graph } : null;
      if (bit(shown.graph)) return { graph: shown.graph };
      const k = res.indexOf(shown); let i = k;
      while (i > 0 && !(res[i].graph && res[i].graph.kind === "sfg" && !res[i].graph.edges.some((e) => e.delay) && res[i].graph.nodes.filter((n) => n.op === "output").length === 1)) i--;
      const g = res[i].graph, M = (st.dotg = st.dotg || new WeakMap());
      if (!M.has(g)) { const r = await post("/api/rules/global", { op: "expand", graph: g, params: {} }); M.set(g, r.graph || null); }
      return M.get(g) ? { graph: M.get(g), rows: true, before: k - i } : null;
    }
    /** The ready-made options of the current tool for the current design: pick one → Check → Apply. */
    function optHtml() {
      const O = st.mv; if (!O || !O.list) return `<p class="muted small" style="margin-top:12px">Trying the ready-made options on this design…</p>`;
      const ok = O.list.map((m, i) => ({ m, i })).filter(({ m }) => m.valid), no = O.list.filter((m) => !m.valid), b = O.before || {}, loop = b.iteration_bound > 0, par = ok.some(({ m }) => m.after.parallelism !== b.parallelism);
      const bits = bit(st.cur) || st.tool === "expand", RN = !bits && rowLevel(), cells = (v) => bits ? ["full_adders", "half_adders", "final_adder_bits", "delays", "critical_path", ...(par ? ["sample_period"] : [])].map((k) => `<td>${fmt(v[k])}</td>`).join("") : `<td>${fmt(v.multipliers)}</td><td>${fmt(v.adders)}</td><td>${fmt(v.delays)}</td><td>${fmt(v.critical_path)}</td>${loop ? `<td>${fmt(v.iteration_bound)}</td>` : ""}${par ? `<td>${fmt(v.sample_period)}</td>` : ""}`;
      const sel = st.opt !== null ? O.list[st.opt] : null, V = st.olive, ck = V ? V.steps.flatMap((s) => (s.checks || []).map((c) => ({ ...c, op: s.op }))) : [];
      return `<details class="small xl-optd" style="margin-top:12px"${st.optOpen ? " open" : ""}><summary><b>Ready-made options</b> for this design (${ok.length})</summary>
        ${O.error ? `<p class="bad small">${esc(O.error)}</p>` : ""}
        ${ok.length ? `<table class="mtab small"><tr><th></th><th>option</th>${bits ? '<th title="full adders">FA</th><th title="half adders">HA</th><th title="bits of the final adder">final</th><th title="one-bit registers">R</th><th title="critical path in XOR gate delays">CP</th>' : (RN ? '<th title="partial-product rows (a row of AND gates or Booth selectors)">rows</th>' : '<th title="multipliers">M</th>') + '<th title="adders">A</th><th title="registers">R</th><th title="critical path, u.t.: the shortest clock">CP</th>'}${loop ? '<th title="iteration bound: no retiming can make the clock per sample shorter than this">T∞</th>' : ""}${par ? '<th title="clock period divided by samples per clock">T/L</th>' : ""}</tr>
          ${bits && !isBits(b) ? "" : `<tr class="muted"><td></td><td>now</td>${cells(b)}</tr>`}
          ${ok.map(({ m, i }) => `<tr class="xl-opt" data-i="${i}" style="cursor:pointer${i === st.opt ? ";background:#eef5ff" : ""}"><td><input type="radio" name="xl-opt"${i === st.opt ? " checked" : ""}></td><td>${esc(m.label)}</td>${cells(m.after)}</tr>`).join("")}</table>
          <div class="row"><button id="xl-ocheck"${sel ? "" : " disabled"}>Check option</button> <button id="xl-oapply"${V && V.valid ? "" : " disabled"} title="Enabled once the KB has accepted it">Apply</button>${V && V.graph ? ' <a href="#" id="xl-oview">preview</a>' : ""}</div>` : `<p class="muted">None of them fits this design.</p>`}
        ${V ? `<div style="background:${V.valid ? "#eef8ee" : "#fdeeee"};border-radius:6px;padding:6px 8px;margin-top:6px"><b>${V.valid ? "✓ Valid" : "✗ Not valid"}</b>${V.valid ? `: ${esc(V.steps.map((s) => s.relation).join("; then "))}` : ""}
          ${ck.map((c) => `<div>${c.ok ? "✓" : "✗"} <b>${V.steps.length > 1 ? esc(c.op) + " " : ""}${esc(c.id)}</b>: ${esc(c.detail)}</div>`).join("")}<div style="margin-top:4px">Lean: <span class="fact"><code>${esc([...new Set(V.steps.flatMap((s) => s.lean || []))].join(", "))}</code></span></div></div>` : ""}
        ${no.length ? `<details style="margin-top:4px"><summary class="muted">${no.length} more do not fit</summary>${no.map((m) => `<div><b>${esc(m.label)}</b>: <span class="muted">${esc(m.why_not || "")}</span></div>`).join("")}</details>` : ""}</details>`;
    }
    function laPane() {
      const L = st.la, Ms = L.method === "clustered" ? [2, 3, 4, 5, 6, 8] : [2, 4, 8, 16];
      return `<div class="row">method <select id="xl-lam">${Object.entries({ scattered: "scattered: always stable, short sections", scattered_direct: "scattered, one long section", clustered: "clustered: fewest multipliers, may be unstable" }).map(([k, v]) => `<option value="${k}"${k === L.method ? " selected" : ""}>${v}</option>`).join("")}</select>
        M <select id="xl-laM" title="registers in the loop after this step">${Ms.map((v) => `<option${v === L.M ? " selected" : ""}>${v}</option>`).join("")}</select></div>
        <p class="muted small" style="margin:2px 0 6px">M is the number of registers the feedback loop gets. The clock itself only gets shorter when these registers are spread through the loop: Apply, then Retime › shortest clock, or take an option below that does both.</p>`;
    }
    const mulCtx = (cta) => ({ post, esc, fmt, cta, render, popup, graph: st.cur, clear: () => { st.live = null; popup(null); }, restart: () => { clearValues(); reset(); }, draw: (g, o) => st.drawIt(g, "", o) });
    function sidePane0() {
      const T = TOOLS[st.tool], N = st.h.length;
      const why = T.why ? `<div class="xl-why"><b>Good for</b> ${esc(T.why)}</div>` : "";
      const head = why + `${T.what ? `<p class="small" style="margin-top:0">${esc(T.what)}</p>` : ""}${T.book ? `<p class="muted small">Book ${esc(T.book)} · Lean <code>${esc(T.lean)}</code></p>` : ""}`;
      const cta = (ready, label) => `<div class="row"><button id="xl-check"${ready ? "" : " disabled"}>${label}</button> <button id="xl-apply"${st.live && st.live.valid ? "" : " disabled"} title="Enabled once the KB has accepted it">Apply</button></div>${verdict()}`;
      const mc = mulCtx(cta);
      if (st.tool === "design" && st.problem === "mult" && !st.custom) return MulPane.design(st, mc);
      if (isMulTool(st.tool)) return head + (st.cur.mult ? MulPane.not(st.cur, st.tool) ? MulPane.hint(st, mc) : (st.cur.edges.some((e) => e.delay) || st.cur.nodes.filter((n) => n.op === "output").length > 1 || st.cur.kind === "folded"
          ? `<p class="xl-hint">This design already holds registers or several copies. Do this step first: go ↶ Up in the recipe to the design before the registers.</p>` : MulPane[st.tool](st, mc))
        : `<p class="xl-hint">This tool changes the inside of a binary multiplier. <button data-problem="mult">Open the problem Binary multiplier</button></p>`);
      if (MulPane.not(st.cur, st.tool)) return head + MulPane.hint(st, mc);
      if (bit(st.cur) && st.tool === "pipeline") return head + `<p class="small">Registers go between the reduction stages: every wire that crosses the cut gets one. Pick a cut below, Check, Apply. Apply several cuts one after another for a shorter clock.</p>`;
      if (bit(st.cur) && st.tool === "retime") return head + `<p class="small">Retiming moves registers through the adders. The options below place them for the shortest clock${st.cur.nodes.length > 80 ? `; that search handles up to 80 cells and this design has ${st.cur.nodes.length}, so use the cuts of ✂ Pipeline cut here, or try N = 4` : ""}.</p>`;
      if (st.tool === "design" && st.problem === "iir" && !st.custom) {
        const P = st.iir.b.length - 1, cin = (c, i) => `<label class="small"><i>${c}(${i})</i><br><input class="xl-ic" data-c="${c}" data-i="${i}" type="number" step="any" value="${st.iir[c][i]}" style="width:4.5em"></label>`;
        return `<div class="xl-why"><b>Good for</b> Recursive filters: a sharp response from few coefficients (an order-2 IIR can replace a long FIR). The catch is the feedback loop: its delay sets the iteration bound T∞, a clock limit that pipelining cannot beat (only retiming within the loop, unfolding or look-ahead, Ch. 4 and 10).</div>
        <div class="row">order P <input id="xl-P" type="number" min="1" max="8" value="${P}" style="width:4em">
          <button data-form="direct" class="${st.form === "direct" ? "on" : ""}" title="Direct form II (canonical: P delays)">Direct form II</button><button data-form="transposed" class="${st.form === "transposed" ? "on" : ""}" title="Flow-graph reversal of direct form II; same response (SFG.transpose_iirResponse)">Transposed</button></div>
        <p class="small" style="margin:4px 0">w(n) = x(n) + Σ<sub>k=1..P</sub> a(k)·w(n − k), &nbsp; y(n) = Σ<sub>k=0..P</sub> b(k)·w(n − k)<br>
          <span class="muted">so H(z) = (b₀ + b₁z⁻¹ + … ) / (1 − a₁z⁻¹ − … ), the book's sign convention y(n) = a·y(n − 1) + x(n).</span></p>
        <div class="row"><b>Feed-forward b</b></div><div class="row" style="display:grid;grid-template-columns:repeat(4,1fr);gap:4px">${st.iir.b.map((_, i) => cin("b", i)).join("")}</div>
        <div class="row"><b>Feedback a</b> <span class="muted small">(keep the poles inside the unit circle for a decaying response)</span></div>
        <div class="row" style="display:grid;grid-template-columns:repeat(4,1fr);gap:4px">${st.iir.a.slice(1).map((_, i) => cin("a", i + 1)).join("")}</div>
        <p class="muted small">The structure keeps a(k), b(k) symbolic; the values are used by the simulation. Changing P or the form re-applies the whole recipe.
          Parallel and Fast FIR do not apply to an IIR filter (<code>iir1_not_fir</code>); see <a href="#lean/iir">1.2 IIR</a> for which transformations are valid on loops.</p>`;
      }
      if (st.tool === "design" && st.problem === "dct" && !st.custom) {
        const { N: n, inverse } = st.dct, I = st.dctInfo || {};
        return `<div class="xl-why"><b>Good for</b> Image, video and audio compression: the DCT packs most of a block's energy into a few coefficients. It is a matrix–vector product with a lot of symmetry, so the same function has circuits from ${n === 8 ? "57 down to 13" : "many down to few"} multipliers. Start from the direct form and use ⇆ Alg–arch map to get there.</div>
        <div class="row">points N <select id="xl-dctN">${[2, 4, 8, 16].map((v) => `<option${v === n ? " selected" : ""}>${v}</option>`).join("")}</select>
          <button data-dctinv="0" class="${inverse ? "" : "on"}" title="(9.46)">DCT</button><button data-dctinv="1" class="${inverse ? "on" : ""}" title="(9.47)">Inverse DCT</button></div>
        <p class="small" style="margin:4px 0">${inverse ? "x(n) = (2/N) Σ<sub>k=0..N−1</sub> e(k)·X(k)·cos((2n + 1)kπ/2N)" : "X(k) = e(k) Σ<sub>n=0..N−1</sub> x(n)·cos((2n + 1)kπ/2N)"}, &nbsp; e(0) = 1/√2, e(k) = 1 otherwise<br>
          <span class="muted">Gains: c<i>i</i> = cos(<i>i</i>π/2N), so e(0) = c${n / 2}. One clock takes a whole block of ${n} samples.${inverse ? " The circuit gives (N/2)·x(n); the scaling by 2/N, a power of two, is a shift." : ""}</span></p>
        ${I.structures ? `<table class="mtab small" style="margin:6px 0"><tr><th>structure</th><th>M</th><th>A</th><th>M for any N</th><th>book</th></tr>${I.structures.map((x) => `<tr${x.structure === "direct" ? ' style="background:#eef5ff"' : ""}><td>${esc(x.name)}${x.structure === "direct" ? " (start)" : ""}</td><td>${x.multipliers}</td><td>${x.adders}</td><td>${esc(x.formula)}</td><td class="muted">${esc(x.book)}</td></tr>`).join("")}</table>` : ""}
        <p class="muted small">Every structure is proved equal to the definition (<code>DCT.direct_correct</code>, <code>DCT.evenOdd_correct</code>, <code>DCT.fig914_correct</code>, <code>DCT.fast_correct</code>), and the inverse undoes the transform (<code>DCT.idct_of_dct</code>). See <a href="#lean/dct">the DCT page</a>. Changing N or the direction re-applies the whole recipe.</p>`;
      }
      if (st.tool === "design") return why + `
        ${st.custom ? `<p class="small">Starting from <b>${esc(st.custom.name || "your graph")}</b> (loaded in the Analyzer). <button id="xl-fir">Back to ${st.problem === "iir" ? "the IIR filter" : st.problem === "dct" ? "the DCT" : st.problem === "mult" ? "the multiplier" : "an FIR"}</button></p>` : `
        <div class="row">taps N <input id="xl-N" type="number" min="1" max="32" value="${N}" style="width:4em">
          <button data-form="direct" class="${st.form === "direct" ? "on" : ""}">Direct</button><button data-form="transposed" class="${st.form === "transposed" ? "on" : ""}">Transposed</button></div>`}
        <div class="row"><b>Coefficients</b> <span class="muted small">(used by the simulation; the structure keeps h₀…h₍N₋₁₎ symbolic)</span></div>
        ${N <= 16 ? `<div class="row" style="display:grid;grid-template-columns:repeat(4,1fr);gap:4px">${st.h.map((v, i) => `<label class="small"><i>h(${i})</i><br><input class="xl-h" data-i="${i}" type="number" value="${v}" style="width:4.5em"></label>`).join("")}</div>`
          : `<input id="xl-htxt" value="${esc(st.h.join(", "))}" style="width:100%">`}
        <p class="muted small">Changing N or the form re-applies the whole recipe; a step that no longer applies stops it.</p>`;
      if (st.tool === "fold") {
        const L = st.live, fg = L && L.preview && L.preview.kind === "folded" ? L.preview : null;
        const sets = st.fsets || (fg ? Object.fromEntries(Object.entries(fg.ops).map(([v, o]) => [v, [o.unit, o.order]])) : null);
        const nm = (st.cur ? st.cur.edges : []).filter((e) => e.multiplier || (e.gain !== undefined && String(e.gain) !== "1")).length || st.h.length;
        const units = sets ? [...new Set(Object.values(sets).map((x) => x[0]))] : [];
        const opsOf = (k) => (sets ? Object.keys(sets).filter((v) => sets[v][0][0] === k).sort((a, b) => (sets[a][0] + sets[a][1]).localeCompare(sets[b][0] + sets[b][1], undefined, { numeric: true })) : []);
        const gainOf = (v) => { const m = /^×\((.+)→(.+?)\)/.exec(v); const e = m && st.cur && st.cur.edges.find((x) => x.from === m[1] && x.to === m[2]); return e ? `× ${e.gain}` : v; };
        const sel = (v) => { const k = sets[v][0][0], pool = [...new Set([...units.filter((u) => u[0] === k), k + units.filter((u) => u[0] === k).length])];
          return `<tr><td>${esc(gainOf(v))}</td><td><select class="xl-fu" data-v="${esc(v)}">${pool.map((u) => `<option${u === sets[v][0] ? " selected" : ""}>${u}</option>`).join("")}</select></td>
            <td><select class="xl-fo" data-v="${esc(v)}">${Array.from({ length: st.FN }, (_, j) => `<option value="${j}"${j === sets[v][1] ? " selected" : ""}>${j}</option>`).join("")}</select></td></tr>`; };
        const facts = fg ? `<p class="small" style="margin:6px 0 2px"><b>Folded:</b> ${fg.nodes.filter((n) => n.op === "mult").length} multiplier(s), ${fg.nodes.filter((n) => n.op === "add").length} adder(s), one sample every ${fg.N} clocks of ${fg.clock} u.t.;
            ${fg.unit_registers} registers as one chain per unit, ${fg.min_registers} after register minimization (lifetime analysis); output ${fg.latency} sample${fg.latency === 1 ? "" : "s"} later.
            ${Object.keys(fg.r || {}).length ? `Retimed first (retiming for folding): ${Object.entries(fg.r).map(([v, x]) => `r(${esc(v)}) = ${x}`).join(", ")}.` : "No retiming needed."}</p>
          <details class="small"><summary>Folding equations D_F = N·w − P_U + v − u (${fg.folded_edges.length} edges)</summary><table class="mtab small"><tr><th>edge</th><th>w</th><th>D_F</th></tr>
            ${fg.folded_edges.map((e) => `<tr><td>${esc(e.from)} → ${esc(e.to)}</td><td>${e.w}</td><td>${e.DF}</td></tr>`).join("")}</table></details>` : "";
        return head + `<ol class="small" style="padding-left:18px"><li>Choose N: how many operations share one unit (and clocks per sample).</li><li>Press <b>Check fold</b>: the KB assigns the folding sets (ASAP order; for a recursive design, an order that respects its loops) and checks them; edit any unit or time slot below and check again.</li><li>Apply.</li></ol>
          <div class="row">N <select id="xl-FN">${[...new Set([2, 3, 4, 6, 8, nm, Math.max(2, nm >> 1)])].filter((n) => n >= 2 && n <= Math.max(8, nm)).sort((a, b) => a - b).map((n) => `<option${n === st.FN ? " selected" : ""}>${n}</option>`).join("")}</select>
            <label class="small" title="Pipelined units (P_M = ⌈T_M⌉, P_A = ⌈T_A⌉ stages) clocked at 1 u.t., as in the book's example; otherwise each operation takes one clock of max(T_M, T_A)"><input id="xl-fpip" type="checkbox"${st.fpip ? " checked" : ""}> pipelined units</label>
            ${st.fsets ? '<button id="xl-fauto" title="Forget your edits and let the KB assign the folding sets">auto-assign</button>' : ""}</div>
          ${cta(true, `Check fold (N = ${st.FN})`)}
          ${facts}
          ${sets ? `<p class="small" style="margin:8px 0 2px"><b>Folding sets</b> <span class="muted">(unit and time slot of every operation; one operation per unit and slot)</span></p>
            <table class="mtab small"><tr><th>operation</th><th>unit</th><th>slot</th></tr>${[...opsOf("M"), ...opsOf("A")].map(sel).join("")}</table>` : ""}`;
      }
      if (st.tool === "explore") return head + `<div class="row"><button id="xl-explore">Explore from the current design</button></div>${st.nb ? nbTable() : ""}`;
      if (st.tool === "finegrain") {
        const stage1 = (st.cur ? st.cur.edges : []).filter((e) => e.stage === 1 && !e.delay);
        return head + `<ol class="small" style="padding-left:18px"><li>Click the multiplier branches to split (orange), or <a href="#" id="xl-allm">select every multiplier</a>.</li>
          <li>Choose the stage times; press <b>Check split</b>; Apply.</li><li>Then <b>Pipeline between the stages</b>: the cut tool opens with the first-stage branches selected; add what else the cut needs and Check.</li></ol>
          <div class="row">Split each multiplier into <select id="xl-m1">${[[0.5, "two equal halves"], [0.25, "a short first part (¼ + ¾)"], [0.75, "a long first part (¾ + ¼)"]].map(([v, l]) => `<option value="${v}"${v === st.m1 ? " selected" : ""}>${l}</option>`).join("")}</select></div>
          <p class="small muted" style="margin:2px 0 6px">A multiplication takes T_M = ${st.tech.tm} u.t. here (Technology &amp; spec pane). Split, it becomes a first part of <b>${+(st.m1 * st.tech.tm).toFixed(3)} u.t.</b> and a second part of <b>${+((1 - st.m1) * st.tech.tm).toFixed(3)} u.t.</b> (together still ${st.tech.tm}), so the multiplier count stays the same. A register between the two parts then lets the clock tick after each part.</p>
          <div class="row chips">${st.split.size ? [...st.split].map((x) => `<span>${esc(x.replace(">", " → "))}</span>`).join("") : '<span class="muted" style="background:none;border:0">no multipliers selected</span>'} ${st.split.size ? '<button id="xl-clearsel">clear</button>' : ""}</div>
          ${cta(st.split.size > 0, `Check split (${st.split.size})`)}
          ${stage1.length ? `<div class="row" style="margin-top:10px"><button id="xl-tocut" title="Opens Pipeline cut with the ${stage1.length} first-stage branches selected">Pipeline between the stages ›</button></div>
            <p class="muted small">Book Fig. 3.8: with T_M = 10, T_A = 2 the multiplier split 6 + 4 and a latch between the stages takes the clock from 12 to 6 u.t. The latch must still sit on a feed-forward cutset.</p>` : ""}`;
      }
      if (st.tool === "pipeline") return head + `<ol class="small" style="padding-left:18px"><li>Click every edge of your cut on the canvas (orange).</li><li>Press <b>Check cut</b>.</li><li>Apply if the KB accepts it.</li></ol>
        <div class="row">k (delays per cut edge) <input id="xl-k" type="number" min="1" value="${st.k}" style="width:3.5em"></div>
        <div class="row small" title="gain·z⁻ᵏ = z⁻ᵏ·gain (Lean DSP.gain_delay_comm): the output is the same either way; only which stage the multiplier ends up in changes, and so the critical path">On a cut multiplier branch, put the multiplier
          <label><input type="radio" name="xl-gpos" value="before"${st.gpos === "before" ? " checked" : ""}> before the new register</label>
          <label><input type="radio" name="xl-gpos" value="after"${st.gpos === "after" ? " checked" : ""}> after it</label></div>
        <p class="muted small" style="margin:0 0 4px">Before: the multiplication finishes in the stage before the cut. After: the register samples the input and the multiplication moves to the next stage. Same output; compare the critical path.</p>
        <div class="row chips">${st.cut.size ? [...st.cut].map((s) => `<span>${esc(s.replace(">", " → "))}</span>`).join("") : '<span class="muted" style="background:none;border:0">no edges selected</span>'} ${st.cut.size ? '<button id="xl-clearsel">clear</button>' : ""}</div>
        ${cta(st.cut.size > 0, `Check cut (${st.cut.size} edge${st.cut.size === 1 ? "" : "s"})`)}`;
      if (st.tool === "retime") return head + `<ol class="small" style="padding-left:18px"><li>Click nodes on the canvas: r(v) cycles 0 → +1 → −1 → 0.</li><li>Press <b>Check retiming</b>.</li><li>Apply if it is legal.</li></ol>
        <div class="row chips">${Object.keys(st.r).length ? Object.entries(st.r).map(([v, r]) => `<span>r(${esc(v)}) = ${r > 0 ? "+" : ""}${r}</span>`).join("") : '<span class="muted" style="background:none;border:0">no nodes selected</span>'} ${Object.keys(st.r).length ? '<button id="xl-clearsel">clear</button>' : ""}</div>
        ${cta(Object.keys(st.r).length > 0, "Check retiming")}`;
      if (st.tool === "lookahead") return head + laPane() + cta(true, "Check look-ahead");
      if (st.tool === "transpose" && st.problem === "dct" && !st.custom) return head + `<p class="small"><b>For a transform, reversal gives the inverse.</b> A DCT circuit with every branch reversed computes the inverse DCT (up to the factor 2/N) with the same number of multipliers (<code>DCT.idct_of_dct</code>). It is another function, so it is not a step of the recipe: the button reverses the start design and the whole recipe with it.</p>
        <div class="row"><button data-dctinv="${st.dct.inverse ? 0 : 1}">Reverse into the ${st.dct.inverse ? "DCT" : "inverse DCT"}</button></div>`;
      if (st.tool === "fastconv" && st.fc.method === "cyclic") return head + fcPane() + `<p class="small muted">A cyclic convolution wraps around, so it cannot replace a FIR filter by itself. This tool builds and checks the algorithm only; there is nothing to apply to the design.</p>`;
      if (st.tool === "fastconv") return head + fcPane() + cta(true, "Check");
      if (st.tool === "systolic") return head + syPane() + cta(true, "Check");
      if (st.tool === "archmap") return head + amPane() + cta(!!st.amPrev && (st.am.rule === "structure" || !!(st.am.blocks && st.am.blocks.size)), "Check mapping");
      const par = st.tool === "unfold" ? `<div class="row">J <select id="xl-par">${[2, 3, 4].map((v) => `<option${v === st.J ? " selected" : ""}>${v}</option>`).join("")}</select></div>`
        : st.tool === "parallel" ? `<div class="row">L <select id="xl-par">${[2, 3, 4].map((v) => `<option${v === st.L ? " selected" : ""}>${v}</option>`).join("")}</select></div>`
        : st.tool === "fastfir" ? `<div class="row">FFA <select id="xl-par">${[["2", "L = 2, with H₀ + H₁"], ["2d", "L = 2, with H₀ − H₁"], ["3", "L = 3"]].map(([v, l]) => `<option value="${v}"${v === st.F ? " selected" : ""}>${l}</option>`).join("")}</select>
          <label class="small" title="The transposed fast filter (Fig. 9.5): reverse every branch and exchange inputs with outputs, last phase first; same outputs, the adders move from the inputs to the outputs (PFA.transpose_valid)"><input id="xl-ft" type="checkbox"${st.ft ? " checked" : ""}> transposed</label></div>` : "";
      return head + par + (st.tool === "parallel" || st.tool === "fastfir" ? cmpHtml() + subHtml() : "") + cta(true, "Check");
    }
    // ---- Algorithm-architecture mapping (§9.1, §9.3): what applies to this design comes from POST /api/archmap
    function amPane() {
      const R = st.amPrev && st.amPrev.res, m = st.am;
      if (!R) return `<p class="muted small">Looking for blocks to replace…</p>`;
      if (R.error) return `<p class="bad small">${esc(R.error)}</p>`;
      const M0 = ((st.results || []).slice(-1)[0] || {}).values || {}, B = R.blocks || [], sel = m.blocks || new Set();
      return `<div class="row"><label><input type="radio" name="xl-amr" value="structure"${m.rule === "structure" ? " checked" : ""}${R.dct.ok ? "" : " disabled"}> <b>Rebuild the whole transform</b></label></div>
        ${R.dct.ok ? `<p class="small muted" style="margin:0 0 4px">✓ ${esc(R.dct.detail)}, so any structure proved for it can take its place.</p>
          <table class="mtab small"><tr><th></th><th>structure</th><th>M</th><th>A</th><th>book</th></tr>
          <tr class="muted"><td></td><td>now</td><td>${fmt(M0.multipliers)}</td><td>${fmt(M0.adders)}</td><td></td></tr>
          ${R.structures.map((x) => `<tr${m.rule === "structure" && x.structure === m.structure ? ' style="background:#eef5ff"' : ""}><td><input type="radio" name="xl-ams" value="${x.structure}"${x.structure === m.structure ? " checked" : ""}></td><td>${esc(x.name)}</td><td>${x.multipliers}</td><td>${x.adders}</td><td class="muted">${esc(x.book)}</td></tr>`).join("")}</table>`
          : `<p class="small muted" style="margin:0 0 4px">Not a DCT: ${esc(R.dct.detail || "")}.</p>`}
        <div class="row" style="margin-top:8px"><label><input type="radio" name="xl-amr" value="three_mult"${m.rule === "three_mult" ? " checked" : ""}${B.length ? "" : " disabled"}> <b>4 multipliers → 3</b> <span class="muted small">(Fig. 9.13; one multiplier less, one adder more per block)</span></label></div>
        ${B.length ? `<table class="mtab small"><tr><th><input type="checkbox" id="xl-amall" title="every block"${sel.size === B.length ? " checked" : ""}></th><th>block</th><th>a</th><th>b</th><th>form</th></tr>
          ${B.map((b) => `<tr class="xl-amrow" data-keys="${esc([b.u, b.v, b.p, b.q].join(" "))}"><td><input type="checkbox" class="xl-amb" value="${esc(b.id)}"${sel.has(b.id) ? " checked" : ""}></td><td>${esc(b.u)}, ${esc(b.v)} → ${esc(b.p)}, ${esc(b.q)}</td><td>${esc(b.a)}</td><td>${esc(b.b)}</td><td class="muted">${b.sign < 0 ? "rotator" : "symmetric"}</td></tr>`).join("")}</table>
          <p class="muted small">a·u ± b·v and b·u ∓ a·v share the product with u + v or u − v. Hover a row to find the block in the graph.</p>`
          : `<p class="small muted" style="margin:0">This design has no such block (two nodes feeding the same two adders through a, b, b, ±a).</p>`}`;
    }
    // ---- sub-filters (§9.2): the polyphase components H_i of the tap list and what each sub-filter of the algorithm holds
    function subHtml() {
      if (st.problem !== "fir" || st.custom) return "";
      const p = st.tool === "parallel" ? st.L : parseInt(st.F), N = st.h.length, S = (i) => String(i).replace(/\d/g, (d) => "₀₁₂₃₄₅₆₇₈₉"[d]);
      const Hi = (i) => st.h.map((v, k) => [v, k]).filter(([, k]) => k % p === i), R = (n) => Array.from({ length: n }, (_, i) => i);
      const T = { 2: [[1, 0], [0, 1], [1, 1]], "2d": [[1, 0], [0, 1], [1, -1]], 3: [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 1, 1], [1, 1, 1]] }[st.F];
      const name = (r) => r.map((c, i) => [c, i]).filter(([c]) => c).map(([c, i], k) => (c < 0 ? " − " : k ? " + " : "") + "H" + S(i)).join("");
      const taps = (r) => R(Math.ceil(N / p)).map((k) => r.map((c, i) => [c, k * p + i]).filter(([c, t]) => c && t < N).map(([c, t], q) => (c < 0 ? "−" : q ? "+" : "") + "h" + S(t)).join("") || "0").join(", ");
      const psc = `<table class="mtab small" style="margin:4px 0">${R(p).map((i) => `<tr>${R(p).map((j) => `<td>${i >= j ? "" : "z⁻ᴸ·"}H${S((i - j + p) % p)}</td>`).join("")}</tr>`).join("")}</table>`;
      return `<details id="xl-subd" class="small"${st.subOpen ? " open" : ""}><summary><b>Sub-filters</b>: ${st.tool === "parallel" ? `${p * p} (${p} polyphase components, each used ${p} times)` : `${T.length} instead of ${p * p}`}</summary>
        <p style="margin:4px 0">Polyphase decomposition: H(z) = ${R(p).map((i) => (i ? `z${i > 1 ? "⁻" + "⁰¹²³"[i] : "⁻¹"}·` : "") + `H${S(i)}(z${"⁰¹²³⁴"[p]})`).join(" + ")}</p>
        <table class="mtab small"><tr><th>sub-filter</th><th>taps</th></tr>${(st.tool === "parallel" ? R(p).map((i) => R(p).map((j) => +(i === j))) : T).map((r) => `<tr><td>${name(r)}</td><td>${taps(r)}</td></tr>`).join("")}</table>
        <p style="margin:6px 0 0">Block filter Y = H·X with the pseudocirculant matrix H (rows y(${p}k + i), columns x(${p}k + j); z⁻ᴸ is one block clock):</p>${psc}
        <p class="muted">Lean <code>DSP.Polyphase.polyphase_decomp</code>, <code>DSP.Polyphase.polyphase_matrix</code>${st.tool === "parallel" ? "" : `, <code>DSP.${st.F === "2d" ? "FastFIR.ffa2d_valid" : "FastFIR.ffa_correct"}</code>`}</p></details>`;
    }
    // ---- Fast convolution (Ch. 8): the algorithm in normal form, previewed by POST /api/fastconv; the step itself is the global op fastconv
    function fcPane() {
      const f = st.fc, P = st.fcPrev && st.fcPrev.res, N = st.h.length;
      const sel = `<select id="xl-fcm">${Object.entries(FCM).map(([k, v]) => `<option value="${k}"${k === f.method ? " selected" : ""}>${v}</option>`).join("")}</select>`;
      const Lsel = f.method === "book" ? `<select id="xl-fci">${Object.entries(FCBOOK).map(([k, v]) => `<option value="${k}"${k === f.instance ? " selected" : ""}>${v[0]}</option>`).join("")}</select>`
        : `L <select id="xl-fcL">${(f.method === "iterated" ? [4, 6, 8] : f.method === "cyclic" ? [2, 3, 4, 6] : [2, 3, 4]).map((v) => `<option${v === +f.L ? " selected" : ""}>${v}</option>`).join("")}</select>`;
      const extra = /cook_toom/.test(f.method) ? `<div class="row small">points <input id="xl-fcpts" placeholder="default 0, 1, −1, 2, …" value="${esc(f.points)}" style="width:12em"> <span class="muted">${f.method === "cook_toom" ? "L + L − 1" : "L + L − 2"} distinct numbers</span></div>`
        : /winograd/.test(f.method) ? `<div class="row small">moduli <input id="xl-fcmod" placeholder="e.g. p, p - 1, p + 1" value="${esc(f.moduli)}" style="width:12em"> <span class="muted">coprime, total degree ${f.method === "winograd" ? "≥ 2L − 1" : "= 2L − 2"}</span></div>` : "";
      let pv = `<p class="muted small">Building the algorithm…</p>`;
      if (P && P.error) pv = `<p class="bad small">${esc(P.error)}</p>`;
      else if (P) { const A = P.algorithm, c = P.costs, frac = [A.A, A.D, A.C].some((M) => M.some((r) => r.some((v) => v.includes("/"))));
        const mat = (M, lab) => `<table class="mtab small" style="display:inline-table;margin:2px 6px 2px 0"><caption class="muted">${lab}</caption>${M.map((r) => `<tr>${r.map((v) => `<td style="text-align:right">${esc(v)}</td>`).join("")}</tr>`).join("")}</table>`;
        const L = A.N, subN = N % L ? null : N / L;
        pv = `<div style="background:${P.valid ? "#f3f8f3" : "#fdeeee"};border-radius:6px;padding:6px 8px;margin:6px 0" class="small">
          <b>${P.valid ? "✓" : "✗"} ${esc(A.name || FCM[A.method] || A.method || "algorithm")}</b>: ${f.method === "cyclic" ? `${A.N}-point cyclic` : `${A.N} × ${A.L} linear`} convolution with <b>${c.mults}</b> multiplications instead of ${c.direct_mults}
          ${A.points ? `<br>points ${A.points.map(esc).join(", ")}` : ""}${A.moduli ? `<br>moduli ${A.moduli.map(esc).join(" · ")}` : ""}
          <br>${P.valid ? "valid" : "not valid"}: Σᵢ C·A·D = convolution (Lean <code>${esc((P.lean && (P.lean.construction || P.lean.normal_form)) || "FC.eval_correct")}</code>)
          ${f.method === "cyclic" ? "" : `<br>as an L = ${L} parallel FIR of N = ${N} taps: ${subN ? `<b>${c.mults}</b> sub-filters of ${subN} taps = ${c.mults * subN} multipliers (plain parallel: ${L * N})` : `L must divide N (now N = ${N})`}`}
          ${frac && f.method !== "cyclic" ? `<br><span class="bad">fractions in A, D or C: proved as a convolution, not yet as a fast FIR (Lean FFA tables are integers)</span>` : ""}
          <details style="margin-top:4px"><summary>A (pre-add coefficients), D (pre-add data), C (post-add)</summary>${mat(A.A, "A")}${mat(A.D, "D")}${mat(A.C, "C")}
            <p class="muted">s = C·diag(A h)·(D x). Pre-additions ${c.adds_data}, post-additions ${c.adds_post} (no sharing).</p></details></div>`; }
      return `<div class="row">${sel} ${Lsel}</div>${extra}${pv}`;
    }
    // ---- Systolic arrays (Ch. 7): FIR designs as a step (global op systolic); 2D matrix arrays and DGs with delays as checks
    const SYD = { B1: "B1: broadcast inputs, results move", F: "F: inputs move, fan-in results (= direct form)", W2: "W2: inputs and results move the same way", dualW2: "dual W2: inputs and results move the same way, reversed",
      W1: "W1 (HUE 1/2)", B2: "B2 (weights move)", R1: "R1 (weights move)", R2: "R2 (weights move)", dualR2: "dual R2 (weights move)", ex741: "Example 7.4.1 (weights move)", custom: "your own d, p, s" };
    function syPane() {
      const y = st.sy, P = st.syPrev && st.syPrev.res;
      const sel = `<select id="xl-syd">${Object.entries(SYD).map(([k, v]) => `<option value="${k}"${k === y.design ? " selected" : ""}>${esc(v)}</option>`).join("")}</select>`;
      const cust = y.design === "custom" ? `<div class="row small">d <input class="xl-syv" data-k="d" value="${esc(y.d)}" style="width:4em"> p <input class="xl-syv" data-k="p" value="${esc(y.p)}" style="width:4em"> s <input class="xl-syv" data-k="s" value="${esc(y.s)}" style="width:4em"></div>` : "";
      let pv = "";
      if (P && P.error) pv = `<p class="bad small">${esc(P.error)}</p>`;
      else if (P && P.mapping) pv = `<div class="small" style="background:#f6f6f6;border-radius:6px;padding:6px 8px;margin:6px 0">
          d = (${P.mapping.d}), p = (${P.mapping.p}), s = (${P.mapping.s}) ${P.feasible ? `· HUE ${P.hue_den === 1 ? "1" : "1/" + P.hue_den} · ${P.pe_count} processors` : "· <span class='bad'>infeasible</span>"}
          <table class="mtab small" style="margin-top:4px"><tr><th>signal</th><th>pᵀe</th><th>sᵀe</th><th></th></tr>${P.edges.map((e) => `<tr><td>${esc(e.label)}${e.reversed ? " (reversed)" : ""}</td><td>${e.pe}</td><td>${e.se}</td><td class="muted">${esc(e.role || "")}</td></tr>`).join("")}</table></div>`;
      const mm = st.mm, M = mm.res, dl = st.dl, Dl = dl.res;
      const mmOut = !M ? "" : M.error ? `<p class="bad small">${esc(M.error)}</p>` : `<div class="small" style="background:${M.feasible && M.correct ? "#eef8ee" : "#fdeeee"};border-radius:6px;padding:6px 8px;margin-top:6px">
          ${M.checks.map((c) => `<div>${c.ok ? "✓" : "✗"} ${esc(c.detail)}</div>`).join("")}
          ${M.feasible ? `<div style="margin-top:4px"><b>${M.correct ? "✓ The array computed C = A·B" : "✗ wrong product"}</b>, clock by clock (${M.pe_count} processors, clocks ${M.time_span[0]}…${M.time_span[1]}, HUE 1/${M.hue_den}; Lean <code>DG.matArray_correct</code>)</div>
            ${mmSVG(M)}<table class="mtab small" style="margin-top:4px"><tr><th>edge</th><th>Pᵀe</th><th>sᵀe</th><th></th></tr>${M.edges.map((e) => `<tr><td>${esc(e.id)}</td><td>(${e.pe})</td><td>${e.se}</td><td class="muted">${esc(e.role)}</td></tr>`).join("")}</table>` : ""}</div>`;
      const dlOut = !Dl ? "" : Dl.error ? `<p class="bad small">${esc(Dl.error)}</p>` : `<div class="small" style="background:${Dl.feasible ? "#eef8ee" : "#fdeeee"};border-radius:6px;padding:6px 8px;margin-top:6px">
          <table class="mtab small"><tr><th>edge</th><th>e</th><th>w</th><th>pᵀe</th><th>sᵀe + w·N′·|sᵀd|</th><th>≥ T = 1</th></tr>${Dl.edges.map((e) => `<tr><td>${esc(e.id)}</td><td>(${e.e})</td><td>${e.w}</td><td>${e.pe}</td><td>${e.link}</td><td>${e.ok ? "✓" : "✗"}</td></tr>`).join("")}</table>
          ${Dl.checks.map((c) => `<div>${c.ok ? "✓" : "✗"} ${esc(c.detail)}</div>`).join("")}<div class="muted">Lean <code>DG.delaySched_iff</code> (7.24): the link delays are the registers of each edge in the array.</div></div>`;
      return `<div class="row">${sel}</div>${cust}${pv}
        <details id="xl-mmd" class="small" style="margin-top:8px"${mm.open ? " open" : ""}><summary><b>2D arrays for matrix multiplication</b> (§7.5)</summary>
          <p class="muted" style="margin:4px 0">Good for: matrix products (filters banks, transforms, neural layers) on a grid of identical cells. Pick a book solution; the KB maps the 3D DG of C = A·B and runs the array clock by clock.</p>
          <div class="row">solution <select id="xl-mms">${["sol1", "sol2", "sol3", "sol4", "sol5", "sol6", "sol2_printed", "sol7_printed"].map((k) => `<option value="${k}"${k === mm.solution ? " selected" : ""}>${k.replace("sol", "Solution ").replace("_printed", " as printed")}</option>`).join("")}</select>
            R <input id="xl-mmR" type="number" min="1" max="8" value="${mm.R}" style="width:3em"> C <input id="xl-mmC" type="number" min="1" max="8" value="${mm.C}" style="width:3em"> K <input id="xl-mmK" type="number" min="1" max="8" value="${mm.K}" style="width:3em">
            <button id="xl-mmrun">Check array</button></div>${mmOut}</details>
        <details id="xl-dld" class="small" style="margin-top:6px"${dl.open ? " open" : ""}><summary><b>DGs with delays</b> (§7.6, Example 7.6.1)</summary>
          <p class="muted" style="margin:4px 0">Good for: recursive algorithms, where some DG edges carry delays. An edge with w delays is met in every iteration iff sᵀe + w·N′·|sᵀd| ≥ T (7.24). Edges a = (0, 1), b = (1, 0), c = (−1, −1) with 4 delays; d = (0, 1), p = (1, 0).</p>
          <div class="row">s = (<input id="xl-dls1" type="number" value="${dl.s1}" style="width:3em">, <input id="xl-dls2" type="number" value="${dl.s2}" style="width:3em">) N′ <input id="xl-dlN" type="number" min="1" value="${dl.N1}" style="width:3em"> <button id="xl-dlrun">Check (7.24)</button></div>${dlOut}</details>`;
    }
    // processor grid of a 2D array: one circle per processor (data-role="pe"), the three link directions drawn at the first one
    function mmSVG(M) {
      const P = M.pes, xs = P.map((q) => q[0]), ys = P.map((q) => q[1]), x0 = Math.min(...xs), y0 = Math.min(...ys), S = 34;
      const W = (Math.max(...xs) - x0 + 1) * S + 40, H = (Math.max(...ys) - y0 + 1) * S + 40, X = (q) => 30 + (q[0] - x0) * S, Y = (q) => 30 + (q[1] - y0) * S;
      const col = { a: "#1f6fb2", b: "#e07b00", c: "#1f7a3a" }, q0 = P[0];
      const arrows = M.edges.filter((e) => e.pe[0] || e.pe[1]).map((e) => `<line data-role="link" data-edge="${e.id}" x1="${X(q0)}" y1="${Y(q0)}" x2="${X(q0) + e.pe[0] * S * 0.8}" y2="${Y(q0) + e.pe[1] * S * 0.8}" stroke="${col[e.id]}" stroke-width="2" marker-end="url(#mmarr)"/>`).join("");
      return `<svg width="${Math.min(W, 380)}" viewBox="0 0 ${W} ${H}" style="display:block;margin-top:4px"><defs><marker id="mmarr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="#555"/></marker></defs>
        ${P.map((q) => `<circle data-role="pe" cx="${X(q)}" cy="${Y(q)}" r="9" fill="#fff" stroke="#333"><title>processor (${q})</title></circle>`).join("")}${arrows}
        <text x="4" y="${H - 4}" font-size="10">${M.edges.map((e) => `<tspan fill="${col[e.id]}">${e.id}: ${e.pe[0] || e.pe[1] ? `→ (${e.pe})` : "stays"}, ${e.se} D  </tspan>`).join("")}</text></svg>`;
    }
    // Parallel vs Fast FIR on the current design: the same L samples per clock, different cost (computed by the KB, not formulas)
    function cmpHtml() {
      const C = st.cmp; if (!C) return `<p class="muted small">Comparing plain parallel and fast FIR on this design…</p>`;
      const row = (lab, r, on) => r && r.valid && r.after ? `<tr${on ? ' style="background:#eef5ff"' : ""}><td>${lab}</td>${["multipliers", "adders", "delays", "critical_path", "sample_period"].map((k) => `<td>${fmt(r.after[k])}</td>`).join("")}</tr>`
        : `<tr${on ? ' style="background:#eef5ff"' : ""}><td>${lab}</td><td colspan="5" class="muted small">${esc((r && ((r.checks || []).filter((c) => !c.ok).map((c) => (c.id === "fir_direct" ? (st.problem === "iir" && !st.custom ? "Not for an IIR filter: block FIR and the FFA realize FIR filters only (Lean iir1_not_fir). Use Unfold for J samples per clock." : st.problem === "dct" && !st.custom ? "Not for a DCT: it is a block transform, not a filter, and already takes N samples per clock. Use Alg–arch map to save multipliers." : "Needs the direct-form FIR: go to ⌂ Start (or the direct-form design) first.") : WHY[c.id] || c.detail || c.id)).join(" ") || r.error)) || "n/a")}</td></tr>`;
      const b = C.plain && C.plain.before;
      return `<table class="mtab small" style="margin:6px 0"><tr><th>L = ${C.p}</th><th>M</th><th>A</th><th>R</th><th>CP</th><th>T_clk/L</th></tr>
        ${b ? `<tr class="muted"><td>now</td>${["multipliers", "adders", "delays", "critical_path", "sample_period"].map((k) => `<td>${fmt(b[k])}</td>`).join("")}</tr>` : ""}
        ${row(`plain ${C.p}-parallel`, C.plain, st.tool === "parallel")}${C.p <= 3 ? row(`${st.tool === "fastfir" && st.ft ? "transposed " : ""}fast FIR ${C.p}-FFA`, C.ffa, st.tool === "fastfir") : `<tr><td colspan="6" class="muted">no ${C.p}-FFA (2 and 3 only)</td></tr>`}</table>
        <p class="muted small">Both give L = ${C.p} samples per clock and the same outputs; the FFA trades multipliers for adders.</p>`;
    }
    function editorPane() {
      const txt = st.gaText ?? JSON.stringify(shownGraph(), null, 1);
      return `<p class="small" style="margin-top:0">The design on the canvas as JSON (SFG: gains on edges; DFG: op nodes). Edit it, then analyze it (results in Graph metrics) or explore from it.</p>
        <textarea id="xl-json" rows="16">${esc(txt)}</textarea>
        <div class="row"><button id="xl-analyze">Analyze</button> <button id="xl-usestart" title="Use this graph as the start design (the recipe restarts)">Use as start design</button> <button id="xl-revert" title="Back to the design on the canvas">Revert</button></div>`;
    }
    function metricsPane(R, R0, label) {
      if (!R) return `<p class="muted small">Analyzing…</p>`;
      if (R.error) return `<p class="bad">${esc(R.error)}</p>`;
      const v = R.values || {}, v0 = (R0 && R0.values) || R0 || {};
      const SHORT = { multipliers: rowLevel() ? "rows" : "M", adders: "A", macs: "MAC", ops_per_sample: "ops/sample", delays: "delays", registers: "regs", critical_path: "CP", iteration_bound: "T∞",
        parallelism: "L", clock_period: "T_clk", sample_period: "T_clk/L", throughput: "throughput", data_rate: "data rate", concurrency: "concurrency", area: "area", folding_factor: "N (fold)", full_adders: "FA", half_adders: "HA", dots: "dots", final_adder_bits: "final adder" };
      const cf = (x) => { if (typeof x !== "number") return fmt(x); const a = Math.abs(x); return a >= 1e9 ? (x / 1e9).toFixed(2) + "G" : a >= 1e6 ? (x / 1e6).toFixed(1) + "M" : a >= 1e4 ? (x / 1e3).toFixed(1) + "k" : fmt(x); };
      // one register chip: delays Σw (= registers of a direct mapping, used for area); fan-out sharing shown inside it when it saves some.
      // MACs per sample = multipliers / L, so it only says something new when L > 1 (it is labelled ×/sample then)
      const TIP = { delays: "registers: Σ z⁻¹ on all edges (one register per delay, as in the area model)", macs: "multiplications per input sample = multipliers / L (MACs per sample)" };
      SHORT.delays = "regs"; SHORT.macs = "×/sample";
      const keys = Object.keys(v).filter((k) => v[k] !== null && typeof v[k] !== "object" && k !== "registers" && !(k === "macs" && (v.parallelism || 1) <= 1) && !(v.full_adders !== undefined && (k === "iteration_bound" || k === "concurrency" || (k === "clock_period" && v.parallelism <= 1) || (k === "sample_period" && v.parallelism <= 1))));
      const t = st.tech;
      return `<div class="small muted" style="margin:0 0 4px">${esc(label)}${st.gaRes ? ' · <a href="#" id="xl-mback">back to the canvas</a>' : ""} · <span title="start design value in grey">vs start</span> · <a href="#" id="xl-totech" title="Open the Technology &amp; spec pane">${v.full_adders !== undefined ? `times in XOR gate delays, 1 = ${t.ns} ns` : `T_M ${t.tm}, T_A ${t.ta} u.t., 1 u.t. = ${t.ns} ns, W ${t.W}`}</a></div>
        <div class="mchips">${keys.map((k) => { const d = v0[k] !== undefined && v0[k] !== v[k];
          const sh = k === "delays" && v.registers != null && v.registers < v.delays ? `<i title="with fan-out sharing (one shift register per node, §4.4.3)"> (${esc(cf(v.registers))} shared)</i>` : "";
          return `<div class="mc${d ? " ch" : ""}" title="${esc(TIP[k] || k.replace(/_/g, " "))}: ${esc(fmt(v[k]))} (start ${esc(fmt(v0[k]))})"><span>${esc(SHORT[k] || k.replace(/_/g, " "))}</span><b>${esc(cf(v[k]))}</b>${sh}${d ? `<s>${esc(cf(v0[k]))}</s>` : ""}</div>`; }).join("")}</div>
        ${specHtml()}
        ${R.details && R.details.critical_path_nodes ? `<div class="small" style="margin-top:4px"><span style="color:#d0312d">CP</span>: ${esc(R.details.critical_path_nodes.join(" → "))}</div>` : ""}
        ${(R.notes || []).length ? `<div class="muted small">${R.notes.map(esc).join("<br>")}</div>` : ""}
        <div class="small"><a href="#lean/graph-metrics">definitions ›</a></div>`;
    }
    // ---- Technology & spec pane
    const TECH_FIELDS = [
      ["Timing", [["tm", "T_M", "multiplier time (u.t.)"], ["ta", "T_A", "adder time (u.t.)"], ["ns", "1 u.t. =", "nanoseconds per time unit"]]],
      ["Word and area", [["W", "W", "word length (bits)"], ["am", "A_M", "multiplier area (default W²)"], ["aa", "A_A", "adder area (default W)"], ["ar", "A_R", "register area (default W)"]]],
      ["Power", [["cm", "C_M/C_A", "multiplier to adder capacitance (default W)"], ["cr", "C_R/C_A", "register to adder capacitance (0 = the book's model)"], ["v0", "V₀", "supply voltage (V)"], ["vt", "V_t", "threshold voltage (V)"]]]];
    function techPane() {
      const t = st.tech, a = tw(), ph = { am: a.AM, aa: a.AA, ar: a.AR, cm: a.CMr };
      const inp = ([k, l, tip]) => `<label class="tf" title="${esc(tip)}"><span>${esc(l)}</span><input data-tech="${k}" type="number" step="any" min="0" value="${t[k] ?? ""}" placeholder="${ph[k] ?? ""}"></label>`;
      return `<p class="small muted" style="margin-top:0">Technology: the same for every design you compare. Times are in units (u.t.); the book's examples use T_M = 2, T_A = 1. Empty area and capacitance boxes follow W.</p>
        ${TECH_FIELDS.map(([g, fs]) => `<div class="tgrp"><b>${g}</b><div class="tfs">${fs.map(inp).join("")}</div></div>`).join("")}
        <div class="tgrp"><b>Target spec</b> <span class="small muted">(this scenario)</span><div class="tfs">
          <label class="tf"><span>Require</span><select data-tech="tkind">${[["none", "nothing (fastest)"], ["rate", "sample rate (MS/s)"], ["clock", "clock frequency (MHz)"]].map(([k, l]) => `<option value="${k}"${t.tkind === k ? " selected" : ""}>${l}</option>`).join("")}</select></label>
          ${t.tkind !== "none" ? `<label class="tf"><span>${t.tkind === "rate" ? "MS/s" : "MHz"}</span><input data-tech="tval" type="number" step="any" min="0" value="${t.tval}"></label>
          <label class="tf" title="Lower the supply until the design just meets the target (power ∝ V², §3.4)"><input data-tech="vscale" type="checkbox"${t.vscale ? " checked" : ""}> scale the supply voltage</label>` : ""}</div></div>
        ${specHtml()}
        <div class="row"><button id="xl-techreset">Book defaults</button> <span class="small muted">Saved in this browser; every metric and verdict updates at once.</span></div>`;
    }
    // the verdict of the shown design against the target spec, and its power relative to the start design (POST /api/ppa, target mode)
    function specHtml() {
      const t = st.tech; if (t.tkind === "none") return `<div class="small muted spec">No target spec: the metrics are at each design's fastest clock. <a href="#" id="xl-totech2">Set a sample rate or clock ›</a></div>`;
      const S = st.spec; if (!S) return `<div class="small muted spec">Checking the target…</div>`;
      if (S.error) return `<div class="small bad spec">${esc(S.error)}</div>`;
      const c = S.cur, b = S.start, ok = c.feasible;
      const pw = b && b.power && c.power ? c.power / b.power : null;
      return `<div class="spec ${ok ? "ok" : "bad"}"><b>${ok ? "✓ Meets" : "✗ Misses"}</b> ${esc(S.goal)}: needs CP ≤ ${fmt(S.clk)} u.t.; this design has ${fmt(S.cp)} u.t${ok && S.cp ? `. (slack ×${fmt(S.clk / S.cp)})` : ""}.
        ${ok && t.vscale && c.beta < 1 ? `Supply can drop to ${fmt(c.V)} V (β = ${fmt(c.beta)}).` : ""}
        ${!b ? "" : !b.feasible ? "The start design misses this target." : pw ? `Power at this rate: ${pw < 1 ? `<b>${fmt(pw)}×</b>` : `${fmt(pw)}×`} the start design's.` : ""}</div>`;
    }
    async function computeSpec(g, g0, cp, L) {
      const t = st.tech; if (t.tkind === "none") { st.spec = null; return; }
      const key = JSON.stringify([t, g === g0 ? 0 : st.results.indexOf(st.results.find((x) => x.graph === g)), st.node.id, st.gaRes ? 1 : 0]);
      if (st.spec && st.spec.key === key) return;
      const v = +t.tval; if (bit(g) && v > 0) { const clk = 1000 / v / (+t.ns || 1) * (t.tkind === "rate" ? L : 1);   // gates: speed only, the word-level power model does not apply
        st.spec = { key, cur: { feasible: cp <= clk + 1e-9, beta: 1 }, start: null, cp, clk, goal: t.tkind === "rate" ? `${v} MS/s` : `${v} MHz clock` }; return; }
       if (!(v > 0)) { st.spec = { key, error: "Give a positive target." }; return; }
      const W = +t.W || 16, a = tw();
      const tech = { TM: +t.tm, TA: +t.ta, AM: a.AM, AA: a.AA, AR: a.AR, CM: a.CMr * W, CA: W, CR: a.CRr * W, V0: +t.v0, Vt: +t.vt };
      const unit = 1000 / v / (+t.ns || 1);   // ns per sample (rate) or per clock (clock), in u.t.
      const one = async (gr, Lx) => { const r = await post("/api/ppa", { mode: "target", technology: tech, word_bits: W, voltage_scaling: !!t.vscale,
        sample_period: t.tkind === "rate" ? unit : unit / Lx, candidates: [{ name: "d", graph: gr }] }); return r.error ? r : (r.candidates || r.results || [])[0] || r; };
      const L0 = (st.results[0].values || {}).parallelism || 1;
      const [c, b] = await Promise.all([one(g, L), one(g0, L0)]);
      if (c.error || c.detail) { st.spec = { key, error: "PPA: " + (c.error || c.detail) }; return; }
      st.spec = { key, cur: c, start: b && !b.error ? b : null, cp, clk: t.tkind === "rate" ? unit * L : unit,
        goal: t.tkind === "rate" ? `${v} MS/s` : `${v} MHz clock` };
    }
    function plotHtml(y, yref, L) {
      const N = Math.min(32, y.length), vals = [...y.slice(0, N), ...yref.slice(0, N)], mx = Math.max(1, ...vals.map(Math.abs)), W = 640, H = 140, x0 = 22, dx = (W - x0 - 10) / N, sy = (v) => H / 2 - v / mx * (H / 2 - 14);
      return `<svg viewBox="0 0 ${W} ${H}" style="width:100%;max-width:${W}px;border:1px solid #eee;background:#fff">
        <line x1="${x0}" y1="${H / 2}" x2="${W - 5}" y2="${H / 2}" stroke="#bbb"/>
        <rect x="${x0 + L * st.clk * dx - dx / 2}" y="2" width="${L * dx}" height="${H - 4}" fill="#1f6fb2" opacity="0.08"/>
        ${Array.from({ length: N }, (_, n) => { const X = x0 + n * dx;
          return `<line x1="${X}" y1="${H / 2}" x2="${X}" y2="${sy(y[n])}" stroke="#1f6fb2" stroke-width="2"/><circle cx="${X}" cy="${sy(y[n])}" r="3" fill="#1f6fb2"><title>y(${n}) = ${fmt(y[n])}</title></circle>
            <circle cx="${X}" cy="${sy(yref[n])}" r="5" fill="none" stroke="#e07b00"><title>start design: ${fmt(yref[n])}</title></circle>${n % 4 === 0 ? `<text x="${X}" y="${H - 2}" font-size="9" text-anchor="middle">${n}</text>` : ""}`; }).join("")}
        <text x="4" y="11" font-size="10" fill="#1f6fb2">● y(n) this design</text><text x="130" y="11" font-size="10" fill="#e07b00">○ start design (with the latency)</text>
        <text x="330" y="11" font-size="10" fill="#555">shaded: clock k = ${st.clk}</text></svg>`;
    }
    const shownGraph = () => { const res = st.results; const s = st.view >= 0 && res[st.view] ? res[st.view] : [...res].reverse().find((x) => x.graph) || res[0]; return s.graph; };
    async function render() { return keepScroll(renderInner); }
    async function renderInner() {
      if (!st.results) await replay();
      if (!st.results) return;
      if (st.tool === "parallel" || st.tool === "fastfir") {
        const p = st.tool === "parallel" ? st.L : parseInt(st.F), fp = st.tool === "fastfir" ? paramsOf("fastfir") : { ffa: String(p) }, fk = JSON.stringify(fp);
        if (!st.cmp || st.cmp.p !== p || st.cmp.fk !== fk || st.cmp.g !== st.cur) {
          const [a, b] = await Promise.all([post("/api/rules/global", { op: "parallel", graph: st.cur, params: { ffa: "plain" + p }, t_mult: +st.tech.tm, t_add: +st.tech.ta }),
            p <= 3 ? post("/api/rules/global", { op: "fastfir", graph: st.cur, params: fp, t_mult: +st.tech.tm, t_add: +st.tech.ta }) : null]);
          st.cmp = { p, fk, g: st.cur, plain: { ...a, graph: undefined }, ffa: b && { ...b, graph: undefined } };
        }
      }
      if (st.tool === "fastconv") { const pr = fcParams(), key = JSON.stringify(pr);
        if (!st.fcPrev || st.fcPrev.key !== key) st.fcPrev = { key, res: await post("/api/fastconv", pr.instance ? { instance: pr.instance } : pr.n ? pr : { ...pr, N: pr.L }) }; }
      if (st.tool === "archmap" && (!st.amPrev || st.amPrev.g !== st.cur)) {
        const r0 = st.cur.kind === "sfg" ? await post("/api/archmap", { graph: st.cur }) : { blocks: [], structures: [], dct: { ok: false, detail: "this is a folded or DFG design; map before folding" } }; st.amPrev = { g: st.cur, res: r0 };
        if (!r0.error) { st.am.blocks = new Set(r0.blocks.map((b) => b.id)); st.am.rule = r0.dct.ok || !r0.blocks.length ? "structure" : "three_mult";
          if (r0.structures.length && !r0.structures.some((x) => x.structure === st.am.structure)) st.am.structure = "evenodd"; } }
      if (st.tool === "archmap" && !st.am.blocks && st.amPrev.res.blocks) st.am.blocks = new Set(st.amPrev.res.blocks.map((b) => b.id));
      if (st.tool === "systolic") { const pr = syParams(), key = JSON.stringify(pr) + st.h.length;
        if (!st.syPrev || st.syPrev.key !== key) st.syPrev = { key, res: await post("/api/dg", { taps: st.h.length, samples: 6, ...pr }) }; }
      const res = st.results, broken = res.some((x) => x.step && !x.ok);
      const shown = st.view >= 0 && res[st.view] ? res[st.view] : [...res].reverse().find((x) => x.graph) || res[0];
      const g = shown.graph, cur = st.cur, base = res.find((x) => x.graph && bit(x.graph) === bit(g)) || res[0], g0 = base.graph;   // compared with the start design of the same level (rows or full adders)
      // simulation: this design against the start design (the KB's relation says they compute the same, up to a latency)
      let simHtml = "", sim = null, L = 1;
      if (cur.mult) { MulPane.stop(st); await MulPane.info(st, { post }, MulPane.metaOf(cur)); }
      const dots = await dotsOf(res, shown);
      if (bit(g)) sim = MulPane.sim(st, g), simHtml = sim.html, L = sim.R.copies;
      else try {
        const rx = (n) => (n >= 0 && n < 512 ? RND[n] : 0);
        const ch = rowLevel() && !st.mul.b ? MulPane.coef({ ...st.mul, b: 1 }) : coef(), a = simAny(g, ch, rx, 64), b0 = simulateSFG(g0, ch, rx, 64 * a.L);   // b = 0 would hide every difference
        let lat = null; for (let d = 0; d < Math.max(40, 12 * a.L) && lat === null; d++) if (a.y.slice(0, d + 100).every((v, n) => Math.abs(v - (n - d >= 0 ? b0.y[n - d] : 0)) < 1e-9)) lat = d;
        sim = simAny(g, coef(), xin(), 64); L = sim.L;
        const r0 = simulateSFG(g0, coef(), xin(), 64 * L).y, yref = sim.y.map((_, n) => (lat !== null && n - lat >= 0 ? r0[n - lat] : 0));
        simHtml = `<p class="small">${lat !== null ? "✓" : "✗"} <b>Simulated</b> with your ${rowLevel() ? "b" : "coefficients"}: ${lat !== null ? `same output as the start design${lat ? `, ${lat} sample${lat > 1 ? "s" : ""} later (latency)` : ""}` : "output differs from the start design"}
          (100 samples of a random input).${L > 1 ? ` One clock handles ${L} samples.` : ""}${sim.folded ? ` The folded hardware was run clock by clock: ${g.N} clocks per ${sim.L > 1 ? `block of ${sim.L} samples` : "sample"}, units shared as in the folding sets.` : ""}</p>${plotHtml(sim.y, yref, L)}`;
      } catch (e) { simHtml = `<p class="bad">Simulation: ${esc(e.message)}</p>`; }
      const RK = [...new Map([...keysOf(res[0].values), ...(res.some((x) => isBits(x.values)) ? BITKEYS : [])]).entries()], vals = (v) => RK.map(([k]) => `<td>${fmt(v && v[k])}</td>`).join("");
      const delta = (a, b) => isBits(a) !== isBits(b) ? "" : RK.map(([k]) => { const x = a && a[k], y = b && b[k]; if (x === undefined || y === undefined || x === y) return "<td></td>"; return `<td>${y > x ? "+" : "−"}${fmt(Math.abs(y - x))}</td>`; }).join("");
      if (!st.gaRes && !st.mcache.has(g)) st.mcache.set(g, shown === res[0] ? { values: res[0].values } : await post("/api/graph/analyze", { graph: g, params: TP() }));
      if (shown === res[0] && !st.mcache.get(g).details) st.mcache.set(g, await post("/api/graph/analyze", { graph: g, params: TP() }));
      const shownLabel = shown.step ? opLabel(shown.step) : shown.label;
      { const mv = (st.gaRes || st.mcache.get(g) || {}).values || {}; await computeSpec(g, g0, mv.critical_path, mv.parallelism || 1); }
      // ---- ribbon: Transform and View tabs
      const groups = []; for (const [id, t] of Object.entries(TOOLS)) { let gr = groups.find((x) => x.name === t.group); if (!gr) groups.push(gr = { name: t.group, ids: [] }); gr.ids.push(id); }
      const rb = (attrs, on, ic, label, tip, extra = "") => `<button class="xl-tool${on ? " on" : ""}" ${attrs} title="${esc(tip || label)}"${extra}><span class="ic">${ic}</span>${esc(label)}</button>`;
      const grp = (name, btns) => `<div class="xl-group"><div class="xl-btns">${btns}</div><div class="xl-gl">${esc(name)}</div></div>`;
      const gvs = (q0 => q0 && q0._gv)(host.querySelector("#xl-gv")), bookOK = !gvs || gvs.bookLay !== false, dfgOnly = g.kind === "dfg", gm = bit(g) ? (st.gv.mode === "block" ? "block" : "dfg") : dfgOnly ? "dfg" : st.gv.mode;
      const transformTab = groups.map((gr) => grp(gr.name, gr.ids.map((id) => { const t = TOOLS[id];
          const btn = `<button class="xl-tool${st.tool === id ? " on" : ""}" data-tool="${id}" title="${esc(id === "design" ? `${t.what || t.name} Problem: ${PROBLEMS[st.problem][0]}.` : t.what || t.name)}"><span class="ic">${t.ic}</span>${esc(t.name)}${t.planned ? '<span class="muted" style="font-size:10px">planned</span>' : ""}</button>`;
          // Design carries the design-problem menu: a small ▾ at its top right (FIR default, IIR, more later)
          return id !== "design" ? btn : `<span class="xl-prob">${btn}<span id="xl-prob" class="xl-prob-caret" role="button" tabindex="0" title="Design problem: ${esc(PROBLEMS[st.problem][0])}. Choose another predefined problem">▾</span>
            <span id="xl-probmenu" class="xl-probmenu" hidden>${Object.entries(PROBLEMS).map(([k, [l, d]]) => `<button data-problem="${k}" class="${k === st.problem ? "on" : ""}" title="${esc(d)}"><b>${esc(l)}</b>${k === "fir" ? ' <span class="muted">(default)</span>' : ""}<br><span class="muted small">${esc(d)}</span></button>`).join("")}</span></span>`; }).join("")
          + (gr.name === "Start" ? rb('data-ptoggle="editor" data-show="1"', visible("editor") && !st.layout.collapsed.includes("editor") && activeOf(stackOf("editor") || ["editor"]) === "editor", "▤", "JSON editor", "Show the design as JSON: edit it, analyze it, start from it") : ""))).join("")
        + grp("Recipe", rb('id="xl-undo"', false, "↶", "Up", "Go back one level; this branch stays in the recipe tree", st.steps.length ? "" : " disabled") + rb('id="xl-clear"', false, "⌂", "Start", "Back to the start design; every branch stays in the recipe tree", st.steps.length ? "" : " disabled"));
      const viewTab = grp("Graph", rb('data-gmode="sfg"', gm === "sfg", "↝", "SFG", bit(g) ? "Not at this level: an SFG needs linear nodes, and a full adder is not linear (its carry is a majority). The SFG of a multiplier is the graph of its rows: ↶ Up to the design before Full adders" : "Signal-flow graph (Parhi §1.4.2): gains on branches, z⁻¹ on delayed branches", dfgOnly ? " disabled" : "")
            + rb('data-gmode="block"', gm === "block", "▭", "Block diagram", bit(g) ? "Block diagram (Parhi Fig. 13.6): AND gates, full and half adders, D registers" : "Block diagram (Parhi §1.4.1): multipliers, adders and D registers", dfgOnly && !bit(g) ? " disabled" : "")
            + rb('data-gmode="dfg"', gm === "dfg", "◉", "DFG", "Data-flow graph (Parhi §1.4.3): operations only; branch points folded into the edges"))
        + grp("Layout", rb('data-glay="grid"', st.gv.lay === "grid" && bookOK, "▦", "Book grid", "Book-style layout on a snap grid (taps over accumulators, Fig. 1.22 and 3.18)", bookOK && gm !== "dfg" && !bit(g) ? "" : " disabled")
            + rb('data-glay="elk"', st.gv.lay === "elk" || !bookOK, "⌘", bookOK ? "Auto (ELK)" : "Reset layout", "Layered layout (Eclipse Layout Kernel) snapped to the grid", gm !== "dfg" && !bit(g) ? "" : " disabled"))
        + grp("Zoom", rb('id="xl-zin"', false, "＋", "In") + rb('id="xl-zout"', false, "－", "Out") + rb('id="xl-fit"', false, "⤢", "Fit", "Fit the whole graph"))
        + grp("Show", rb('id="xl-tcp"', st.gv.cp, "⚑", "Critical path", bit(g) ? "Longest path between registers, in XOR gate delays, in red" : "Longest zero-delay path at T_M = 2, T_A = 1 u.t., in red") + rb('id="xl-tdiff"', st.gv.diff !== false, "✚", "Changes", "Mark in green what the latest step added or changed (new nodes, new or moved delays, switches)") + rb('id="xl-tvals"', st.vals, "#", "Values", "Signal values at clock k on the graph (Simulation pane)")
          + (g.kind === "folded" ? rb('id="xl-tframe"', st.gv.frame !== false, "⬚", "Fold frame", "Dotted frame around the folded datapath in the block diagram (as Fig. 6.1(b), 6.4); off: as Fig. 6.12") : ""))
        + grp("Panes", Object.entries(PANES).map(([id, n]) => rb(`data-ptoggle="${id}"`, visible(id), "▣", n, `Show or close the ${n} pane`)).join("")
            + rb('id="xl-resetlay"', false, "⟲", "Reset", "Default pane layout"));
      const ribbon = `<div class="xl-rtabs">${[["transform", "Transform"], ["view", "View"], ...(init.src ? [["lean", "Lean 4 source"]] : [])].map(([k, l]) => `<button data-rtab="${k}" class="${st.rtab === k ? "on" : ""}">${l}</button>`).join("")}
          ${st.rtab === "lean" ? "" : `<span class="muted small">Panes: drag a pane by its tab to the left, right or bottom; drop it on the middle of another pane (or use ⧉) to make them tabs of one pane; ▾ collapses, ✕ closes (View › Panes reopens).</span>`}</div>
        ${st.rtab === "lean" ? "" : `<div class="xl-ribbon">${st.rtab === "view" ? viewTab : transformTab}</div>`}`;
      // ---- panes
      const T = TOOLS[st.tool];
      const simPane = `<div class="xl-simbar" style="margin-top:0">${bit(g) || rowLevel() ? MulPane.ab(st.mul) : `<b>Input</b> <select id="xl-in">${Object.entries(INPUTS).map(([k, [l]]) => `<option value="${k}"${k === st.inp ? " selected" : ""}>${l}</option>`).join("")}</select>`}
            <button id="xl-step" title="One clock">Step ▸</button><button id="xl-play" class="${st.playing ? "on" : ""}">${st.playing ? "Pause" : "Play"}</button><button id="xl-t0" title="Back to k = 0">⟲</button>
            <label><input id="xl-vals" type="checkbox"${st.vals ? " checked" : ""}> values on the graph</label><span class="muted">clock k = ${st.clk}</span></div>${simHtml}`;
      const pathIds = new Set([st.tree.id, ...pathOf(st.node).map((n) => n.id)]);
      const mtx = (v) => v && v.full_adders !== undefined ? `FA ${fmt(v.full_adders)} · HA ${fmt(v.half_adders)} · final ${fmt(v.final_adder_bits)} bits · R ${fmt(v.delays)} · CP ${fmt(v.critical_path)} · L ${fmt(v.parallelism)}` : v ? `${rowLevel() ? "rows" : "M"} ${fmt(v.multipliers)} · A ${fmt(v.adders)} · R ${fmt(v.delays)} · CP ${fmt(v.critical_path)} · L ${fmt(v.parallelism)} · T<sub>clk</sub>/L ${fmt(v.sample_period)}` : '<span class="muted">open it to compute</span>';
      const count = (n) => n.kids.reduce((a, k) => a + 1 + count(k), 0);
      const treeHtml = (n, d) => { const f = st.fold.has(n.id), cur = n === st.node;
        return `<div class="rt-row${cur ? " cur" : ""}${pathIds.has(n.id) ? " path" : ""}" style="padding-left:${4 + d * 18}px">
            ${n.kids.length ? `<a href="#" class="rt-fold" data-fold="${n.id}" title="${f ? "Unfold" : "Fold"}">${f ? "▸" : "▾"}</a>` : '<span class="rt-fold"></span>'}
            <a href="#" data-node="${n.id}" class="rt-lab" title="Show this design and continue from it">${esc(n.step ? opLabel(n.step) : n.label || "start design")}</a>
            ${!n.ok ? '<span class="bad small">no longer applies</span>' : ""}${f ? `<span class="muted small">(${count(n)} more)</span>` : ""}
            ${cur ? '<span class="badge">current</span>' : ""}${n.parent ? `<a href="#" class="rt-del" data-del="${n.id}" title="Delete this branch">✕</a>` : ""}
            <span class="rt-m small">${mtx(n.values)}</span></div>${f ? "" : n.kids.map((k) => treeHtml(k, d + 1)).join("")}`; };
      const recipePane = `<p class="muted small" style="margin-top:0">Every Apply adds a branch under the current design. Click any design to show it and continue from there, ↶ Up goes one level back, and no branch is lost; ✕ deletes one.</p>
        <div class="rtree">${treeHtml(st.tree, 0)}</div>
        <details style="margin-top:8px"><summary class="small">Checks, Lean theorems and metric changes along the current branch</summary>
        <table class="mtab" style="font-size:12.5px"><tr><th>#</th><th>step</th><th>checks</th><th>Lean</th>${RK.map(([, l]) => `<th>${l}</th>`).join("")}<th></th></tr>
          ${res.map((x, i) => `<tr${x === shown ? ' style="background:#eef5ff"' : ""}>
            <td>${i}</td><td>${x.step ? esc(opLabel(x.step)) : esc(x.label)}${x.step && !x.ok ? `<div class="bad small">${esc(x.r.error || (x.r.checks || []).filter((c) => !c.ok).map((c) => c.detail).join("; ") || "invalid")}</div>` : ""}<div class="muted small">${esc((x.r && x.r.relation) || "")}</div></td>
            <td class="small">${x.r ? (x.r.checks || []).map((c) => `<span title="${esc(c.detail)}">${c.ok ? "✓" : "✗"} ${esc(c.id)}</span>`).join("<br>") : ""}</td>
            <td><div class="fact"><code>${x.r ? (x.r.lean || []).map(esc).join(", ") : st.custom ? "" : st.problem === "iir" ? "DSP.SFG.iirSig_isSol" : st.problem === "dct" ? "DSP.DCT.direct_correct" : st.problem === "mult" ? "DSP.Mul.shiftAdd_correct" : "DSP.firDirectSFG_correct"}</code></div></td>
            ${vals(x.values)}<td>${x.graph ? `<a href="#" data-view="${i}">show</a>` : ""}</td></tr>
            ${i > 0 && x.values ? `<tr class="muted small"><td></td><td colspan="3" style="text-align:right">change</td>${delta(res[i - 1].values, x.values)}<td></td></tr>` : ""}`).join("")}
        </table></details>
        ${broken ? `<p class="bad">This branch stops at a step that no longer applies (for example after you changed N); go up or pick another branch.</p>` : ""}`;
      // lifetime charts of the folded design shown, or of the fold the Fold tool has checked (Parhi §6.3.1, DSP.Life)
      const lfg = g.kind === "folded" ? g : st.live && st.live.preview && st.live.preview.kind === "folded" ? st.live.preview : null;
      const ltVars = lfg && lfg.lifetimes ? Object.entries(lfg.lifetimes).map(([id, [tin, tout]]) => { const o = (lfg.ops || {})[id];
          const label = o ? (o.op === "mult" ? "×" + String(o.gain ?? "").replace(/^\((.*)\)$/, "$1") : id) : id;
          return { id, tin, tout, label, title: `${id}${o ? ` on ${o.unit}, slot ${o.order}` : " (input sample)"}: produced in cycle ${tin}, last used in cycle ${tout}; live in ${tout > tin ? `cycles ${tin + 1}…${tout}` : "no cycle (used at once)"}` }; })
          .sort((a, b) => a.tin - b.tin || a.tout - b.tout || a.id.localeCompare(b.id)) : null;
      const lifePane = !ltVars ? `<p class="muted small" style="margin-top:0">Lifetime charts show how long each intermediate value must be stored in a folded design, and so how many registers it needs (Parhi §6.3).
          Fold the design first: Transform › Fold, then Check (or Apply).</p>`
        : (() => { const D = lifetimeData(ltVars, lfg.N);
          return `<div class="row small" style="margin-top:0;gap:10px;flex-wrap:wrap">
            <label><input type="radio" name="xl-ltm" value="lin"${st.lt.circ ? "" : " checked"}> Linear chart</label>
            <label><input type="radio" name="xl-ltm" value="circ"${st.lt.circ ? " checked" : ""}> Circular chart</label>
            ${st.lt.circ ? "" : `<label title="Add the variables of later iterations, k·N cycles later (Fig. 6.7(c), 6.8)"><input type="checkbox" id="xl-ltper"${st.lt.per ? " checked" : ""}> all iterations (period N = ${lfg.N})</label>`}</div>
            <p class="small" style="margin:4px 0">${g.kind === "folded" ? "" : '<span class="badge partial">preview of the checked fold</span> '}
              Minimum registers = most values alive at once = <b>${D.max}</b> (circular chart maximum, <code>Fold.maxLive</code>; a lower bound for any allocation and reached, <code>Life.min_registers_at</code>);
              the folded drawing uses ${lfg.unit_registers} (one chain per unit). Hover a variable to find it in the graph.</p>
            <div class="lt-host" style="overflow:auto;max-height:520px">${st.lt.circ ? lifetimeCircularSVG(ltVars, lfg.N) : lifetimeLinearSVG(ltVars, lfg.N, st.lt.per)}</div>
            <p class="muted small">○ produced (not stored in that cycle) · ● last use (stored through it) · a value is live from the cycle after it is produced up to its last use (p. 158 [174]).
              ${st.lt.circ ? "Partition j collects cycles j, j + N, j + 2N, … of every lifetime (Fig. 6.9); the number in brackets is how many values are live there." : st.lt.per ? "Below each dashed line the next iteration starts; a + b = this iteration + later ones (Fig. 6.7(c))." : "One iteration only (Fig. 6.7(a)); tick “all iterations” to see the overlap that decides the register count."}</p>`; })();
      // dependence graph pane (app/static/dg.js)
      const dgCtx = { N: st.h.length, graph: () => g, post, tm: +st.tech.tm, ta: +st.tech.ta, render };
      // transfer matrix pane (app/static/matrix.js): a folded design is shown by the graph it was folded from
      const mxi = res.indexOf(shown), mxg = [...res.slice(0, mxi + 1)].reverse().find((x) => x.graph && x.graph.kind !== "folded") || res[0];
      const mxk = res.findLastIndex((x, i) => i <= mxi && i > 0 && x.graph && x.step && x.step.op === "archmap" && x.step.params.rule === "three_mult");
      const mxCtx = { graph: mxg.graph, start: g0, label: mxg.step ? opLabel(mxg.step) : mxg.label, startLabel: res[0].label, folded: g.kind === "folded", onCanvas: mxg.graph === g,
        problem: st.problem, N: st.problem === "dct" ? st.dct.N : null, inverse: st.problem === "dct" && st.dct.inverse, post,
        block: mxk > 0 ? { before: res[mxk - 1].graph, after: res[mxk].graph, ids: x3(res[mxk].step), onCanvas: res[mxk].graph === g } : null };
      const body = { matrix: bit(g) ? MulPane.totals(st, g, g0, fmt) : window.MXPane ? MXPane.html(st) : "", dg: dots ? MulPane.dots(st, dots, { esc }) : window.DGPane ? DGPane.html(st, dgCtx) : "", tool: sidePane(), metrics: metricsPane(st.gaRes || st.mcache.get(g), base.values, st.gaRes ? "the edited JSON" : shownLabel), tech: techPane(), editor: editorPane(), sim: simPane, life: lifePane, recipe: recipePane };
      const title = { ...PANES, ...(bit(g) ? { matrix: "Weighted totals" } : {}), ...(dots ? { dg: "Dependence graph (dots)" } : {}), tool: `${T.ic} ${T.name}` };
      const stackHtml = (k) => { const vis = k.filter(visible), id = activeOf(k), c = st.layout.collapsed.includes(id);
        const others = Object.keys(PANES).filter((x) => visible(x) && !k.includes(x));
        const tabMenu = (others.length || vis.length > 1) ? `<select data-tabwith title="Show this pane as a tab of another pane, or take it out of its tab group">
            <option value="" disabled selected hidden>⧉</option>${others.length ? `<optgroup label="Add as a tab to">${others.map((x) => `<option value="${x}">${esc(title[x])}</option>`).join("")}</optgroup>` : ""}
            ${vis.length > 1 ? `<option value="-">Take “${esc(title[id])}” out of the tabs</option>` : ""}</select>` : "";
        return `<section class="wb-pane${c ? " collapsed" : ""}${vis.length > 1 ? " stacked" : ""}" data-pane="${id}"><header draggable="true" title="Drag a tab onto another pane: its middle adds it as a tab, its top or bottom edge places it above or below">
          <span class="wb-tabs">${vis.map((x) => `<span class="wb-tab${x === id ? " on" : ""}${vis.length > 1 ? "" : " solo"}" data-tabpane="${x}" draggable="true"><span class="grip">⠿</span>${esc(title[x])}</span>`).join("")}</span><span class="wb-acts">${tabMenu}
          <button data-dock="left" title="Dock left">◧</button><button data-dock="bottom" title="Dock at the bottom">⬓</button><button data-dock="right" title="Dock right">◨</button>
          <button data-col title="${c ? "Expand" : "Collapse"}">${c ? "▸" : "▾"}</button><button data-hide title="Close (reopen in View › Panes)">✕</button></span></header><div class="wb-pbody">${body[id]}</div></section>`; };
      const zone = (z) => { const ks = st.layout[z].filter((k) => k.some(visible)); return `<div class="wb-zone wb-${z}${ks.length ? "" : " empty"}" data-zone="${z}">${ks.map(stackHtml).join("")}</div>`; };
      host.innerHTML = ribbon + `<div class="wb">${zone("left")}
          <div class="wb-center"><div class="wb-canvas-h"><b>${esc(shownLabel)}</b>${shown !== res[res.length - 1] ? ` <span class="badge partial">step ${st.view} of ${res.length - 1}</span> <a href="#" id="xl-latest">show the latest</a>` : ""}
            <span class="muted small">drag the background to pan, wheel to zoom${bit(g) ? ", point at an adder or a wire to follow it" : st.gv.mode !== "dfg" ? ", drag nodes to move them" : ""}</span></div><div id="xl-gv"></div></div>
          ${zone("right")}${zone("bottom")}</div>`;
      if (init.src) init.src.style.display = st.rtab === "lean" ? "" : "none";
      if (st.rtab === "lean") { host.querySelector(".wb").style.display = "none"; host.querySelectorAll("[data-rtab]").forEach((b) => (b.onclick = () => { st.rtab = b.dataset.rtab; render(); })); return; }
      // ---- wiring
      const q = (s) => host.querySelector(s), on = (s, ev, f) => { const e = q(s); if (e) e[ev] = f; };
      const stopPlay = () => { if (st.playing) { clearInterval(st.playing); st.playing = null; } };
      host.querySelectorAll("[data-tool]").forEach((b) => (b.onclick = () => { st.tool = b.dataset.tool; st.live = null; st.cut.clear(); st.r = {}; st.split.clear(); popup(null); showPane("tool"); render(); }));
      host.querySelectorAll("[data-rtab]").forEach((b) => (b.onclick = () => { st.rtab = b.dataset.rtab; render(); }));
      const gvRedraw = () => { const w0 = q("#xl-gv"); return w0 && w0._gvRedraw ? w0._gvRedraw() : render(); };
      host.querySelectorAll("[data-gmode]").forEach((b) => (b.onclick = () => { st.gv.mode = b.dataset.gmode; render(); }));
      host.querySelectorAll("[data-glay]").forEach((b) => (b.onclick = () => { st.gv.lay = b.dataset.glay; const w0 = q("#xl-gv"); if (w0 && w0._gv) { w0._gv.pos = {}; w0._gv.view = {}; } render(); }));
      on("#xl-zin", "onclick", () => { const s0 = q("#xl-gv svg"); if (s0 && s0._zoom) s0._zoom(1 / 1.3); });
      on("#xl-zout", "onclick", () => { const s0 = q("#xl-gv svg"); if (s0 && s0._zoom) s0._zoom(1.3); });
      on("#xl-fit", "onclick", () => { const w0 = q("#xl-gv"); if (w0 && w0._gv) w0._gv.view = {}; gvRedraw(); });
      on("#xl-tcp", "onclick", () => { st.gv.cp = !st.gv.cp; render(); });
      on("#xl-tdiff", "onclick", () => { st.gv.diff = st.gv.diff === false; render(); });
      on("#xl-tvals", "onclick", () => { st.vals = !st.vals; render(); });
      on("#xl-resetlay", "onclick", () => { st.layout = JSON.parse(JSON.stringify(DEF_LAYOUT)); saveLayout(); render(); });
      on("#xl-mback", "onclick", (e) => { e.preventDefault(); st.gaRes = null; render(); });
      host.querySelectorAll("[data-ptoggle]").forEach((b) => (b.onclick = async () => { const id = b.dataset.ptoggle;
        if (b.dataset.show || !visible(id)) showPane(id); else { st.layout.hidden.push(id); saveLayout(); }
        await render(); const p0 = q(`.wb-pane[data-pane="${id}"]`); if (p0 && b.dataset.show) { p0.scrollIntoView({ block: "nearest" }); const t0 = p0.querySelector("textarea"); if (t0) t0.focus(); } }));
      // pane title bars: dock buttons, collapse, close, tab menu, drag and drop onto a pane (as a tab, above or below) or a zone
      const clearMarks = () => host.querySelectorAll(".over, .drop-tab, .drop-before, .drop-after, .ins-before, .ins-after")
        .forEach((x) => x.classList.remove("over", "drop-tab", "drop-before", "drop-after", "ins-before", "ins-after"));
      const endDrag = () => { const wb = q(".wb"); if (wb) wb.classList.remove("dragging"); clearMarks(); st.dragId = null; };
      // where a drop over pane p0 goes: a tab of its stack (title bar, or the middle of the pane) or its own pane before / after it
      const dropSpot = (p0, e) => {
        const tab = e.target.closest && e.target.closest(".wb-tab");
        if (tab) { const r = tab.getBoundingClientRect(), right = e.clientX > r.left + r.width / 2;
          const nx = right ? tab.nextElementSibling : tab;
          return { kind: "tab", tab, right, to: { join: p0.dataset.pane, tabBefore: nx ? nx.dataset.tabpane : null } }; }
        if (e.target.closest && e.target.closest("header")) return { kind: "tab", to: { join: p0.dataset.pane } };
        const r = p0.getBoundingClientRect(), horiz = p0.parentElement.dataset.zone === "bottom";
        const f = horiz ? (e.clientX - r.left) / r.width : (e.clientY - r.top) / r.height, edge = horiz ? 0.25 : Math.min(0.3, 60 / r.height);
        if (f < edge) return { kind: "before", to: { near: p0.dataset.pane } };
        if (f > 1 - edge) return { kind: "after", to: { near: p0.dataset.pane, after: true } };
        return { kind: "tab", to: { join: p0.dataset.pane } }; };
      const startDrag = (e, tid) => { e.stopPropagation(); st.dragId = tid; e.dataTransfer.setData("text/plain", tid); e.dataTransfer.effectAllowed = "move";
        setTimeout(() => { const wb = q(".wb"); if (wb) wb.classList.add("dragging"); }, 0); };
      host.querySelectorAll(".wb-pane").forEach((p0) => { const id = p0.dataset.pane;
        p0.querySelectorAll("[data-dock]").forEach((b) => (b.onclick = () => { movePane(id, { zone: b.dataset.dock }); render(); }));
        p0.querySelector("[data-col]").onclick = () => { const c = st.layout.collapsed; st.layout.collapsed = c.includes(id) ? c.filter((x) => x !== id) : [...c, id]; saveLayout(); render(); };
        p0.querySelector("[data-hide]").onclick = () => { st.layout.hidden.push(id); saveLayout(); render(); };
        const tw0 = p0.querySelector("[data-tabwith]");
        if (tw0) { tw0.onmousedown = tw0.ondragstart = (e) => e.stopPropagation();
          tw0.onchange = () => { const v = tw0.value; if (!v) return;
            if (v === "-") movePane(id, { near: id, after: true }); else movePane(id, { join: v }); render(); }; }
        p0.querySelectorAll("[data-tabpane]").forEach((t) => { const tid = t.dataset.tabpane;
          t.onclick = () => { if (tid !== id) { activate(tid); saveLayout(); render(); } };
          t.ondragstart = (e) => startDrag(e, tid);
          t.ondragend = endDrag; });
        const hd = p0.querySelector("header");
        hd.ondragstart = (e) => startDrag(e, id); hd.ondragend = endDrag;
        p0.ondragover = (e) => { e.preventDefault(); e.stopPropagation(); const sp = dropSpot(p0, e);
          clearMarks(); p0.classList.add("drop-" + sp.kind); if (sp.tab) sp.tab.classList.add(sp.right ? "ins-after" : "ins-before"); };
        p0.ondragleave = (e) => { if (!p0.contains(e.relatedTarget)) clearMarks(); };
        p0.ondrop = (e) => { e.preventDefault(); e.stopPropagation(); const sp = dropSpot(p0, e); endDrag();
          const did = e.dataTransfer.getData("text/plain"); if (!PANES[did]) return; movePane(did, sp.to); render(); }; });
      host.querySelectorAll(".wb-zone").forEach((z) => {
        z.ondragover = (e) => { e.preventDefault(); clearMarks(); z.classList.add("over"); };
        z.ondragleave = (e) => { if (!z.contains(e.relatedTarget)) z.classList.remove("over"); };
        z.ondrop = (e) => { e.preventDefault(); endDrag(); const id = e.dataTransfer.getData("text/plain"); if (!PANES[id]) return;
          const horiz = z.dataset.zone === "bottom"; let near = null;
          for (const p0 of z.querySelectorAll(".wb-pane")) { const r0 = p0.getBoundingClientRect();
            if (horiz ? e.clientY < r0.bottom && e.clientX < r0.left + r0.width / 2 : e.clientY < r0.top + r0.height / 2) { near = p0.dataset.pane; break; } }
          movePane(id, near ? { near } : { zone: z.dataset.zone }); render(); }; });
      if (window.DGPane && !dots) DGPane.wire(host, st, dgCtx);
      if (window.MXPane && !bit(g)) MXPane.wire(host, st, mxCtx);
      if (cur.mult) MulPane.wire(host, st, { ...mulCtx(), step: addStep });
      on("#xl-undo", "onclick", () => { if (st.node.parent) goTo(st.node.parent); });
      on("#xl-clear", "onclick", () => goTo(st.tree));
      host.querySelectorAll("[data-node]").forEach((a) => (a.onclick = (e) => { e.preventDefault(); const n = findNode(+a.dataset.node); if (n) { st.clk = 0; goTo(n); } }));
      host.querySelectorAll("[data-fold]").forEach((a) => (a.onclick = (e) => { e.preventDefault(); const id = +a.dataset.fold; st.fold.has(id) ? st.fold.delete(id) : st.fold.add(id); render(); }));
      host.querySelectorAll("[data-del]").forEach((a) => (a.onclick = (e) => { e.preventDefault(); const n = findNode(+a.dataset.del); if (!n || !n.parent) return;
        n.parent.kids = n.parent.kids.filter((k) => k !== n);
        for (let x = st.node; x; x = x.parent) if (x === n) return goTo(n.parent);
        render(); }));
      on("#xl-latest", "onclick", (e) => { e.preventDefault(); st.view = -1; render(); });
      on("#xl-check", "onclick", async () => { await check(); await render(); popup(st.live); });
      on("#xl-apply", "onclick", () => { popup(null); const T = TOOLS[st.tool]; if (T.op === "fold") st.gv.mode = "block"; return addStep({ op: T.op, params: paramsOf(st.tool), ...(T.op === "split" ? { share: st.m1 } : {}) }); });
      on("#xl-lam", "onchange", (e) => { st.la.method = e.target.value; if (e.target.value !== "clustered" && ![2, 4, 8, 16].includes(st.la.M)) st.la.M = 4; if (e.target.value === "clustered" && st.la.M > 8) st.la.M = 8; st.live = null; popup(null); render(); });
      on("#xl-laM", "onchange", (e) => { st.la.M = +e.target.value; st.live = null; popup(null); render(); });
      on("#xl-fcm", "onchange", (e) => { st.fc.method = e.target.value; if (e.target.value === "iterated" && ![4, 6, 8].includes(+st.fc.L)) st.fc.L = 4; if (!["iterated", "cyclic"].includes(e.target.value) && +st.fc.L > 4) st.fc.L = 2; st.live = null; popup(null); render(); });
      on("#xl-fcL", "onchange", (e) => { st.fc.L = +e.target.value; st.live = null; popup(null); render(); });
      on("#xl-fci", "onchange", (e) => { st.fc.instance = e.target.value; st.live = null; popup(null); render(); });
      on("#xl-fcpts", "onchange", (e) => { st.fc.points = e.target.value; st.live = null; popup(null); render(); });
      on("#xl-fcmod", "onchange", (e) => { st.fc.moduli = e.target.value; st.live = null; popup(null); render(); });
      on("#xl-syd", "onchange", (e) => { st.sy.design = e.target.value; st.live = null; popup(null); render(); });
      host.querySelectorAll(".xl-syv").forEach((el) => (el.onchange = () => { st.sy[el.dataset.k] = el.value; st.live = null; popup(null); render(); }));
      on("#xl-mmd", "ontoggle", (e) => { st.mm.open = e.target.open; });
      on("#xl-dld", "ontoggle", (e) => { st.dl.open = e.target.open; });
      on("#xl-mms", "onchange", (e) => { st.mm.solution = e.target.value; st.mm.res = null; render(); });
      ["R", "C", "K"].forEach((k) => on("#xl-mm" + k, "onchange", (e) => { st.mm[k] = Math.max(1, Math.min(8, +e.target.value || 1)); st.mm.res = null; render(); }));
      on("#xl-mmrun", "onclick", async () => { const m = st.mm; m.res = await post("/api/systolic/matmul", { solution: m.solution, R: m.R, C: m.C, K: m.K }); render(); });
      on("#xl-dlrun", "onclick", async () => { const d = st.dl; d.s1 = +q("#xl-dls1").value; d.s2 = +q("#xl-dls2").value; d.N1 = +q("#xl-dlN").value || 4;
        d.res = await post("/api/systolic/delays", { s: [d.s1, d.s2], N1: d.N1 }); render(); });
      on("#xl-clearsel", "onclick", () => { st.cut.clear(); st.split.clear(); st.r = {}; st.live = null; render(); });
      host.querySelectorAll('input[name="xl-gpos"]').forEach((el) => (el.onchange = () => { st.gpos = el.value; st.live = null; render(); }));
      on("#xl-tframe", "onclick", () => { st.gv.frame = st.gv.frame === false; render(); });
      host.querySelectorAll('input[name="xl-ltm"]').forEach((el) => (el.onchange = () => { st.lt.circ = el.value === "circ"; render(); }));
      on("#xl-ltper", "onchange", (e) => { st.lt.per = e.target.checked; render(); });
      // cross-highlighting: a variable in the lifetime chart ↔ its operation in the graph (and any other view listening on
      // the document event "dspkb:highlight", e.g. the dependence graph): keys are node ids, "×(a→b)" multipliers, "e:a>b" edges, units
      const ltKeys = (v) => { const o = lfg && lfg.ops && lfg.ops[v], m = /^×\((.+)→(.+?)\)/.exec(v), k = [v];
        if (o) k.push(o.unit); if (m) k.push(m[1], "e:" + m[1] + ">" + m[2]); if (lfg && !o) { k.push("input"); } return k; };
      const applyHl = (keys) => { const K = new Set(keys && keys.length ? keys : (st.mx && st.mx.keys) || []);
        host.querySelectorAll("#xl-gv [data-hl]").forEach((el) => el.classList.toggle("hl", K.has(el.dataset.hl)));
        host.querySelectorAll(".lt-var[data-var]").forEach((el) => el.classList.toggle("hl", K.has(el.dataset.var))); };
      const hl = (keys) => { applyHl(keys); document.dispatchEvent(new CustomEvent("dspkb:highlight", { detail: { source: "explorer", keys: keys || [] } })); };
      host.querySelectorAll(".lt-var[data-var]").forEach((el) => { el.onmouseenter = () => hl(ltKeys(el.dataset.var)); el.onmouseleave = () => hl([]); });
      const gvw = q("#xl-gv");
      if (gvw) { gvw.onmouseover = (e) => { const t = e.target.closest && e.target.closest("[data-hl]"); if (!t) return;
          const k = t.dataset.hl, vs = ltVars ? ltVars.filter((v) => ltKeys(v.id).includes(k)).map((v) => v.id) : [];
          hl([k, ...vs.flatMap(ltKeys)]); };
        gvw.onmouseleave = () => hl([]); }
      if (!host._hlBound) { host._hlBound = true;
        document.addEventListener("dspkb:highlight", (e) => { if (e.detail && e.detail.source !== "explorer" && document.body.contains(host)) host._applyHl(e.detail.keys); }); }
      host._applyHl = applyHl;
      on("#xl-FN", "onchange", (e) => { st.FN = +e.target.value || 2; st.fsets = null; st.live = null; render(); });
      on("#xl-fpip", "onchange", (e) => { st.fpip = e.target.checked; st.live = null; render(); });
      on("#xl-fauto", "onclick", () => { st.fsets = null; st.live = null; render(); });
      host.querySelectorAll(".xl-fu, .xl-fo").forEach((el) => (el.onchange = () => {
        if (!st.fsets) { const fg = st.live && st.live.preview; if (!fg || !fg.ops) return; st.fsets = Object.fromEntries(Object.entries(fg.ops).map(([v, o]) => [v, [o.unit, o.order]])); }
        const v = el.dataset.v; st.fsets[v] = el.classList.contains("xl-fu") ? [el.value, st.fsets[v][1]] : [st.fsets[v][0], +el.value];
        st.live = null; render(); }));
      on("#xl-m1", "onchange", (e) => { st.m1 = +e.target.value || 0.5; st.live = null; render(); });
      on("#xl-allm", "onclick", (e) => { e.preventDefault(); st.split = new Set(cur.edges.filter((x) => !x.stage && (x.multiplier === true || (x.multiplier !== false && !(x.gain === 1 || x.gain === "1" || x.gain === undefined)))).map((x) => x.from + ">" + x.to)); st.live = null; render(); });
      on("#xl-tocut", "onclick", () => { st.tool = "pipeline"; st.live = null; popup(null); st.cut = new Set(cur.edges.filter((x) => x.stage === 1 && !x.delay).map((x) => x.from + ">" + x.to)); render(); });
      on("#xl-k", "onchange", (e) => { st.k = Math.max(1, +e.target.value || 1); st.live = null; render(); });
      on("#xl-par", "onchange", (e) => { if (st.tool === "unfold") st.J = +e.target.value; else if (st.tool === "parallel") st.L = +e.target.value; else st.F = e.target.value; st.live = null; render(); });
      const techChanged = () => { saveTech(); st.mcache = new Map(); st.results = null; st.cmp = null; st.spec = null; st.nb = null; st.live = null; clearValues(); render(); };
      host.querySelectorAll("[data-tech]").forEach((el) => (el.onchange = () => { const k = el.dataset.tech;
        st.tech[k] = el.type === "checkbox" ? el.checked : el.tagName === "SELECT" ? el.value : el.value === "" ? (DEF_TECH[k] ?? null) : +el.value;
        if (["tm", "ta", "ns", "W"].includes(k) && !(st.tech[k] > 0)) st.tech[k] = DEF_TECH[k];
        if (k === "vt" || k === "v0") { if (!(+st.tech.v0 > +st.tech.vt)) { st.tech.v0 = DEF_TECH.v0; st.tech.vt = DEF_TECH.vt; } }
        techChanged(); }));
      on("#xl-techreset", "onclick", () => { st.tech = { ...DEF_TECH }; techChanged(); });
      ["#xl-totech", "#xl-totech2"].forEach((s) => on(s, "onclick", (e) => { e.preventDefault(); showPane("tech"); render(); }));
      on("#xl-explore", "onclick", async () => { q("#xl-explore").textContent = "Trying every transformation…"; st.nb = await post("/api/rules/neighbours", { graph: cur, t_mult: +st.tech.tm, t_add: +st.tech.ta }); render(); });
      host.querySelectorAll("[data-view]").forEach((a) => (a.onclick = (e) => { e.preventDefault(); st.view = +a.dataset.view; st.clk = 0; st.gaText = null; st.gaRes = null; render(); }));
      host.querySelectorAll("[data-nb]").forEach((b) => (b.onclick = () => { const c = st.nb.candidates[+b.dataset.nb]; addStep({ op: c.op, params: c.params, label: c.label }); }));
      host.querySelectorAll("[data-nbv]").forEach((a) => (a.onclick = (e) => { e.preventDefault(); const c = st.nb.candidates[+a.dataset.nbv]; drawIt(c.graph, `preview: ${c.label} (not applied; Apply adds it)`); }));
      on("#xl-N", "onchange", (e) => { const n = Math.max(1, Math.min(32, +e.target.value || 1)); const h = st.h.slice(0, n); while (h.length < n) h.push(1); st.h = h; clearValues(); reset(); render(); });
      host.querySelectorAll("[data-form]").forEach((b) => (b.onclick = () => { st.form = b.dataset.form; clearValues(); reset(); render(); }));
      host.querySelectorAll(".xl-h").forEach((el) => (el.onchange = () => { st.h[+el.dataset.i] = +el.value || 0; render(); }));
      on("#xl-htxt", "onchange", (e) => { const v = e.target.value.split(/[\s,]+/).filter(Boolean).map(Number); st.h = st.h.map((_, i) => (Number.isFinite(v[i]) ? v[i] : 0)); render(); });
      on("#xl-fir", "onclick", () => { st.custom = null; newTree(); reset(); render(); });
      on("#xl-dctN", "onchange", (e) => { st.dct = { ...st.dct, N: +e.target.value }; clearValues(); reset(); render(); });
      host.querySelectorAll("[data-dctinv]").forEach((b) => (b.onclick = () => { st.dct = { ...st.dct, inverse: b.dataset.dctinv === "1" }; clearValues(); reset(); render(); }));
      const amSet = (f) => { f(); st.live = null; popup(null); render(); };
      host.querySelectorAll('input[name="xl-amr"]').forEach((el) => (el.onchange = () => amSet(() => { st.am.rule = el.value; })));
      host.querySelectorAll('input[name="xl-ams"]').forEach((el) => (el.onchange = () => amSet(() => { st.am.rule = "structure"; st.am.structure = el.value; })));
      on("#xl-amall", "onchange", (e) => amSet(() => { st.am.rule = "three_mult"; st.am.blocks = new Set(e.target.checked ? st.amPrev.res.blocks.map((b) => b.id) : []); }));
      host.querySelectorAll(".xl-amb").forEach((el) => (el.onchange = () => amSet(() => { st.am.rule = "three_mult"; el.checked ? st.am.blocks.add(el.value) : st.am.blocks.delete(el.value); })));
      host.querySelectorAll(".xl-amrow").forEach((el) => { const K = el.dataset.keys.split(" "); el.onmouseenter = () => hl([...K, ...[0, 1].flatMap((i) => [2, 3].map((j) => `×(${K[i]}→${K[j]})`))]); el.onmouseleave = () => hl([]); });
      on("#xl-ft", "onchange", (e) => { st.ft = e.target.checked; st.live = null; popup(null); render(); });
      on("#xl-subd", "ontoggle", (e) => { st.subOpen = e.target.open; });
      on("#xl-P", "onchange", (e) => { const P = Math.max(1, Math.min(8, +e.target.value || 1)), I = st.iir;
        const b = I.b.slice(0, P + 1), a = I.a.slice(0, P + 1); while (b.length < P + 1) b.push(1); while (a.length < P + 1) a.push(0);
        st.iir = { b, a }; clearValues(); reset(); render(); });
      host.querySelectorAll(".xl-ic").forEach((el) => (el.onchange = () => { st.iir[el.dataset.c][+el.dataset.i] = +el.value || 0; render(); }));
      // design-problem menu (▾ at the right of the ribbon tabs)
      on("#xl-prob", "onclick", (e) => { e.stopPropagation(); const m = q("#xl-probmenu"); m.hidden = !m.hidden;
        if (!m.hidden) setTimeout(() => document.addEventListener("click", function off() { m.hidden = true; document.removeEventListener("click", off); }), 0); });
      on("#xl-prob", "onkeydown", (e) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); q("#xl-prob").click(); } });
      host.querySelectorAll("[data-problem]").forEach((b) => (b.onclick = () => setProblem(b.dataset.problem)));
      on("#xl-json", "oninput", (e) => { st.gaText = e.target.value; });
      on("#xl-revert", "onclick", () => { st.gaText = null; st.gaRes = null; render(); });
      const parsed = () => { try { return JSON.parse(q("#xl-json").value); } catch (err) { st.gaRes = { error: "JSON: " + err.message }; return null; } };
      on("#xl-analyze", "onclick", async () => { const gr = parsed(); if (gr) { st.gaRes = await post("/api/graph/analyze", { graph: gr, params: TP() }); showPane("metrics"); } render(); });
      on("#xl-usestart", "onclick", async () => { const gr = parsed(); if (!gr) return render();
        const r = await post("/api/graph/analyze", { graph: gr, params: TP() }); if (r.error) { st.gaRes = r; return render(); }
        const taps = (gr.edges || []).map((e) => String(e.gain ?? "")).join(" ").match(/h(\d+)/g) || [];
        const need = taps.length ? 1 + Math.max(...taps.map((t) => +t.slice(1))) : 0; while (st.h.length < need) st.h.push(1);
        st.custom = gr; newTree(); reset(); st.tool = "design"; render(); });
      on("#xl-in", "onchange", (e) => { st.inp = e.target.value; st.clk = 0; render(); });
      on("#xl-step", "onclick", () => { stopPlay(); st.clk++; st.clocked = true; render(); });
      on("#xl-t0", "onclick", () => { stopPlay(); st.clk = 0; st.clocked = true; render(); });
      on("#xl-vals", "onchange", (e) => { st.vals = e.target.checked; render(); });
      on("#xl-play", "onclick", () => { if (st.playing) { stopPlay(); render(); return; }
        st.clocked = true; st.playing = setInterval(() => { if (!document.body.contains(host)) return stopPlay(); st.clk = (st.clk + 1) % 24; render(); }, 1100); render(); });
      const editing = (st.tool === "pipeline" || st.tool === "retime" || st.tool === "finegrain") && g === cur;
      const val = st.vals && sim && sim.val ? { val: (id) => (sim.val[id] ? sim.val[id][st.clk] : undefined), reg: (e) => (sim.val[e.from] && st.clk - e.delay >= 0 ? sim.val[e.from][st.clk - e.delay] : 0) } : {};
      // a multiplier in full adders: kit = CellKit (DFG or block diagram, main view) or DotKit (dots, Dependence graph pane), with the same values and marks
      const drawBits = (kit, w, gr, note0, o = {}) => { if (!w) return; let note = note0; const k0 = res.indexOf(shown), prevG = gr === g && k0 > 0 ? res[k0 - 1].graph : null, main = kit === CellKit, old = main ? w._gv : st.dv;
        const gv = old && old.graph === gr ? old : { graph: gr, view: {}, pos: {} }; if (main) w._gv = gv; else st.dv = gv;
        const run = !st.clocked && gr.edges.some((e) => e.delay) ? MulPane.follow(st, gr) : gr === g ? sim : MulPane.sim(st, gr);
        if (run.note && st.vals) note = [note, run.note].filter(Boolean).join(" ");
        if (main) w._gvRedraw = () => drawBits(kit, w, gr, note0, o);
        kit.draw(w, gr, { note, mode: st.gv.mode === "block" ? "block" : "dfg", panZoom: svgPanZoom, view: gv.view, prev: st.gv.diff !== false ? prevG : null, cp: st.gv.cp ? GraphMetrics.analyze(gr).details.critical_path_nodes : null,
          ...(st.vals ? { val: (k) => run.R.val(k, run.k), out: (id, c) => run.R.out(id, c, run.k) } : {}),
          pick: st.tool === "rewire" && gr === cur && st.mul.act !== "remove" && !cur.edges.some((e) => e.delay) ? { sel: st.mul.sel, on: (k) => { MulPane.pick(st, k); st.live = null; popup(null); keepView(); render(); } } : null, ...o, ...(o.cp === false ? { cp: null } : {}) }); };
      const drawIt = st.drawIt = (gr, note, o) => { const w = q("#xl-gv"); if (bit(gr)) { drawBits(CellKit, w, gr, note, o); drawBits(DotKit, q("#xl-dots"), gr, "", o); return; }
        const k0 = res.indexOf(shown), prevG = gr === g && k0 > 0 ? res[k0 - 1].graph : null;
        return graphView(w, gr, { tp: TP(), ctl: st.gv, base: prevG, prev: st.gv.diff !== false ? prevG : null, extra: gr === g ? val : {}, note, pick: editing && gr === cur ? (st.tool === "finegrain"
          ? { selEdges: st.split, onEdge: (e) => { const k = e.from + ">" + e.to;
              if (!e.multiplier && (e.gain === 1 || e.gain === "1" || e.gain === undefined) || e.stage) { popup({ valid: false, checks: [{ id: "multipliers", ok: false, detail: `${e.from} → ${e.to}` }] }); return; }
              st.split.has(k) ? st.split.delete(k) : st.split.add(k); st.live = null; popup(null); keepView(); render(); } }
          : st.tool === "pipeline"
          ? { selEdges: st.cut, onEdge: (e) => { const k = e.from + ">" + e.to; st.cut.has(k) ? st.cut.delete(k) : st.cut.add(k); st.live = null; popup(null); keepView(); render(); } }
          : { nodeTag: (id) => (st.r[id] ? `r = ${st.r[id] > 0 ? "+" : ""}${st.r[id]}` : ""), onNode: (id) => { const v = st.r[id] || 0, nv = v === 0 ? 1 : v === 1 ? -1 : 0; if (nv) st.r[id] = nv; else delete st.r[id]; st.live = null; popup(null); keepView(); render(); } }) : null }); };
      const keepView = () => { const w = q("#xl-gv"); if (w && w._gv) host._gvKeep = w._gv; };
      // ready-made options: fetched after the pane is drawn, so a large design never blocks the tool
      const fillOpts = () => {
        const el = q("#xl-opts"); if (!el) return;
        el.innerHTML = optHtml();
        const d = el.querySelector(".xl-optd"); if (d) d.ontoggle = (e) => { if (e.target === d) st.optOpen = d.open; };
        el.querySelectorAll(".xl-opt").forEach((r) => (r.onclick = () => { st.opt = +r.dataset.i; st.olive = null; fillOpts(); }));
        on("#xl-ocheck", "onclick", async () => { const steps = st.mv.list[st.opt].steps; st.olive = await post("/api/moves/apply", { graph: cur, steps, t_mult: +st.tech.tm, t_add: +st.tech.ta }); if (st.olive.steps) fillOpts(); });
        on("#xl-oapply", "onclick", () => { popup(null); addSteps(st.mv.list[st.opt].steps); });
        on("#xl-oview", "onclick", (e) => { e.preventDefault(); drawIt(st.olive.graph, `preview: ${st.mv.list[st.opt].label} (not applied; Apply adds it)`); });
        if (wire) wire(el);
      };
      if (hasMoves()) {
        const tl = st.tool, key = [tl, st.tech.tm, st.tech.ta, JSON.stringify(iirValues())].join("|");
        if (!st.mv || st.mv.g !== cur || st.mv.key !== key) {
          const mv = st.mv = { g: cur, key }; st.opt = null; st.olive = null;
          Promise.all(MOVES[tl].map((id) => post("/api/moves", { graph: cur, transformation: id, t_mult: +st.tech.tm, t_add: +st.tech.ta, ...(tl === "lookahead" ? iirValues() : {}) }))).then((rs) => {
            mv.list = rs.flatMap((r) => r.moves || []); mv.before = (rs.find((r) => r.before) || {}).before; mv.error = (rs.find((r) => r.error) || {}).error;
            if (st.mv === mv && st.tool === tl) fillOpts(); });
        }
        fillOpts();
      }
      const w = q("#xl-gv"); if (host._gvKeep) { w._gv = host._gvKeep; host._gvKeep = null; } else if (host._gvLast && host._gvLast.graph === g) w._gv = host._gvLast;
      const conv = bit(g) && MulPane.playing(st, g);
      if (conv) MulPane.showConv(st, mulCtx(), conv); else await drawIt(g, "");
      if (dots && !bit(g)) drawBits(DotKit, q("#xl-dots"), dots.graph, "");
      host._gvLast = w._gv; host._applyHl([]);
      if (wire) wire(host);
    }
    function nbTable() {
      const nb = st.nb; if (nb.error) return `<p class="bad">${esc(nb.error)}</p>`;
      const ok = nb.candidates.map((c, i) => ({ c, i })).filter(({ c }) => c.valid && c.after);
      const bits = bit(st.cur), same = ({ c }) => isBits(c.after) === bits, cost = (v) => bits ? v.full_adders + v.half_adders + v.final_adder_bits + v.delays : v.multipliers + v.adders + v.delays, CN = bits ? "FA + HA + final adder bits + R" : "M+A+R", TN = bits ? "CP/L" : "T_clk/L";
      const obj = (c) => [cost(c.after), c.after.sample_period];
      const dom = (a, b) => { const A = obj(a), B = obj(b); return A[0] <= B[0] && A[1] <= B[1] && (A[0] < B[0] || A[1] < B[1]); };
      const front = new Set(ok.filter(same).filter(({ c }) => !ok.filter(same).some(({ c: d }) => d !== c && dom(d, c))).map(({ i }) => i));
      return `<p class="small">From the current design (${CN} ${cost(nb.before)}, ${TN} ${fmt(nb.before.sample_period)}). ● = Pareto on resources vs sample period.</p>
        <table class="mtab small"><tr><th>step</th><th>${CN}</th><th>${TN}</th><th></th></tr>
        ${nb.candidates.map((c, i) => `<tr><td>${front.has(i) ? '<b style="color:#1f6fb2">●</b> ' : ""}${esc(c.label)}${c.valid ? "" : `<div class="muted">✗ ${esc((c.checks || []).filter((k) => !k.ok).map((k) => k.id).join(", ") || c.error || "")}</div>`}</td>
          ${c.after && isBits(c.after) !== bits ? `<td colspan="2" class="muted">other level: ${fmt(c.after.full_adders)} FA, ${fmt(c.after.half_adders)} HA</td>` : c.after ? `<td>${obj(c)[0]}</td><td>${fmt(c.after.sample_period)}</td>` : "<td></td><td></td>"}
          <td style="white-space:nowrap">${c.valid && c.graph ? `<a href="#" data-nbv="${i}">preview</a> <button data-nb="${i}">Apply</button>` : ""}</td></tr>`).join("")}</table>
        <p class="muted small">${bits ? "The cost counts cells and registers one by one; AND gates and Booth selectors are not in it." : `Folding (Ch. 6) is in the list with N = 2, 4 and N = the number of multipliers (folding sets in ASAP order; use the Fold tool to choose your own). Retiming is listed with the registers placed for the shortest clock (§4.4.2); IIR designs also get look-ahead.`}</p>`;
    }
    render();
    /** Open a tool from the knowledge base: the design it needs (problem, size), the ribbon tool and its option.
     *  Work in progress is kept: another problem has its own recipe, and the current recipe tree keeps all its branches. */
    const run = (T) => {
      const s = T.start || {}, o = T.option || {};
      if (s.problem && s.problem !== st.problem) setProblem(s.problem);
      if (s.N && !st.tree.kids.length && !st.custom) {
        if (st.problem === "fir" && st.h.length !== s.N) st.h = Array.from({ length: s.N }, (_, i) => st.h[i] ?? i + 1);
        if (st.problem === "dct") st.dct = { ...st.dct, N: s.N };
        if (st.problem === "mult") { st.mul.N = s.N; if ("signed" in s) st.mul.signed = s.signed; MulPane.clamp(st.mul); }
        clearValues();
      }
      st.steps = []; st.node = st.tree; popup(null); reset();
      if (o.fc) st.fc = { ...st.fc, points: "", moduli: "", ...o.fc };
      if (o.open) st[o.open].open = true;
      st.tool = T.explorer; showPane("tool");
      if (s.level === "bit") return addStep({ op: "expand", params: { tree: s.tree || "array", adder: "fast" } });   // this tool works on single wires
      return render(); };
    return { run, change: (c) => { st.h = c.h; st.form = c.form; clearValues(); reset(); render(); } };
  }

  /** The Explorer tab: a full page for transforming a filter step by step and exploring systematically. */
  async function openExplorer(D) {
    if (!CAT) await init();
    const pend = sessionStorage.getItem("xl-start"); sessionStorage.removeItem("xl-start");
    const run = sessionStorage.getItem("xl-run"); sessionStorage.removeItem("xl-run");
    if (D._lab && run) return D._lab.run(JSON.parse(run));
    const start = pend ? JSON.parse(pend) : { h: [1, -2, 3, 4], form: "direct" };
    if (D._lab && !pend) return;   // keep the work when you come back to the tab
    // no sub-tabs: the Lean source is a third ribbon tab (Transform · View · Lean 4 source) of the lab
    D.innerHTML = `<div id="xlhost"></div><div id="xlsrc" style="display:none">${sourcePane("DspKb/Pipeline.lean")}</div>`;
    const src = wireSource(D, CAT.library.files.includes("DspKb/Pipeline.lean") ? "DspKb/Pipeline.lean" : CAT.library.files[0]);
    D._lab = initTransformLab(D.querySelector("#xlhost"), { ...start, standalone: true, src: D.querySelector("#xlsrc") }, (scope) => wireFactLinks(D, src, scope));
    if (run) D._lab.run(JSON.parse(run));
  }

  // ---------------------------------------------------------------- from the knowledge base to the tool that executes a transformation
  const TOOL_NAMES = { transpose: "⇄ Transpose", pipeline: "✂ Pipeline cut", finegrain: "⫶ Fine-grain", retime: "⟳ Retime", lookahead: "↻ Look-ahead", unfold: "⧉ Unfold", parallel: "∥ Parallel", fastfir: "⚡ Fast FIR", fold: "⤓ Fold",
    fastconv: "⊛ Fast conv.", systolic: "▦ Systolic", archmap: "⇆ Alg–arch map", reduce: "⟱ Reduce", rewire: "⇅ Rewire", recode: "± Recode", expand: "⊞ Full adders" };
  let XF = null;
  const loadXF = async () => XF || (XF = (await (await fetch("static/transformations.json", { cache: "no-cache" })).json()));
  const toolLine = (t, named) => { const T = t.tool || { kind: "none", reason: "" };
    return T.kind === "none" ? `<p class="xl-why">${named ? `<b>${esc(t.name)}</b> ` : ""}<b>No tool yet</b> ${esc(T.reason)}</p>`
      : `<p class="xf-run"><button data-run="${esc(t.id)}" title="Opens the Explorer with this tool selected and a design it fits">Open in the Explorer: ${TOOL_NAMES[T.explorer]}${T.option_label ? ` › ${esc(T.option_label)}` : ""}</button>${named ? ` <span class="muted small">${esc(t.name)}</span>` : ""}</p>`; };
  document.addEventListener("click", async (e) => {
    const b = e.target.closest && e.target.closest("[data-run]"); if (!b) return;
    const t = (await loadXF()).transformations.find((x) => x.id === b.dataset.run);
    sessionStorage.setItem("xl-run", JSON.stringify(t.tool)); location.hash = "explorer"; });
  /** Under the title of a page: the tools of the transformations it explains. */
  async function addToolLines(D, pick) {
    const ts = (await loadXF()).transformations.filter(pick), h = D.querySelector("h2"); if (!ts.length || !h || D.querySelector(".xf-tools")) return;
    const el = document.createElement("div"); el.className = "xf-tools"; el.innerHTML = ts.map((t) => toolLine(t, ts.length > 1)).join(""); h.after(el);
  }

  // ---------------------------------------------------------------- dot diagrams on the multiplier pages (data-n, data-tree, data-rows, data-signed; data-pick = what can be switched)
  async function renderDots(host) {
    const d = host.dataset, q = { N: +d.n, tree: d.tree, rows: d.rows || "and", signed: d.signed === "1" };
    const btn = (k, v, t) => `<button data-k="${k}" data-v="${v}" class="${d[k] === String(v) || (!d[k] && !v) || (k === "rows" && q.rows === v) ? "on" : ""}">${t}</button>`;
    const bar = `<div class="row small">${[4, 8].map((n) => btn("n", n, `${n} × ${n}`)).join("")} ${/tree/.test(d.pick) ? btn("tree", "array", "Array") + btn("tree", "wallace", "Wallace") + btn("tree", "dadda", "Dadda") : ""}
      ${/rows/.test(d.pick) ? btn("rows", "and", "AND rows") + btn("rows", "booth", "Booth rows") : ""} ${/signed|rows/.test(d.pick) ? btn("signed", 0, "Unsigned") + btn("signed", 1, "Signed") : ""}</div>`;
    const r = await fetch("/api/multiplier", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(q) }).then((x) => x.json()).catch((e) => ({ error: String(e) }));
    if (r.error) { host.innerHTML = `<p class="bad small">${esc(r.error)}</p>`; return; }
    const s = r.designs.find((x) => x.tree === q.tree && x.rows === q.rows);
    host.innerHTML = bar + `<div class="dk-pic"></div><p class="small muted">${esc(r.graph.name)}: ${s.full_adders} full adders, ${s.half_adders} half adders, ${s.stages} stages, ${s.final_adder_bits}-bit final adder, critical path ${s.critical_path} XOR gate delays. Point at a dot or an adder to follow it.</p>`;
    DotKit.draw(host.querySelector(".dk-pic"), r.graph, { panZoom: svgPanZoom });
    host.querySelectorAll("[data-k]").forEach((b) => (b.onclick = () => { d[b.dataset.k] = b.dataset.v; renderDots(host); }));
  }

  // ---------------------------------------------------------------- Fig. 3.18: original → (b) → (c), generated from the Lean FFA tables
  async function renderFig318(host) {
    const F = await (await fetch("static/api/fig318.json", { cache: "no-cache" })).json();
    const KEYS = [["multipliers", "multipliers"], ["adders", "adders"], ["delays", "delay elements"], ["critical_path", "critical path (u.t.)"],
      ["parallelism", "samples per clock L"], ["sample_period", "sample period T_clk/L (u.t.)"],
      ["area", "area A<sub>M</sub>·mults + A<sub>A</sub>·adds + A<sub>R</sub>·delays"]];
    const lay = host.dataset.lay || "grid";
    const TAB = Object.fromEntries(F.configurator.ffas.map((f) => [f.name, f]));
    const AM = host.dataset.am || 256, AA = host.dataset.aa || 16, AR = host.dataset.ar || 16;
    const res = await Promise.all(F.stages.map((st) => fetch("/api/graph/analyze", { method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ graph: st.graph, params: { t_mult: 2, t_add: 1, area_mult: +AM, area_add: +AA, area_reg: +AR } }) }).then((r) => r.json()).catch(() => ({ values: {} }))));
    const cWins = +AA < 2 * +AM + +AR;
    const short = (l) => l.replace(/^DSP\.(FastFIR\.)?/, "");
    const fmt = (v) => (v === null || v === undefined ? "—" : Number.isInteger(v) ? String(v) : (+v).toFixed(2));
    const delta = (k, i) => { if (!i) return ""; const a = res[0].values[k], b = res[i].values[k]; if (a === undefined || b === undefined || a === b) return "";
      const d = b - a; return ` <span class="muted">(${d > 0 ? "+" : "−"}${fmt(Math.abs(d))})</span>`; };
    host.innerHTML = `<p>The three structures of Fig. 3.18 (<a href="#page/96">p. 79</a>–<a href="#page/97">80</a>) for the 4-tap filter h<sub>0</sub>…h<sub>3</sub>, drawn from the
      Lean values themselves: the original is the FFA with p = 1, (b) is <code>plainFFA 2</code>, (c) is <code>ffa2</code>, and every graph is built from the tables A, B, C
      (<code>lake exe dspkb-rules fig318</code>, file <a href="static/api/fig318.json">fig318.json</a>; CI fails if it no longer matches Lean). Metrics come from the same analyzer as
      <code>analyze_graph</code> with T<sub>M</sub> = 2, T<sub>A</sub> = 1 u.t. In (b) and (c) one clock processes a block of 2 samples, so a D is a block delay.</p>
      <p class="ga-bar">Area model: A<sub>M</sub> <input id="f-am" type="number" min="0" value="${AM}" style="width:5em"> A<sub>A</sub> <input id="f-aa" type="number" min="0" value="${AA}" style="width:5em">
        A<sub>R</sub> <input id="f-ar" type="number" min="0" value="${AR}" style="width:5em"> <button id="f-area">Recompute</button>
        <span class="muted">default: 16-bit words, A<sub>M</sub> = W², A<sub>A</sub> = A<sub>R</sub> = W; the book counts multipliers only (1, 0, 0).</span></p>
      <p>${cWins ? "✓" : "✗"} Here (c) is ${cWins ? "smaller" : "<b>not</b> smaller"} than (b): Lean <code>fig318_area</code> says (c) &lt; (b) exactly when A<sub>A</sub> &lt; 2·A<sub>M</sub> + A<sub>R</sub>
        (${AA} ${cWins ? "&lt;" : "≥"} ${2 * AM + +AR}). See <a href="#lean/errata">E14</a> for how the book argues it.</p>
      <table class="mtab"><tr><th>measure</th>${F.stages.map((st) => `<th>${esc(st.title)}</th>`).join("")}</tr>
      ${KEYS.map(([k, lbl]) => `<tr><td>${lbl}</td>${F.stages.map((_, i) => `<td><b>${fmt(res[i].values[k])}</b>${delta(k, i)}</td>`).join("")}</tr>`).join("")}
      <tr><td>Lean cost model <span class="muted">(Rules.Term.cost: mults / adds / sub-filter delays)</span></td>${F.stages.map((st) => `<td><code>${esc(st.term.term.replace(/\(vec-of[^)]*\)/, "h"))}</code><br>${st.term.cost.mults} / ${st.term.cost.adds} / ${st.term.cost.delays}</td>`).join("")}</tr>
      <tr><td>rewrite from the original</td>${F.stages.map((st) => `<td>${st.rule ? `rules <code>${esc(st.rule)}</code> (<a href="/#mcp">rule set</a>)` : "—"}</td>`).join("")}</tr>
      <tr><td>Lean theorems</td>${F.stages.map((st) => `<td><div class="fact"><code>${st.lean.map(short).join(", ")}${st.id === "c" ? ", fig318_area" : ""}</code></div></td>`).join("")}</tr></table>
      <p class="muted">Book: (b) needs 8 multipliers, (c) 6 ("requires 6 multipliers as opposed to 8", p. 80); the 7 adders of (c) are <code>fig318c_counts</code>.
      The equality of all three systems is <code>fig318b</code> and <code>fig318c</code> (every tap value, every input), via <code>ffa_correct</code>.</p>
      ${F.stages.map((st, i) => `<div class="xf"><h3>${esc(st.title)}</h3><p class="muted">${esc(st.graph.name)}</p>
        <div class="sfg-toolbar" style="border:0;padding:4px 0"><button class="fig-lay${lay === "grid" ? " on" : ""}" data-lay="grid" title="Book-style layout on a snap grid: one sub-filter per band, taps along the top row, accumulators below (as 1.1.1)">Grid (book style)</button>
          <button class="fig-lay${lay === "elk" ? " on" : ""}" data-lay="elk" title="Automatic layered layout with the Eclipse Layout Kernel">Auto-layout (ELK)</button>
          <span class="muted small">${lay === "grid" ? "drag nodes; they snap to the grid" : ""}</span></div>
        <div class="sfg-wrap" style="overflow:auto"><svg id="fig318-${i}" class="${lay === "grid" ? "sfg" : ""}" style="display:block;margin:auto"></svg></div>
        ${res[i].details ? `<p class="muted small">critical path: ${esc((res[i].details.critical_path_nodes || []).join(" → "))}</p>` : ""}</div>`).join("")}
      <p class="muted small">${esc(F.note)}</p>`;
    $("#f-area").addEventListener("click", async () => {
      Object.assign(host.dataset, { am: $("#f-am").value, aa: $("#f-aa").value, ar: $("#f-ar").value });
      await renderFig318(host);
    });
    host.querySelectorAll(".fig-lay").forEach((b) => b.addEventListener("click", async () => { host.dataset.lay = b.dataset.lay; await renderFig318(host); }));
    await Promise.all(F.stages.map((st, i) => (lay === "grid" ? Promise.resolve(drawGridSFG($("#fig318-" + i), st.graph, subLabelsOf(TAB[{ original: "plain1", b: "plain2", c: "2" }[st.id]]), { cp: cpSets(st.graph, res[i].details && res[i].details.critical_path_nodes) })) : drawGraph($("#fig318-" + i), st.graph)).catch(() => {})));
  }

  /** "(H₀+H₁)·(X₀+X₁)" for each sub-filter of an FFA table (A mixes the polyphase taps, B the polyphase inputs). */
  function subLabelsOf(F) {
    if (!F) return null;
    const sb = (k) => String(k).split("").map((d) => "₀₁₂₃₄₅₆₇₈₉"[+d]).join("");
    const mix = (row, v) => { const ts = row.map((c, i) => (c ? (c === 1 ? "" : c === -1 ? "−" : c + "·") + v + sb(i) : null)).filter(Boolean);
      return ts.length === 1 ? ts[0] : "(" + ts.join(" + ").replace(/\+ −/g, "− ") + ")"; };
    return F.A.map((row, s) => (F.p === 1 ? "H·X" : `sub-filter ${s}: ${mix(row, "H")}·${mix(F.B[s], "X")}`));
  }

  // ---------------------------------------------------------------- X11 configurator: any N, any L = plain p or 2ᵃ3ᵇ (nested FFAs)
  async function renderFfaConfig(host) {
    const F = await (await fetch("static/api/fig318.json", { cache: "no-cache" })).json();
    const C = F.configurator, TAB = Object.fromEntries(C.ffas.map((f) => [f.name, f])), X = window.FastFFA;
    const st = host._st || (host._st = { N: 4, L: 2, s: "2", h: [1, -2, 3, 4], k: 0, seed: 3, inp: "impulse", vals: true, mode: "sfg", pos: {}, view: {} });
    if (host._timer && !st.playing) { clearInterval(host._timer); host._timer = null; }
    // structures for a block size L: every ordering of 2- and 3-FFAs whose product is L, the plain L-parallel filter, 2-FFA over plain L/2
    const factorings = (L) => { const out = []; const go = (r, acc) => { if (r === 1) { if (acc.length) out.push(acc.join(",")); return; }
      if (r % 2 === 0) go(r / 2, [...acc, "2"]); if (r % 3 === 0) go(r / 3, [...acc, "3"]); }; go(L, []); return out; };
    const structsFor = (L) => [...factorings(L), ...(L <= 8 ? [`plain${L}`] : []), ...(L > 2 && L % 2 === 0 && L / 2 <= 8 ? [`2,plain${L / 2}`] : [])];
    const LS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 18, 24, 27];
    if (!structsFor(st.L).includes(st.s)) st.s = structsFor(st.L)[0];
    while (st.h.length < st.N) st.h.push(st.h.length + 1);
    st.h.length = st.N;
    const fsn = st.s.split(","), Fs = fsn.map((n) => TAB[n]), L = X.blockOf(Fs);
    const N2 = Math.max(1, Math.ceil(st.N / L)), Np = L * N2;
    const h0 = st.h.slice(), h = (t) => (t < st.N ? h0[t] : 0);
    let rs = st.seed; const R = () => ((rs = (rs * 1103515245 + 12345) % 2147483648) % 9) - 4;
    const rnd = X.range(256).map(R);
    const INP = { impulse: ["impulse δ(n)", (n) => (n === 0 ? 1 : 0)], step: ["step u(n)", () => 1], ramp: ["ramp n", (n) => n],
      alt: ["(−1)ⁿ", (n) => (n % 2 ? -1 : 1)], rand: ["random", (n) => (n < 256 ? rnd[n] : 0)] };
    const x = INP[st.inp][1];
    const nameOf = (n) => (n === "2" ? "2-FFA (Fig. 3.18(c), eq. 9.18)" : n === "3" ? "3-FFA (eq. 9.25)" : `plain ${n.slice(5)}-parallel (Fig. 3.18(b) family)`);
    const sLabel = (s) => s.split(",").map((n) => (n === "2" ? "2-FFA" : n === "3" ? "3-FFA" : `plain ${n.slice(5)}`)).join(" ∘ ");
    const cost = X.cost(Fs, N2), direct = { mults: st.N, adds: Math.max(0, st.N - 1), delays: Math.max(0, st.N - 1) };
    const plainL = L <= 8 ? X.cost([TAB["plain" + L]], N2) : { mults: L * Np, adds: L * (L - 1) + L * L * (N2 - 1), delays: L * L * (N2 - 1) };
    const fmt = (v) => (Number.isInteger(v) ? String(v) : v.toFixed(2));
    const formula = fsn.length === 1 && fsn[0].startsWith("plain") ? `L²·N″ = ${L}²·${N2}` : `Π Mᵢ · N″ = ${Fs.map((f) => f.m).join("·")}·${N2}`;
    const row = (lbl, c, note, per = L) => `<tr><td>${lbl}</td><td><b>${c.mults}</b></td><td>${c.adds}</td><td>${c.delays}</td><td>${fmt(c.mults / per)}</td><td class="muted">${note}</td></tr>`;

    const levels = []; let blk = 1;
    for (const [i, Fi] of Fs.entries()) { blk *= Fi.p; levels.push({ i, F: Fi, n: Np / blk, name: fsn[i] }); }
    const yF = X.impl(Fs, N2, h, x), yD = X.firF(st.N, h, x), NS = Math.min(64, 4 * L + 8);
    const ok = X.range(NS).every((n) => yF(n) === yD(n));
    const F1 = Fs[0], rest = Fs.slice(1), lv = X.level(F1, rest, N2, h, x), k = Math.max(0, st.k);
    const sb = (v) => String(v).split("").map((d) => "₀₁₂₃₄₅₆₇₈₉"[+d] ?? d).join("");
    const lin = (terms) => { const t = terms.filter(([c]) => c).map(([c, s]) => (c === 1 ? `+ ${s}` : c === -1 ? `− ${s}` : `${c < 0 ? "−" : "+"} ${Math.abs(c)}·${s}`)).join(" ");
      return t.replace(/^\+ /, "").replace(/^− /, "−") || "0"; };

    // level-1 graph, evaluated numerically at block k (sub-filters drawn in direct form: same outputs as the nested ones)
    const G1 = X.graph(F1, Np / F1.p, "");
    const gainNum = (g) => typeof g === "number" ? g : String(g).replace(/^\((.*)\)$/, "$1").split(" + ").reduce((a, t) => {
      const m = /^(−|-)?(?:(-?\d+)·)?h(\d+)$/.exec(t.trim()); return m ? a + (m[1] ? -1 : 1) * (m[2] ? +m[2] : 1) * h(+m[3]) : a; }, 0);
    const inE = {}; for (const e of G1.edges) (inE[e.to] = inE[e.to] || []).push(e);
    const memo = new Map();
    const sig = (id, kk) => { if (kk < 0) return 0; const key = id + "@" + kk; if (memo.has(key)) return memo.get(key);
      const m = /^x(\d+)$/.exec(id); const v = m ? x(F1.p * kk + +m[1]) : (inE[id] || []).reduce((a, e) => a + gainNum(e.gain) * sig(e.from, kk - e.delay), 0);
      memo.set(key, v); return v; };
    const posKey = st.s + "|" + st.N, pos = st.pos[posKey] || (st.pos[posKey] = {});
    const leanF = (n) => (n === "2" ? "DSP.FastFIR.ffa2" : n === "3" ? "DSP.FastFIR.ffa3" : `(DSP.FastFIR.plainFFA ${n.slice(5)})`);
    const xs16 = X.range(Math.max(16, L * (k + 2))).map(x);

    host.innerHTML = `<p>Pick any number of taps N and any degree of parallelism L. The structure is built from the Lean FFA tables (A, B, C) exactly as
      <code>ffaGraph</code> builds Fig. 3.18; nested FFAs follow <code>FastFIR.impl</code> (§9.2.2.4). Correctness for every N, L and tap set is
      <code>nested_correct</code> / <code>ffa23_correct</code>; the simulation is an illustration, checked against Lean's output in CI (<code>tests/test_ffa_js.mjs</code>).</p>
      <div class="sfg-wrap">
        <div class="sfg-toolbar">
          <label>taps N <input id="fc-n" type="number" min="1" max="72" value="${st.N}" style="width:4.5em"></label>
          <label>parallelism L <select id="fc-l">${LS.map((v) => `<option${v === st.L ? " selected" : ""}>${v}</option>`).join("")}</select></label>
          <label>structure <select id="fc-s">${structsFor(st.L).map((v) => `<option value="${v}"${v === st.s ? " selected" : ""}>${sLabel(v)}</option>`).join("")}</select></label>
          <span class="sep"></span>
          <button class="fc-mode${st.mode === "sfg" ? " on" : ""}" data-m="sfg" title="Signal-flow graph (Parhi §1.4.2)">SFG</button>
          <button class="fc-mode${st.mode === "block" ? " on" : ""}" data-m="block" title="Block diagram (Parhi §1.4.1)">Block diagram</button>
          <span class="sep"></span>
          <button id="fc-reset" title="Book-style grid layout">Reset layout</button>
          <button id="fc-elk" title="Automatic layered layout with the Eclipse Layout Kernel">Auto-layout (ELK)</button>
          <button id="fc-fit">Fit</button>
        </div>
        <div class="sfg-toolbar">
          <label>input <select id="fc-in">${Object.entries(INP).map(([kk, [lbl]]) => `<option value="${kk}"${kk === st.inp ? " selected" : ""}>${lbl}</option>`).join("")}</select></label>
          ${st.inp === "rand" ? `<button id="fc-x" title="New random input">↻</button>` : ""}
          <button id="fc-step" title="Advance one block (${F1.p} samples)">Step ▸</button>
          <button id="fc-play" class="${st.playing ? "on" : ""}">${st.playing ? "Pause" : "Play"}</button>
          <button id="fc-t0" title="Back to k = 0">⟲</button>
          <label><input id="fc-vals" type="checkbox"${st.vals ? " checked" : ""}> values</label>
          <label title="Longest zero-delay path, T_M = 2, T_A = 1 u.t. (analyzer, §2.3; marked in red as in the book's figures)"><input id="fc-cp" type="checkbox"${st.cp !== false ? " checked" : ""}> critical path<span id="fc-cpv"></span></label>
          <span class="sep"></span>
          <button id="fc-lean" title="Copy a Lean #eval that runs this structure and the direct filter">Copy Lean #eval</button>
          <span class="muted small">block k = ${k}: samples n = ${F1.p * k}…${F1.p * k + F1.p - 1}</span>
        </div>
        <div class="sfg-toolbar">coefficients ${st.N <= 24 ? st.h.map((v, i) => `<label><i>h(${i})</i> <input class="fc-h" data-i="${i}" type="number" value="${v}" style="width:4.2em"></label>`).join(" ")
          : `<input id="fc-htxt" value="${esc(st.h.join(", "))}" style="flex:1">`}</div>
        ${Np !== st.N ? `<div class="muted small" style="padding:0 10px">N = ${st.N} is not a multiple of L = ${L}: padded with ${Np - st.N} zero tap(s) to N = ${Np} (an FFA of block size L needs L | N).</div>` : ""}
        <svg id="fc-main" class="sfg" style="display:block;margin:auto;min-height:260px"></svg>
        <div class="muted small" style="padding:4px 10px 8px">Level 1 (${esc(nameOf(fsn[0]))})${rest.length ? `; its ${F1.m} sub-filters are drawn in direct form here, and built by ${sLabel(fsn.slice(1).join(","))} in the levels below (same outputs)` : ""}.
          Drag nodes (they snap to the grid), drag the background to pan, wheel to zoom. Blue: signal values at block k; [ ]: register contents.
          ${X.range(F1.p).map((j) => `y(${F1.p * k + j}) = ${sig("y" + j, k)} ${sig("y" + j, k) === yD(F1.p * k + j) ? "✓" : "✗"}`).join(", ")} against the direct form.</div>
      </div>

      <h4>Hardware <span class="muted">(Lean cost model <code>Rules.Term.cost</code>; delays = sub-filter registers)</span></h4>
      <table class="mtab"><tr><th>structure</th><th>multipliers</th><th>adders</th><th>delays</th><th>mults per output sample</th><th>formula</th></tr>
        ${row(`direct form, N = ${st.N}, 1 sample/clock`, direct, "N, N − 1", 1)}
        ${L > 1 ? row(`plain ${L}-parallel (L² sub-filters)`, plainL, `L·N = ${L}·${Np}`) : ""}
        ${row(`<b>${sLabel(st.s)}</b>, ${L} samples/clock`, cost, `mults ${formula}; adders eq. 9.36 (<code>ffaAdds</code>)`)}</table>
      <p>${ok ? "✓" : "✗"} Simulated: the ${sLabel(st.s)} output equals the direct-form convolution for n = 0 … ${NS - 1}
        (y = ${X.range(Math.min(NS, 12)).map(yF).join(", ")}, …).</p>

      <h4>How it works, block k = ${k} <span class="muted">(level 1: ${nameOf(fsn[0])}; Step ▸ moves to the next block)</span></h4>
      <ol class="small">
        <li><b>Serial → parallel.</b> One clock takes the block X<sub>l</sub>(k) = x(${F1.p === 1 ? "k" : F1.p + "k + l"})${rest.length ? ` (level 1 splits into ${F1.p} phases; each sub-filter then runs at 1/${F1.p} of the rate)` : ""}:
          ${X.range(F1.p).map((l) => `X${sb(l)}(${k}) = x(${F1.p * k + l}) = <b>${x(F1.p * k + l)}</b>`).join(", ")}.</li>
        <li><b>Pre-additions</b> (table B): ${X.range(F1.m).map((s) => `${lin(F1.B[s].map((c, l) => [c, "X" + sb(l)]))} = <b>${lv.mixIn(s)(k)}</b>`).join("; ")}.</li>
        <li><b>${F1.m} sub-filters</b> (table A mixes the polyphase taps H<sub>i</sub> = h(${F1.p}m + i)), each ${Np / F1.p} taps${rest.length ? `, each built by level 2 (${sLabel(fsn.slice(1).join(","))})` : ""}:
          <table class="mtab small"><tr><th>s</th><th>taps</th><th>input</th><th>output S<sub>s</sub>(${k})</th><th>S<sub>s</sub>(${k}−1)</th></tr>
          ${X.range(F1.m).map((s) => `<tr><td>${s}</td><td><code>${lin(F1.A[s].map((c, i) => [c, "H" + sb(i)]))}</code> = [${X.range(Np / F1.p).map(lv.taps(s)).join(", ")}]</td>
            <td>${lin(F1.B[s].map((c, l) => [c, "X" + sb(l)]))}</td><td><b>${lv.S[s](k)}</b></td><td>${k ? lv.S[s](k - 1) : 0}</td></tr>`).join("")}</table></li>
        <li><b>Post-additions</b> (table C, z⁻¹ = previous block): ${X.range(F1.p).map((j) => {
          const terms = []; X.range(F1.m).forEach((s) => [0, 1].forEach((d) => { const c = F1.C[j][s][d]; if (c) terms.push([c, (d ? "z⁻¹" : "") + "S" + sb(s)]); }));
          return `Y${sb(j)} = ${lin(terms)} = <b>${lv.out(j)(k)}</b> ${lv.out(j)(k) === yD(F1.p * k + j) ? "✓" : "✗"} y(${F1.p * k + j}) direct = ${yD(F1.p * k + j)}`; }).join("<br>")}</li>
        <li><b>Parallel → serial</b>: y(${F1.p}k + j) = Y<sub>j</sub>(k).</li></ol>

      ${levels.length > 1 ? `<h4>Nested levels</h4>` + levels.slice(1).map((v) => `<div class="xf"><h3>Level ${v.i + 1}: ${esc(nameOf(v.name))}, implementing each level-${v.i} sub-filter</h3>
        <p class="muted">${v.F.m} sub-filters of ${v.n} taps (taps relative to the level-${v.i} sub-filter it implements); ${levels.slice(0, v.i + 1).reduce((a, w) => a * w.F.m, 1)} such sub-filters in total at this depth.</p>
        <div class="sfg-wrap" style="overflow:auto"><svg id="fc-g${v.i}" class="sfg" style="display:block;margin:auto"></svg></div></div>`).join("") : ""}`;

    const set = (patch) => { Object.assign(st, patch); renderFfaConfig(host); };
    $("#fc-n").addEventListener("change", (e) => set({ N: Math.max(1, Math.min(72, +e.target.value || 1)), view: {} }));
    $("#fc-l").addEventListener("change", (e) => set({ L: +e.target.value, k: 0, view: {} }));
    $("#fc-s").addEventListener("change", (e) => set({ s: e.target.value, k: 0, view: {} }));
    host.querySelectorAll(".fc-h").forEach((el) => el.addEventListener("change", () => { st.h[+el.dataset.i] = +el.value || 0; set({}); }));
    if ($("#fc-htxt")) $("#fc-htxt").addEventListener("change", (e) => { const v = e.target.value.split(/[\s,]+/).filter(Boolean).map(Number); st.h = X.range(st.N).map((i) => (Number.isFinite(v[i]) ? v[i] : 0)); set({}); });
    host.querySelectorAll(".fc-mode").forEach((b) => b.addEventListener("click", () => set({ mode: b.dataset.m })));
    $("#fc-reset").addEventListener("click", () => { st.pos[posKey] = {}; set({ view: {} }); });
    $("#fc-elk").addEventListener("click", async () => { st.pos[posKey] = await elkPositions(G1); set({ view: {} }); });
    $("#fc-fit").addEventListener("click", () => set({ view: {} }));
    $("#fc-in").addEventListener("change", (e) => set({ inp: e.target.value }));
    if ($("#fc-x")) $("#fc-x").addEventListener("click", () => set({ seed: st.seed + 1 }));
    $("#fc-step").addEventListener("click", () => set({ k: k + 1 }));
    $("#fc-t0").addEventListener("click", () => set({ k: 0 }));
    $("#fc-vals").addEventListener("change", (e) => set({ vals: e.target.checked }));
    $("#fc-cp").addEventListener("change", (e) => set({ cp: e.target.checked }));
    $("#fc-play").addEventListener("click", () => {
      if (host._timer) { clearInterval(host._timer); host._timer = null; return set({ playing: false }); }
      st.playing = true;
      host._timer = setInterval(() => { if (!document.body.contains(host)) { clearInterval(host._timer); host._timer = null; return; } st.k = (st.k + 1) % 16; renderFfaConfig(host); }, 900);
      set({});
    });
    $("#fc-lean").addEventListener("click", (e) => {
      const n = Math.max(12, L * 3);
      const txt = `-- ${sLabel(st.s)}, N = ${Np}, L = ${L}: structure (FastFIR.impl) and direct filter (firF); equal by nested_correct\n` +
        `#eval (List.range ${n}).map (DSP.FastFIR.impl [${fsn.map(leanF).join(", ")}] ${N2} (DSP.coeffs [${X.range(Np).map(h).join(", ")}]) (DSP.coeffs [${X.range(n).map(x).join(", ")}]))\n` +
        `#eval (List.range ${n}).map (DSP.FastFIR.firF ${Np} (DSP.coeffs [${X.range(Np).map(h).join(", ")}]) (DSP.coeffs [${X.range(n).map(x).join(", ")}]))`;
      navigator.clipboard?.writeText(txt).catch(() => {});
      host._leanTxt = txt;
      e.target.textContent = "Copied ✓"; setTimeout(() => { e.target.textContent = "Copy Lean #eval"; }, 1400);
    });
    const main = $("#fc-main");
    if (G1.nodes.length > 420) main.outerHTML = `<p class="muted" style="padding:8px">${G1.nodes.length} nodes: too large to draw; reduce N or L.</p>`;
    else {
      const cpKey = st.s + "|" + st.N, cached = host._cp && host._cp.key === cpKey ? host._cp : null;
      const drawMain = (cp) => drawGridSFG(main, G1, subLabelsOf(F1), { mode: st.mode, pos, view: st.view, cp: st.cp !== false && cp ? cp.sets : null,
        val: st.vals ? (id) => sig(id, k) : null, reg: st.vals ? (e) => sig(e.from, k - e.delay) : null });
      drawMain(cached);
      const showV = (cp) => { if (cp && cp.value !== undefined && $("#fc-cpv")) $("#fc-cpv").textContent = ` = ${cp.value} u.t.`; };
      showV(cached);
      if (!cached) analyzeCP(G1).then((cp) => { host._cp = { key: cpKey, ...cp }; if (document.body.contains(main)) { drawMain(host._cp); showV(host._cp); } });
    }
    for (const v of levels.slice(1)) {
      const g = X.graph(v.F, v.n, ""), svg = $("#fc-g" + v.i);
      if (g.nodes.length > 420) { svg.outerHTML = `<p class="muted" style="padding:8px">${g.nodes.length} nodes: too large to draw; reduce N or L.</p>`; continue; }
      drawGridSFG(svg, g, subLabelsOf(v.F));
    }
  }

  /* Book-style drawing of a block FIR graph (Fig. 3.18 and any FFA graph from DSP.Rules) on a 20-unit snap grid, in the
     line style of the 1.1.1 SFG editor. Layout only: the graph itself is the Lean-generated one. Node ids s<j>t<k> / s<j>a<k>
     are tap k / accumulator k of sub-filter j; inputs go left, pre-additions next, outputs and post-additions right. */
  function drawGridSFG(svg, graph, subLabels, opts = {}) {
    // opts: mode "sfg" | "block"; val(id) node value; reg(edge) register content; pos {id: [x, y]} layout overrides (kept
    // across redraws, filled by drags and by ELK); view {x, y, w, h} pan/zoom state; elk: true to lay out with ELK first.
    const NS = "http://www.w3.org/2000/svg", GRID = 20, snap = (v) => Math.round(v / GRID) * GRID;
    const mk = (t, a, p) => { const e = document.createElementNS(NS, t); for (const k in a) e.setAttribute(k, a[k]); if (p) p.appendChild(e); return e; };
    const nodes = graph.nodes.map((n) => ({ ...n })), edges = graph.edges, by = Object.fromEntries(nodes.map((n) => [n.id, n]));
    const sub = (k) => String(k).split("").map((d) => "₀₁₂₃₄₅₆₇₈₉"[+d] ?? d).join("");
    const RX = /^s(\d+)([ta])(\d+)$/, DX = 120, BAND = 180, ROW = 80, Y0 = 60;
    let maxK = 0, maxS = 0;
    for (const n of nodes) { const m = RX.exec(n.id); if (m) { n.s = +m[1]; n.row = m[2]; n.k = +m[3]; maxK = Math.max(maxK, n.k); maxS = Math.max(maxS, n.s); } }
    const preds = (id) => edges.filter((e) => e.to === id).map((e) => by[e.from]), succs = (id) => edges.filter((e) => e.from === id).map((e) => by[e.to]);
    const ins = nodes.filter((n) => n.op === "input"), outs = nodes.filter((n) => n.op === "output");
    const ffaLay = nodes.some((n) => n.s !== undefined);
    // which nodes come after the sub-filters (post-additions) vs before (pre-additions)
    const after = new Set(); const mark = (n) => { for (const q of succs(n.id)) if (q.s === undefined && !after.has(q.id)) { after.add(q.id); mark(q); } };
    nodes.filter((n) => n.row === "a").forEach(mark);
    const depth = {}; const dep = (n) => depth[n.id] ?? (depth[n.id] = Math.max(0, ...preds(n.id).filter((q) => after.has(q.id)).map((q) => dep(q) + 1)));
    const XF = 3 * DX;                                   // first tap column
    const xEnd = XF + maxK * DX;
    for (const n of nodes) if (n.s !== undefined) { n.x = XF + n.k * DX; n.y = Y0 + n.s * BAND + (n.row === "a" ? ROW : 0); }
    ins.forEach((n, i) => { n.x = DX * 0.5; n.y = Y0 + i * BAND; });
    for (const n of nodes) if (n.x === undefined && !after.has(n.id) && !n.split_of) {      // pre-addition: in front of the sub-filter it feeds
      const t = succs(n.id).find((q) => q.s !== undefined); n.x = XF - 1.4 * DX; n.y = t ? t.y : Y0;
    }
    const used = new Set();
    const indeg = {}; for (const e of edges) indeg[e.to] = (indeg[e.to] || 0) + 1;
    const pos = opts.pos || {}, mode = opts.mode || "sfg", block = mode === "block";
    // an output fed by several branches is a sum: in the block diagram it gets its own adder just in front of the terminal
    const outAdd = (n) => block && n.op === "output" && (indeg[n.id] || 0) >= 2, OA = 2 * GRID;
    const postN = nodes.filter((n) => after.has(n.id)).sort((a, b) => dep(a) - dep(b));
    for (const n of postN) {
      const isOut = n.op === "output", maxD = Math.max(0, ...postN.map(dep));
      n.x = xEnd + DX * (isOut ? maxD + 1.6 : dep(n) + 1) + (outAdd(n) ? OA : 0);
      const ps = preds(n.id).filter((q) => q.y !== undefined);
      // an output sits level with its zero-delay contribution from the lowest-numbered sub-filter
      const p0 = ps.find((q, i) => !edges.find((e) => e.from === q.id && e.to === n.id).delay) || ps[0];
      let y = isOut ? Y0 + ROW + outs.indexOf(n) * BAND * Math.max(1, (maxS + 1) / outs.length) : p0 ? p0.y : Y0;
      y = snap(y); while (used.has(n.x + ":" + y)) y += GRID * 2; used.add(n.x + ":" + y); n.y = y;
    }
    for (const n of nodes) if (!n.split_of) { n.x = snap(n.x ?? 0); n.y = snap(n.y ?? 0); }
    for (const n of nodes) if (pos[n.id]) [n.x, n.y] = pos[n.id];
    // generic layout steps (DrawKit), done once per layout and kept with it: a split multiplier gets room by moving the
    // far side of the circuit along its axis, and every straight wire too short for its symbols is lengthened the same
    // way. Both use the block-diagram symbols, so the SFG and the block diagram share one layout.
    const KD = window.DrawKit, routes = opts.routes || null, oaX = opts.oaX || {};
    if (KD && !(opts.pos && opts.pos.__laid)) {
      const P = {}; for (const n of nodes) if (!n.split_of || pos[n.id]) P[n.id] = [n.x, n.y];
      if (nodes.some((n) => n.split_of && !P[n.id]) && !KD.placeSplits(P, graph)) for (const n of nodes) if (!P[n.id]) P[n.id] = [0, 0];
      if (!routes) KD.stretch(P, graph, "block");
      for (const n of nodes) { [n.x, n.y] = P[n.id]; pos[n.id] = P[n.id]; }
      if (opts.pos) { Object.assign(opts.pos, pos); Object.defineProperty(opts.pos, "__laid", { value: true, configurable: true }); }
    }
    const isAdd = (n) => block && !n.op && (indeg[n.id] || 0) >= 2;
    // a block transform names its terminals x(n) and X(k) (Fig. 9.10); an unfolded copy j adds the index
    const isXf = nodes.some((n) => n.op && /^X\d/.test(n.id));
    const portLabel = (n) => { const xf = isXf && /^([xX])(\d+)(?:_(\d+))?$/.exec(n.id); if (xf) return `${xf[1]}(${xf[2]})${xf[3] ? sub(xf[3]) : ""}`;
      const m = /^([xy])_?(\d+)?$/.exec(n.id), role = graph.mult ? (n.op === "input" ? "a" : "p") : n.op === "input" ? "x" : "y";
      return !m ? n.id : ins.length < 2 ? `${role}(n)` : `${role}(${ins.length}k${+m[2] ? "+" + m[2] : ""})`; };
    const fmtV = (v) => (Number.isInteger(v) ? String(v) : v.toFixed(2));

    const draw = () => {
      svg.innerHTML = "";
      const rank = (arr, x) => Math.max(0, arr.indexOf(x));
      const preSrc = [...new Set(edges.filter((e) => !after.has(e.to) && by[e.from].s === undefined).map((e) => e.from))];
      const dots = [], mids = KD ? KD.multIds(graph) : new Map();
      const oaAt = (n) => (oaX[n.id] ? oaX[n.id] : [n.x - OA, n.y]);
      const tgt = (e) => { const d0 = by[e.to]; return outAdd(d0) ? { ...d0, x: oaAt(d0)[0], y: oaAt(d0)[1] } : d0; };  // branches into a summing output end at its adder
      const prefDot = {};
      // the book-style route of each family (straight, or one bus column); the router keeps it whenever it is clean
      const prefPts = (e) => {
        const s = by[e.from], d = tgt(e), oa = outAdd(by[e.to]), ek = e.from + ">" + e.to;
        if (s.x === d.x || s.y === d.y) return [[s.x, s.y], [d.x, d.y]];
        if (!ffaLay) {  // any other graph: a short vertical run just before the target (one bus column per incoming edge)
          const ps = preds(e.to).filter((q) => q.x !== d.x && q.y !== d.y).map((q) => q.id);
          const bx = d.x - (s.x < d.x ? 1 : -1) * GRID * (1 + Math.max(0, ps.indexOf(e.from))); return [[s.x, s.y], [bx, s.y], [bx, d.y], [d.x, d.y]]; }
        if (!after.has(e.to)) { const bx = s.x + GRID * (2 + 2 * rank(preSrc, e.from)); prefDot[ek] = [bx, s.y]; return [[s.x, s.y], [bx, s.y], [bx, d.y], [d.x, d.y]]; }
        const ps = preds(e.to).map((q) => q.id); const bx = d.x - GRID * (2 + 2 * (ps.length - 1 - rank(ps, e.from))); if (!oa) prefDot[ek] = [bx, d.y];
        // a sub-filter that feeds several outputs through registers (nested FFAs): only the first branch runs along the
        // sub-filter's row; each further delayed branch turns off it at once onto the target's row, so no register sits
        // on a stretch that another branch of the same source also uses
        const sib = edges.filter((x) => x.from === e.from && after.has(x.to) && x.delay), k = sib.indexOf(e);
        if (e.delay && k > 0 && d.y !== s.y) { const fx = s.x + GRID * k; return [[s.x, s.y], [fx, s.y], [fx, d.y], [d.x, d.y]]; }
        return [[s.x, s.y], [bx, s.y], [bx, d.y], [d.x, d.y]];
      };
      // every wire routed by the one generic router (DrawKit.routeEdges): never through a node or symbol that is not its own
      const route = () => KD.routeEdges(graph, {
          node: (id) => { const n = by[id]; return n ? { x: n.x, y: n.y, r: n.op ? 7 : (indeg[id] || 0) >= 2 ? 11 : 4 } : null; },
          edge: (e) => { const s = by[e.from], d = tgt(e); return { s: [s.x, s.y], d: [d.x, d.y] }; } },
        prefPts, "block", [...nodes.filter(outAdd).map((n) => ({ ref: n.id, x: oaAt(n)[0], y: oaAt(n)[1], r: 13 })),
          // the x(n) / y(n) names beside the port rings
          ...nodes.filter((n) => n.op).map((n) => { const w = portLabel(n).length * 8 + 4;
            return { ref: n.id, box: n.op === "input" ? [n.x - 14 - w, n.y - 11, n.x - 10, n.y + 9] : [n.x + 10, n.y - 11, n.x + 14 + w, n.y + 9] }; })]);
      let RT = !routes && KD ? route() : null;
      // no clean route for some wire: make room by spreading the whole layout (×1.5 about its corner, on the grid) and
      // route again; never for a layout the user arranged by hand
      for (let k = 0; RT && RT.failed.length && k < 2 && !(opts.pos && opts.pos.__dragged); k++) {
        const mx = Math.min(...nodes.map((n) => n.x)), my = Math.min(...nodes.map((n) => n.y));
        for (const n of nodes) { n.x = mx + snap((n.x - mx) * 1.5); n.y = my + snap((n.y - my) * 1.5); pos[n.id] = [n.x, n.y]; }
        RT = route();
      }
      svg._route = RT; svg._graph = graph;
      // the view covers every node and every routed wire
      const rpts = [...(RT ? Object.values(RT.routes) : []), ...(routes ? Object.values(routes).map((r) => r.pts || []) : [])].flat();
      const xs = [...nodes.map((n) => n.x), ...rpts.map((q) => q[0])], ys = [...nodes.map((n) => n.y), ...rpts.map((q) => q[1])];
      const x0 = Math.min(...xs) - 90, y0 = Math.min(...ys) - 50, W = Math.max(...xs) - x0 + 110, H = Math.max(...ys) - y0 + 80;
      const V = opts.view && opts.view.w ? opts.view : { x: x0, y: y0, w: W, h: H };
      svg.setAttribute("viewBox", `${V.x} ${V.y} ${V.w} ${V.h}`); svg.style.width = "100%"; svg.style.maxWidth = W * 1.05 + "px"; svg.style.height = "auto";
      svg.setAttribute("preserveAspectRatio", "xMidYMid meet");
      const defs = mk("defs", {}, svg);
      const pat = mk("pattern", { id: "fg-grid", width: GRID, height: GRID, patternUnits: "userSpaceOnUse" }, defs);
      mk("circle", { cx: 0.5, cy: 0.5, r: 0.9, fill: "#c9c6bb" }, pat);
      const pat5 = mk("pattern", { id: "fg-grid5", width: GRID * 5, height: GRID * 5, patternUnits: "userSpaceOnUse" }, defs);
      mk("rect", { width: GRID * 5, height: GRID * 5, fill: "url(#fg-grid)" }, pat5);
      mk("path", { d: `M ${GRID * 5} 0 L 0 0 0 ${GRID * 5}`, fill: "none", stroke: "#ebe8df", "stroke-width": 1 }, pat5);
      mk("rect", { x: x0 - 4000, y: y0 - 4000, width: W + 8000, height: H + 8000, fill: "url(#fg-grid5)", class: "bg" }, svg);
      for (let j = 0; j <= maxS && !routes; j++) {      // sub-filter band label, under its accumulator row (book grid only)
        const acc = nodes.filter((n) => n.s === j && n.row === "a");
        if (!acc.length) continue;
        const ax = acc.reduce((a, n) => a + n.x, 0) / acc.length, ay = Math.max(...acc.map((n) => n.y));
        const t = mk("text", { x: ax, y: ay + (opts.val ? 44 : 30), class: "lbl small", "text-anchor": "middle", fill: "#8a877d" }, svg);
        t.textContent = subLabels && subLabels[j] ? subLabels[j] : `sub-filter ${j}`;
      }
      const E = mk("g", {}, svg), L = mk("g", {}, svg), Hg = mk("g", {}, svg), Nd = mk("g", {}, svg);  // Hg: click targets of edges, above labels and arrows
      // orthogonal routing: fan-out from an input/pre-addition leaves on a bus column of its own; a merge into a post-addition
      // or output arrives on a bus column per (target, source). Gains and delays are written on the vertical run.
      for (const e of edges) {
        const s = by[e.from], oa = outAdd(by[e.to]), ek = e.from + ">" + e.to, R = routes && routes[ek];
        const d = tgt(e);
        let pts;
        if (R && R.pts && R.pts.length > 1) pts = R.pts.map((q) => q.slice());
        else if (RT) { pts = RT.routes[ek].map((q) => q.slice()); const pp = prefPts(e); if (prefDot[ek] && JSON.stringify(pp) === JSON.stringify(pts)) dots.push(prefDot[ek]); }
        else pts = prefPts(e);
        const P = pts.map((q) => q.slice());
        if (!(R && R.pts)) {   // grid routes start and end at node centres: stop them at the node symbols
          const rS = s.op ? 7 : isAdd(s) ? 11 : 0, rD = oa || isAdd(d) ? 11 : d.op ? 7 : 0;
          const sh = (i, j, r) => { const dx = P[j][0] - P[i][0], dy = P[j][1] - P[i][1], l = Math.hypot(dx, dy) || 1; P[i][0] += dx / l * r; P[i][1] += dy / l * r; };
          sh(0, 1, rS); sh(P.length - 1, P.length - 2, rD);
        }
        const onCP = opts.cp && opts.cp.edges.has(ek), isSel = opts.selEdges && opts.selEdges.has(ek);
        const dPath = "M" + P.map((q) => q.join(" ")).join(" L");
        if (isSel) mk("path", { d: dPath, fill: "none", stroke: "#e07b00", "stroke-width": 9, "stroke-opacity": 0.45 }, E);
        mk("path", { d: dPath, class: "edge", "data-hl": "e:" + ek, "data-role": "wire", "data-ref": ek, ...(onCP ? { style: "stroke:#d0312d;stroke-width:3" } : {}) }, E);
        if (opts.onEdge) { const hit = mk("path", { d: dPath, fill: "none", stroke: "transparent", "stroke-width": 12, style: "cursor:pointer;pointer-events:stroke", class: "ehit" }, Hg);
          mk("title", {}, hit).textContent = `${e.from} → ${e.to}${e.delay ? `, ${e.delay} delay(s)` : ""}: click to ${isSel ? "remove from" : "add to"} the cutset`;
          hit.addEventListener("pointerdown", (ev) => ev.stopPropagation());
          hit.addEventListener("click", (ev) => { ev.stopPropagation(); opts.onEdge(e); }); }
        // the symbols on this branch, in signal order, from the one netlist (DrawKit.edgeComps): multiplier triangle(s), D boxes
        const comps = KD ? (R && R.comps ? R.comps.filter((c) => c.kind !== "label") : KD.placeOnRoute(pts, KD.edgeComps(e, mode, mids, edges))) : [];
        const labC = R && R.comps ? R.comps.find((c) => c.kind === "label") : null;
        // the gain shown for the second stage of a split multiplier is the one of its first stage (one multiplication, two parts)
        const e1 = e.stage === 2 ? edges.find((x) => x.to === e.from && x.stage === 1) : null;
        const gtxt = (x) => (String(x.gain) === "1" && x.multiplier !== true ? "" : String(x.gain).replace(/^\((.*)\)$/, "$1").replace(/([habcd])(\d+)/g, (_, c, k) => c + sub(k)).replace(/\+ [−-]/g, "− ").replace(/^-1$/, "−1"));
        const g = e1 ? gtxt(e1) : gtxt(e), part = e.stage ? (e.stage === 1 ? "①" : "②") : "";
        for (const c of comps) {
          if (c.kind === "mult") {
            mk("path", { d: "M -12 -11 L 12 0 L -12 11 Z", class: "box", "data-hl": `×(${e.from}→${e.to})`, "data-role": "mult", "data-op": c.op, "data-edge": ek, "data-stage": c.stage || 0,
              transform: `translate(${c.x},${c.y}) rotate(${c.ang})` }, E);
            // label: the coefficient, and ① / ② for the two stages of a split multiplier, beside the triangle
            const t = c.label || [g, part].filter(Boolean).join(" "); if (!t) continue;
            const a = c.ang * Math.PI / 180, vert = Math.abs(Math.sin(a)) > 0.7;
            mk("text", vert ? { x: c.x - 16, y: c.y + 5, class: "lbl it", "text-anchor": "end", "data-role": "label", "data-edge": ek }
              : { x: c.x, y: c.y - 16, class: "lbl it", "text-anchor": "middle", "data-role": "label", "data-edge": ek }, L).textContent = t;
          } else if (c.kind === "shift") {   // shifted wires: no gate, only a factor of two
            const bx = mk("g", { transform: `translate(${c.x},${c.y})` }, E), t = mk("title", {}, bx); t.textContent = `${c.txt}: the wires are shifted, no hardware`;
            mk("rect", { x: -14, y: -10, width: 28, height: 20, rx: 10, class: "box", "data-role": "shift", "data-edge": ek }, bx);
            mk("text", { x: 0, y: 5, class: "lbl small", "text-anchor": "middle" }, bx).textContent = c.txt;
          } else if (c.kind === "reg") {
            const a = c.ang * Math.PI / 180, vert = Math.abs(Math.sin(a)) > 0.7, w = vert ? 22 : 28, h = vert ? 28 : 22;   // the long side along the wire
            const bx = mk("g", { transform: `translate(${c.x},${c.y})` }, E);
            mk("rect", { x: -w / 2, y: -h / 2, width: w, height: h, class: "box", "data-role": "reg", "data-edge": ek, "data-n": c.n }, bx);
            mk("text", { x: 0, y: 5, class: "lbl small", "text-anchor": "middle" }, bx).textContent = c.n === 1 ? "D" : c.n + "D";
            if (opts.reg) { const r = opts.reg(e); if (r !== undefined) mk("text", vert ? { x: c.x + 18, y: c.y + 4, class: "val", "text-anchor": "start" } : { x: c.x, y: c.y + 24, class: "val", "text-anchor": "middle" }, L).textContent = `[${fmtV(r)}]`; }
          }
        }
        // a branch without symbols shows its direction with an arrowhead on its longest straight run
        let li = 0, ll = -1; for (let i = 0; i + 1 < P.length; i++) { const l = Math.hypot(P[i + 1][0] - P[i][0], P[i + 1][1] - P[i][1]); if (l > ll) { ll = l; li = i; } }
        const [[x1, y1], [x2, y2]] = [P[li], P[li + 1]];
        const len = Math.hypot(x2 - x1, y2 - y1) || 1, ux = (x2 - x1) / len, uy = (y2 - y1) / len, px = -uy, py = ux;
        const ang = Math.atan2(uy, ux) * 180 / Math.PI;
        const mx = labC ? labC.x : x1 + (x2 - x1) * 0.5, my = labC ? labC.y : y1 + (y2 - y1) * 0.5;
        if (!comps.length) mk("path", { d: "M 6 0 L -5 -4.5 L -5 4.5 Z", class: "arrow", transform: `translate(${mx},${my}) rotate(${labC ? labC.ang || 0 : ang})` }, E);
        // block diagram: a branch with gain −1 and no multiplier is subtracted; the minus sign stands where it enters the adder
        if (block && !comps.some((c) => c.kind === "mult") && Number(e.gain) === -1) {
          const [a, b] = [P[P.length - 2], P[P.length - 1]], l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, vx = (b[0] - a[0]) / l, vy = (b[1] - a[1]) / l, sd = vx >= 0 ? 1 : -1;
          mk("text", { x: b[0] - vx * 9 + vy * 9 * sd, y: b[1] - vy * 9 - vx * 9 * sd + 5, class: "lbl", "font-weight": 700, "text-anchor": "middle", "data-role": "sign", "data-edge": ek }, L).textContent = "−"; }
        if (block) continue;
        // SFG: gain, ① / ② and z⁻ʷ written beside the branch
        const txt = KD ? KD.sfgLabel(e, edges) : "";
        if (opts.reg && e.delay) { const r = opts.reg(e); if (r !== undefined) mk("text", { x: mx, y: my + 20, class: "val", "text-anchor": "middle" }, L).textContent = `[${fmtV(r)}]`; }
        if (!txt) continue;
        const vert = !labC && Math.abs(px) > 0.7, side = (py < 0 || (Math.abs(py) < 1e-6 && px < 0)) ? 1 : -1;
        const t = mk("text", labC ? { x: mx, y: my - 9, class: "lbl it" + (txt.length > 6 ? " small" : ""), "text-anchor": "middle" }
          : { x: vert ? mx - 8 : mx + px * 16 * side, y: vert ? my + 5 : my + py * 16 * side + 5, class: "lbl it" + (txt.length > 6 ? " small" : ""), "text-anchor": vert ? "end" : "middle" }, L);
        t.textContent = txt;
      }
      for (const [x, y] of dots) mk("circle", { cx: x, cy: y, r: 2.6, fill: "#111" }, E);
      for (const n of nodes) if (outAdd(n)) {      // the output's adder and the wire from it to the terminal
        const [ax, ay] = oaAt(n), onCP = opts.cp && opts.cp.nodes.has(n.id), Ro = routes && routes["oa>" + n.id];
        const stub = Ro && Ro.pts ? "M" + Ro.pts.map((q) => q.join(" ")).join(" L") : `M ${ax + 11} ${ay} L ${n.x - 7} ${n.y}`;
        mk("path", { d: stub, class: "edge", ...(onCP ? { style: "stroke:#d0312d;stroke-width:3" } : {}) }, E);
        const g = mk("g", { transform: `translate(${ax},${ay})`, "data-hl": n.id }, E);
        mk("circle", { r: 11, fill: "#fff", stroke: onCP ? "#d0312d" : "#111", "stroke-width": onCP ? 2.4 : 1.4, "data-role": "adder", "data-ref": n.id, "data-k": indeg[n.id], "data-out": 1 }, g);
        mk("path", { d: "M -5 0 H 5 M 0 -5 V 5", stroke: "#111", "stroke-width": 1.4 }, g);
        mk("title", {}, g).textContent = `adder: ${n.id} is the sum of its ${indeg[n.id]} incoming branches`;
      }
      for (const n of nodes) {
        const g = mk("g", { class: "n", "data-hl": n.id, transform: `translate(${n.x},${n.y})`, style: "cursor:grab" }, Nd);
        mk("circle", { r: 14, fill: "transparent" }, g);
        if (n.op) {
          mk("circle", { r: 7, class: "ring", "data-role": "node", "data-ref": n.id }, g);
          const lab = portLabel(n);
          const t = mk("text", { x: n.op === "input" ? -14 : 14, y: 5, class: "lbl it", "text-anchor": n.op === "input" ? "end" : "start", "data-role": "label", "data-ref": n.id }, g); t.textContent = lab;
        } else if (isAdd(n)) {
          mk("circle", { r: 11, class: "ring", "data-role": "node", "data-ref": n.id, "data-adder": indeg[n.id], ...(opts.cp && opts.cp.nodes.has(n.id) ? { style: "stroke:#d0312d;stroke-width:2.4" } : {}) }, g);
          mk("path", { d: "M -5 0 H 5 M 0 -5 V 5", stroke: "#111", "stroke-width": 1.4 }, g);
        } else {
          mk("circle", { r: opts.cp && opts.cp.nodes.has(n.id) ? 5 : 4, class: "dot", "data-role": "node", "data-ref": n.id, ...(opts.cp && opts.cp.nodes.has(n.id) ? { style: "fill:#d0312d" } : {}) }, g);
          if (n.s === undefined && !opts.val && !n.split_of) { const t = mk("text", { x: 8, y: -10, class: "lbl small it" }, g); t.textContent = n.id; }
        }
        if (opts.val) {
          const v = opts.val(n.id);
          const t = mk("text", n.op ? { x: n.op === "input" ? -14 : 14, y: 22, class: "val", "text-anchor": n.op === "input" ? "end" : "start" }
            : { x: isAdd(n) ? 13 : 8, y: n.row === "a" || isAdd(n) ? 22 : -10, class: "val" }, g);
          t.textContent = (n.op ? "= " : "") + fmtV(v);
        }
        if (opts.nodeTag && opts.nodeTag(n.id)) { const tg = opts.nodeTag(n.id);
          mk("rect", { x: 9, y: 6, width: tg.length * 7 + 8, height: 16, rx: 3, fill: "#fff3d6", stroke: "#e07b00" }, g);
          mk("text", { x: 13, y: 18, class: "lbl small", fill: "#9a5200" }, g).textContent = tg; }
        mk("title", {}, g).textContent = n.op ? `${n.op} node "${n.id}"${n.op === "input" && /^y/.test(n.id) ? " (transposition swaps input and output: the old output node is now the input)" : ""}` : n.s !== undefined ? `${n.id}: sub-filter ${n.s}, ${n.row === "t" ? "tap (delay-line) node" : "accumulator"} ${n.k}` : n.id;
        g.addEventListener("pointerdown", (ev) => {
          ev.preventDefault(); ev.stopPropagation();
          const pt = svg.createSVGPoint(), M = svg.getScreenCTM().inverse();
          const move = (e2) => { pt.x = e2.clientX; pt.y = e2.clientY; const q = pt.matrixTransform(M); n.x = snap(q.x); n.y = snap(q.y); g.setAttribute("transform", `translate(${n.x},${n.y})`); };
          const x0 = n.x, y0 = n.y;
          const up = () => { window.removeEventListener("pointermove", move); window.removeEventListener("pointerup", up); pos[n.id] = [n.x, n.y]; if (opts.pos) opts.pos[n.id] = [n.x, n.y];
            if (opts.pos && (n.x !== x0 || n.y !== y0)) Object.defineProperty(opts.pos, "__dragged", { value: true, configurable: true });
            // a moved node keeps no precomputed (ELK) route: its wires are routed again from the new place
            if (routes && (n.x !== x0 || n.y !== y0)) { for (const k of Object.keys(routes)) { const [a, b] = k.split(">"); if (a === n.id || b === n.id || (a === "oa" && b === n.id)) delete routes[k]; }
              if (oaX[n.id]) delete oaX[n.id]; }
            if (opts.onNode && n.x === x0 && n.y === y0) opts.onNode(n.id); draw(); };
          window.addEventListener("pointermove", move); window.addEventListener("pointerup", up);
        });
      }
    };
    if (opts.view) svgPanZoom(svg, opts.view, "g.n");
    draw();
    return { nodes, audit: () => auditDrawing(svg, graph, mode, opts.values) };
  }


  /** Book-style grid positions for the FIR family the KB generates (direct / transposed form and anything pipelined,
   *  retimed or unfolded from it): tap node t_i over accumulator a_i in column i, one band per unfolded phase j
   *  (names t{i}_{j}), columns mirrored for a transposed graph (its input is the old output y). null if names differ. */
  function firPositions(graph) {
    const splits = graph.nodes.filter((n) => n.split_of);
    const RE = /^([ta])(\d+)(?:_(\d+))?$/, IO = /^([xy])_?(\d+)?$/, DX = 100, ROW = 80, BAND = 200, X0 = 100, Y0 = 60;
    const inner = graph.nodes.filter((n) => n.op !== "input" && n.op !== "output" && !n.split_of);
    if (!inner.length || !inner.every((n) => RE.test(n.id))) return null;
    const io = graph.nodes.filter((n) => n.op === "input" || n.op === "output");
    if (!io.every((n) => IO.test(n.id))) return null;
    const N = 1 + Math.max(...inner.map((n) => +RE.exec(n.id)[2]));
    const transposed = io.some((n) => n.op === "input" && n.id[0] === "y");
    const col = (i) => (transposed ? N - 1 - i : i), pos = {};
    for (const n of inner) { const [, r, i, j] = RE.exec(n.id); pos[n.id] = [X0 + col(+i) * DX, Y0 + (+j || 0) * BAND + (r === "a" ? ROW : 0)]; }
    for (const n of io) {
      const [, r, j] = IO.exec(n.id), band = Y0 + (+j || 0) * BAND;
      // x sits by the tap row, y by the accumulator row; whichever is the input goes on the left
      pos[n.id] = [n.op === "input" ? X0 - DX : X0 + N * DX, band + (r === "y" ? ROW : 0)];
    }
    // a split multiplier (fine-grain pipelining): the generic step makes room for it (DrawKit.placeSplits)
    if (splits.length && !window.DrawKit.placeSplits(pos, graph)) return null;
    return pos;
  }

  /** Book-style grid for the direct-form-II IIR family (iirGraphJS and what retiming, pipelining, transposition and unfolding
   *  make of it), as the book draws direct form II: the loop adder w with the feedback accumulators s_k stacked under it
   *  (left column), the branch point d_0 and the delay line d_k (middle), the feed-forward accumulators v_k (right column),
   *  so every edge is a straight horizontal or vertical wire; mirrored when transposed; unfolded copies _j in bands. */
  function iirPositions(graph) {
    const splits = graph.nodes.filter((n) => n.split_of);
    const RE = /^(p\d+[dv]|w|[dsv])(\d*)(?:_(\d+))?$/, IO = /^([xy])(?:_(\d+))?$/, DX = 110, ROW = 90, X0 = 100, Y0 = 60;
    const inner = graph.nodes.filter((n) => n.op !== "input" && n.op !== "output" && !n.split_of);
    if (!inner.length || !inner.some((n) => /^w(_\d+)?$/.test(n.id)) || !inner.every((n) => RE.test(n.id) && (RE.exec(n.id)[1] === "w") === !RE.exec(n.id)[2])) return null;
    const io = graph.nodes.filter((n) => n.op === "input" || n.op === "output");
    if (!io.every((n) => IO.test(n.id))) return null;
    const P = Math.max(0, ...inner.map((n) => +RE.exec(n.id)[2] || 0)), BAND = (P + 1) * ROW + 70;
    const transposed = io.some((n) => n.op === "input" && n.id[0] === "y");
    // look-ahead sections (app/lookahead.py): each has a delay line p<i>d and accumulators p<i>v, two more columns to the right
    const S = Math.max(0, ...inner.map((n) => +(/^p(\d+)/.exec(n.id) || [0, 0])[1])), LAST = 4 + 2 * S, pos = {};
    const col = (id) => { const [, r] = RE.exec(id), p = /^p(\d+)([dv])$/.exec(r); return p ? 2 + 2 * +p[1] + (p[2] === "v") : { s: 1, w: 1, d: 2, v: 3 }[r]; };
    // a column gap is as wide as the longest coefficient written over it (a₁² + 2a₂)
    const gap = Array(LAST).fill(DX), at = [0];
    for (const e of graph.edges) if (RE.test(e.from) && RE.test(e.to) && window.DrawKit.isMult(e)) {
      const a = col(e.from), b = col(e.to), w = [...window.DrawKit.multLabel(e, graph.edges)].length * 10 + 40;
      if (Math.abs(a - b) === 1) gap[Math.min(a, b)] = Math.max(gap[Math.min(a, b)], Math.ceil(w / 20) * 20); }
    gap.forEach((w, i) => at.push(at[i] + w));
    const X = (c) => X0 + (transposed ? at[LAST] - at[c] : at[c]);
    for (const n of inner) { const [, , k, j] = RE.exec(n.id); pos[n.id] = [X(col(n.id)), Y0 + (+j || 0) * BAND + (+k || 0) * ROW]; }
    for (const n of io) { const [, r, j] = IO.exec(n.id); pos[n.id] = [X(r === "x" ? 0 : LAST), Y0 + (+j || 0) * BAND]; }
    if (splits.length && !window.DrawKit.placeSplits(pos, graph)) return null;
    return pos;
  }

  /** DFG as in the book: only operations (× and +) and I/O remain; a branch point or single-input node of the SFG
   *  (t_i, a_0, ...) is contracted into its edges, adding up their delays. */
  function contractDFG(d) {
    let nodes = d.nodes.slice(), edges = d.edges.map((e) => ({ ...e, delay: e.delay || 0 }));
    for (const v of d.nodes) {
      if (v.op !== "node") continue;
      const ins = edges.filter((e) => e.to === v.id), outs = edges.filter((e) => e.from === v.id);
      if (ins.length !== 1) continue;
      const [i] = ins;
      edges = edges.filter((e) => e !== i && e.from !== v.id).concat(outs.map((o) => ({ from: i.from, to: o.to, delay: i.delay + o.delay })));
      nodes = nodes.filter((n) => n !== v);
    }
    return { kind: "dfg", nodes, edges };
  }

  /** Pan (drag the background) and zoom (wheel) on an SVG by editing its viewBox; the state is kept in `view` {x, y, w, h}. */
  function svgPanZoom(svg, view, skip) {
    svg.style.touchAction = "none";
    const cur = () => { const b = svg.viewBox.baseVal; return { x: b.x, y: b.y, w: b.width, h: b.height }; };
    const setV = (v) => { Object.assign(view, v); svg.setAttribute("viewBox", `${view.x} ${view.y} ${view.w} ${view.h}`); };
    svg.addEventListener("wheel", (ev) => {
      ev.preventDefault();
      const v = cur(), r = svg.getBoundingClientRect(), f = ev.deltaY > 0 ? 1.15 : 1 / 1.15;
      const fx = (ev.clientX - r.left) / r.width, fy = (ev.clientY - r.top) / r.height;
      setV({ x: v.x + v.w * fx * (1 - f), y: v.y + v.h * fy * (1 - f), w: v.w * f, h: v.h * f });
    }, { passive: false });
    svg.addEventListener("pointerdown", (ev) => {
      if (skip && ev.target.closest(skip)) return;
      const v0 = cur(), r = svg.getBoundingClientRect(), sx = v0.w / r.width, X0 = ev.clientX, Y0p = ev.clientY;
      svg.style.cursor = "grabbing";
      const move = (e2) => setV({ x: v0.x - (e2.clientX - X0) * sx, y: v0.y - (e2.clientY - Y0p) * sx, w: v0.w, h: v0.h });
      const up = () => { svg.style.cursor = ""; window.removeEventListener("pointermove", move); window.removeEventListener("pointerup", up); };
      window.addEventListener("pointermove", move); window.addEventListener("pointerup", up);
    });
    svg._zoom = (f) => { const v = cur(); setV({ x: v.x + v.w * (1 - f) / 2, y: v.y + v.h * (1 - f) / 2, w: v.w * f, h: v.h * f }); };
  }

  /** A graph view with its own toolbar: SFG | block diagram | DFG, grid or ELK layout, pan/zoom, fit, critical path.
   *  Used by the run viewer (X15) and the Graph analyzer (F4). State lives on `wrap._gv` so it survives redraws. */
  async function graphView(wrap, graph, o = {}) {
    const GM = window.GraphMetrics;
    const isFolded = graph.kind === "folded", isDFG = graph.kind === "dfg";
    const st = wrap._gv && wrap._gv.graph === graph ? wrap._gv : (wrap._gv = { graph, mode: isDFG ? "dfg" : (wrap._gv && wrap._gv.mode) || "sfg", lay: (wrap._gv && wrap._gv.lay) || "grid", pos: {}, view: {}, cp: true });
    // o.ctl = {mode, lay, cp}: the view is driven from outside (the Explorer's View ribbon), so the toolbar is hidden
    if (o.ctl) { const c = o.ctl; if (st.lay !== c.lay) { st.pos = {}; st.view = {}; } if (st.mode !== c.mode) { st.view = {}; if (st.lay === "elk" || st.routes) st.pos = {}; } st.mode = c.mode; st.lay = c.lay; st.cp = c.cp; }
    if (isDFG) st.mode = "dfg";
    if (isFolded && !o.ctl && st.mode === "sfg") st.mode = "block";
    const big = graph.nodes.length > 420;
    const ffaLay = graph.nodes.some((n) => /^s\d+[ta]\d+$/.test(n.id)), firPos = ffaLay ? null : firPositions(graph) || iirPositions(graph);
    const flowLay = !ffaLay && !firPos && !!window.DrawKit && window.DrawKit.hasFlow(graph);   // transforms (DCT): columns and rows given with the graph
    const bookLay = ffaLay || !!firPos || flowLay;  // fast-FIR structures, the FIR family and the direct-form-II IIR family have a book-style grid layout
    const btn = (cls, v, cur, lab, tip, dis) => `<button class="${cls}${v === cur ? " on" : ""}" data-v="${v}" title="${esc(tip)}"${dis ? " disabled" : ""}>${lab}</button>`;
    wrap.innerHTML = `<div class="sfg-wrap">${o.ctl ? "" : `<div class="sfg-toolbar">
        <span class="muted small">view</span>
        ${btn("gv-mode", "sfg", st.mode, "SFG", "Signal-flow graph (Parhi §1.4.2): gains on branches, z⁻¹ on delayed branches", isDFG)}
        ${btn("gv-mode", "block", st.mode, "Block diagram", "Block diagram (Parhi §1.4.1): multipliers, adders and D registers", isDFG)}
        ${btn("gv-mode", "dfg", st.mode, "DFG", "Data-flow graph (Parhi §1.4.3): nodes are the operations only (× with its coefficient, + adders); branch points are folded into the edges, which carry the delays")}
        <span class="sep"></span>
        ${bookLay ? btn("gv-lay", "grid", st.lay, "Grid (book style)", "Book-style layout on a snap grid (taps over accumulators, as Fig. 1.22 and 3.18)", st.mode === "dfg") : ""}
        ${btn("gv-lay", "elk", bookLay ? st.lay : "elk", bookLay ? "Auto-layout (ELK)" : "Reset layout", "Layered layout (Eclipse Layout Kernel) snapped to the grid", st.mode === "dfg")}
        <span class="sep"></span>
        <button class="gv-zin" title="Zoom in">＋</button><button class="gv-zout" title="Zoom out">－</button><button class="gv-fit" title="Fit the whole graph">Fit</button>
        <label title="Longest zero-delay path at T_M = 2, T_A = 1 u.t."><input class="gv-cp" type="checkbox"${st.cp ? " checked" : ""}> critical path<span class="gv-cpv"></span></label>
        <span class="muted small">drag the background to pan, wheel or ＋/－ to zoom${st.mode !== "dfg" ? ", drag nodes to move them" : ""}</span>
      </div>`}${big ? `<p class="muted" style="padding:8px">${graph.nodes.length} nodes: too large to draw; download the JSON instead.</p>` : '<svg class="gv-svg sfg" style="display:block;margin:auto;min-height:220px"></svg>'}</div>`;
    const redraw = () => graphView(wrap, graph, o);
    st.bookLay = bookLay; wrap._gvRedraw = redraw;
    if (!o.ctl) {
    wrap.querySelectorAll(".gv-mode").forEach((b) => (b.onclick = () => { st.mode = b.dataset.v; st.view = {}; if (st.routes) st.pos = {}; redraw(); }));
    wrap.querySelectorAll(".gv-lay").forEach((b) => (b.onclick = () => { st.lay = b.dataset.v; st.pos = {}; st.view = {}; redraw(); }));
    wrap.querySelector(".gv-fit").onclick = () => { st.view = {}; redraw(); };
    wrap.querySelector(".gv-cp").onchange = (e) => { st.cp = e.target.checked; redraw(); };
    }
    if (big) return;
    const svg = wrap.querySelector(".gv-svg");
    if (!o.ctl) {
      wrap.querySelector(".gv-zin").onclick = () => svg._zoom && svg._zoom(1 / 1.3);
      wrap.querySelector(".gv-zout").onclick = () => svg._zoom && svg._zoom(1.3);
    }
    if (!st.cpInfo) st.cpInfo = o.cpNodes ? { sets: cpSets(graph, o.cpNodes), path: o.cpNodes, value: o.cpValue } : await analyzeCP(graph, o.tp);
    if (st.cpInfo.value !== undefined && wrap.querySelector(".gv-cpv")) wrap.querySelector(".gv-cpv").textContent = ` = ${st.cpInfo.value} u.t.`;
    if (isFolded) {
      // block diagram: the folded datapath as in Parhi Fig. 6.4 (units, register chains, switches with their times);
      // SFG / DFG: the unit graph with the folded edges (D_F registers, switch time)
      if (st.mode === "block") await drawFoldedBlock(svg, graph, { frame: o.ctl ? o.ctl.frame !== false : true, base: o.base, diff: !!o.prev });
      else await drawGraph(svg, contractDFG(graph), {});
      if (st.view.w) svg.setAttribute("viewBox", `${st.view.x} ${st.view.y} ${st.view.w} ${st.view.h}`);
      svgPanZoom(svg, st.view);
      if (o.note) { const p = document.createElement("p"); p.className = "muted small"; p.style.padding = "0 10px"; p.textContent = o.note; wrap.querySelector(".sfg-wrap").appendChild(p); }
      return;
    }
    if (st.mode === "dfg") {
      const d = contractDFG(isDFG ? graph : GM.toDFG(graph));
      await drawGraph(svg, d, { cp: st.cp ? new Set(st.cpInfo.path || []) : null });
      markAdded(svg, graph, o.prev);
      if (st.view.w) svg.setAttribute("viewBox", `${st.view.x} ${st.view.y} ${st.view.w} ${st.view.h}`);
      svgPanZoom(svg, st.view);
      return;
    }
    let noFlow = false;
    if (!Object.keys(st.pos).length) {
      st.routes = null; st.oaX = null;
      const F = flowLay && st.lay !== "elk" ? window.DrawKit.flowLayout(graph, st.mode === "block" ? "block" : "sfg") : null;
      noFlow = flowLay && st.lay !== "elk" && !F;
      // ELK lays out the drawing itself (symbols as boxes, orthogonal wires), through the same DrawKit netlist as the grid
      if (F || noFlow || st.lay === "elk" || !bookLay) { const L = F || await window.DrawKit.elkLayout(graph, st.mode === "block" ? "block" : "sfg", window.ELK); Object.assign(st.pos, L.pos); st.routes = L.routes; st.oaX = L.oaX;
        Object.defineProperty(st.pos, "__laid", { value: true, configurable: true }); }
      else if (firPos) Object.assign(st.pos, firPos);
    }
    const gridOpts = () => ({ mode: st.mode, pos: st.pos, routes: st.routes, oaX: st.oaX, view: st.view, cp: st.cp ? st.cpInfo.sets : null, values: st.cpInfo.values, ...(o.extra || {}), ...(o.pick || {}) });
    let drawn = drawGridSFG(svg, graph, [], gridOpts()), fellBack = noFlow;
    // the book grid of a family cannot always be routed cleanly (e.g. a nested 4-parallel FFA with 9 sub-filters): rather
    // than draw a wire through a register, lay this graph out with ELK (same netlist, same audit) and say so
    if (!st.routes && svg._route && svg._route.failed.length && !(st.pos && st.pos.__dragged)) {
      for (const k of Object.keys(st.pos)) delete st.pos[k];
      const L = await window.DrawKit.elkLayout(graph, st.mode === "block" ? "block" : "sfg", window.ELK); Object.assign(st.pos, L.pos); st.routes = L.routes; st.oaX = L.oaX;
      Object.defineProperty(st.pos, "__laid", { value: true, configurable: true });
      drawn = drawGridSFG(svg, graph, [], gridOpts()); fellBack = true;
    }
    markAdded(svg, graph, o.prev);
    showAudit(wrap, drawn.audit());
    if (o.note) { const p = document.createElement("p"); p.className = "muted small"; p.style.padding = "0 10px"; p.textContent = o.note; wrap.querySelector(".sfg-wrap").appendChild(p); }
    if (fellBack) { const p = document.createElement("p"); p.className = "muted small gv-fallback"; p.style.padding = "0 10px";
      p.textContent = "The book-style grid has no clean route for every wire of this graph, so it is drawn with the auto layout (ELK)."; wrap.querySelector(".sfg-wrap").appendChild(p); }
    // the critical path spelled out with each operation's time (T_M = 2, T_A = 1 u.t.), so the number can be checked by hand
    const path = st.cpInfo.path || [];
    if (st.cp && path.length) {
      const indeg = {}; graph.edges.forEach((e) => { if (!e.delay) indeg[e.to] = (indeg[e.to] || 0) + 1; });
      const allIn = {}; graph.edges.forEach((e) => { allIn[e.to] = (allIn[e.to] || 0) + 1; });
      let tot = 0;
      const ins = graph.nodes.filter((x) => x.op === "input"), outs = graph.nodes.filter((x) => x.op === "output");
      const parts = path.map((q) => { const m = /^×\((.+)→(.+?)\)(#\d+)?$/.exec(q);
        if (m) { const e = graph.edges.find((x) => x.from === m[1] && x.to === m[2]), t = e && e.time != null ? +e.time : (o.tp ? +o.tp.t_mult : 2); tot += t;
          return `× ${esc(String(e ? e.gain : "?"))}${e && e.stage ? " ①" : ""} <span class="muted">(${t})</span>`; }
        const m2 = /^×₂\((.+)→(.+?)\)$/.exec(q);
        if (m2) { const e = graph.edges.find((x) => x.from === m2[1] && x.to === m2[2]), t = e && e.time != null ? +e.time : 0; tot += t; return `× ② <span class="muted">(${t})</span>`; }
        const k = allIn[q] || 0, ta = o.tp ? +o.tp.t_add : 1, nd = graph.nodes.find((x) => x.id === q), op = nd && nd.op;
        // I/O ports are path ends (p. 31-32), labelled by role; an output that sums k branches is also k − 1 adders
        const nm = op === "input" ? (ins.length > 1 ? `input ${esc(q)}` : graph.mult ? "a" : "x(n)") : op === "output" ? (outs.length > 1 ? `output ${esc(q)}` : graph.mult ? "p" : "y(n)") : esc(q);
        if (k >= 2) { tot += (k - 1) * ta; return `${nm} <span class="muted">(+${k > 2 ? `×${k - 1}` : ""}, ${(k - 1) * ta})</span>`; } return nm; });
      const p = document.createElement("p"); p.className = "small"; p.style.padding = "0 10px 6px";
      p.innerHTML = `<span style="color:#d0312d">critical path</span>: ${parts.join(" → ")} = <b>${tot} u.t.</b> <span class="muted">(times in brackets; a multiplier sits on its branch, so the red path starts at the branch's source node)</span>`;
      wrap.querySelector(".sfg-wrap").appendChild(p);
    }
  }

  /** Read a drawing back from its SVG (every symbol carries data-role) and check it against the graph, the DFG of the
   *  metrics and the analyzer's numbers (DrawKit.audit). Geometry is read from the rendered SVG (getBBox), so what is
   *  checked is what the user sees. Returns null when the drawing kit is not loaded. */
  function auditDrawing(svg, graph, mode, values) {
    const KD = window.DrawKit, GM = window.GraphMetrics; if (!KD || !GM) return null;
    const ctm = svg.getScreenCTM && svg.getScreenCTM(), geo = !!ctm && svg.getBoundingClientRect().width > 0, Mi = geo ? ctm.inverse() : null;
    const bbox = (el) => { if (!geo) return null; const b = el.getBBox(), m = Mi.multiply(el.getScreenCTM());
      const c = [[b.x, b.y], [b.x + b.width, b.y], [b.x, b.y + b.height], [b.x + b.width, b.y + b.height]].map(([x, y]) => [m.a * x + m.c * y + m.e, m.b * x + m.d * y + m.f]);
      return [Math.min(...c.map((q) => q[0])), Math.min(...c.map((q) => q[1])), Math.max(...c.map((q) => q[0])), Math.max(...c.map((q) => q[1]))]; };
    const items = [];
    svg.querySelectorAll("[data-role]").forEach((el) => {
      const d = el.dataset, it = { role: d.role, ref: d.ref };
      if (d.role === "wire") it.pts = (el.getAttribute("d") || "").replace(/^M/, "").split("L").map((q) => q.trim().split(/\s+/).map(Number));
      else it.box = bbox(el);
      if (d.role === "mult") Object.assign(it, { op: d.op, edge: d.edge, stage: +d.stage || 0 });
      if (d.role === "reg") Object.assign(it, { edge: d.edge, n: +d.n });
      if (d.role === "label" || d.role === "shift") it.edge = d.edge;
      if (d.role === "sign") { it.edge = d.edge; if (it.box) { const [x0, y0, x1, y1] = it.box, m = (y0 + y1) / 2; it.box = [x0, m - 2, x1, m + 4]; } }
      if (d.role === "adder") Object.assign(it, { k: +d.k, out: true });
      items.push(it);
      if (d.adder) items.push({ role: "adder", ref: d.ref, k: +d.adder });   // this node's symbol is its adder
    });
    let dfg; try { dfg = GM.toDFG(graph); } catch (e) { return { ok: false, problems: ["graph does not convert to a DFG: " + e.message], counts: {} }; }
    const r = KD.audit(graph, mode === "block" ? "block" : "sfg", items, dfg, values);
    svg._audit = r; return r;
  }
  /** One line under the drawing: does it match the graph and the metrics one to one? (details on hover / expand) */
  function showAudit(wrap, r) {
    const host = wrap.querySelector(".sfg-wrap"); if (!host || !r) return;
    const old = host.querySelector(".gv-audit"); if (old) old.remove();
    const el = document.createElement("div"); el.className = "gv-audit small"; el.dataset.ok = r.ok ? "1" : "0";
    const c = r.counts || {};
    el.innerHTML = r.ok
      ? `<span style="color:#1f7a3a">✓ Drawing checked against the graph</span> <span class="muted">every node, branch, operator and register drawn exactly once, symbols on their own wires, nothing overlapping${c.mult !== undefined && c.adderSymbols !== undefined && c.mult + c.delays > 0 ? `; ${c.mult} multipliers${c.stage2 ? ` (${c.stage2} split in two stages)` : ""}, ${c.adders} additions, ${c.delays} delays, as the metrics` : ""}</span>`
      : `<details><summary style="color:#b3261e;cursor:pointer">⚠ Drawing does not match the graph (${r.problems.length} problem${r.problems.length === 1 ? "" : "s"}): do not trust this picture; the metrics come from the graph</summary><ul style="margin:4px 0">${r.problems.slice(0, 30).map((p) => `<li>${esc(p)}</li>`).join("")}</ul></details>`;
    el.style.padding = "0 10px 4px";
    host.insertBefore(el, host.querySelector("svg").nextSibling);
  }

  /** What the latest step added: nodes that are new, and edges that are new or whose delays / pipeline stage changed
      (marked by the data-hl keys the drawers put on nodes "id", edges "e:a>b" and multipliers "×(a→b)"). */
  function addedKeys(graph, prev) {
    if (!prev || prev.kind === "folded") return null;
    const pn = new Set(prev.nodes.map((n) => n.id)), pe = new Map(prev.edges.map((e) => [e.from + ">" + e.to, e])), K = new Set();
    // copy 0 of an unfolded / parallel node ("a1_0") is the original node; the other copies are new
    const nm = (id) => (pn.has(id) ? id : /_0$/.test(id) && pn.has(id.slice(0, -2)) ? id.slice(0, -2) : id);
    for (const n of graph.nodes) if (!pn.has(nm(n.id))) K.add(n.id);
    for (const e of graph.edges) { const q = pe.get(nm(e.from) + ">" + nm(e.to));
      if (!q) { K.add("e:" + e.from + ">" + e.to); K.add(`×(${e.from}→${e.to})`); }
      else if ((q.delay || 0) !== (e.delay || 0) || (q.stage || 0) !== (e.stage || 0) || !!q.delay_first !== !!e.delay_first) K.add("e:" + e.from + ">" + e.to); }
    return K;
  }
  function markAdded(svg, graph, prev) {
    const K = addedKeys(graph, prev); if (!K || !K.size) return;
    svg.querySelectorAll("[data-hl]").forEach((el) => { if (K.has(el.dataset.hl)) el.classList.add("added"); });
  }

  /** Critical path from the analyzer (details.critical_path_nodes, multipliers appear as "×(a→b)") → {nodes, edges} sets. */
  function cpSets(graph, path) {
    if (!path || !path.length) return null;
    const ids = new Set(graph.nodes.map((n) => n.id)), real = [];
    for (const q of path) { const m = /^×\((.+)→(.+)\)$/.exec(q); if (m) { real.push(m[1], m[2]); } else if (ids.has(q)) real.push(q); }
    const seq = real.filter((q, i) => q !== real[i - 1]), edges = new Set();
    for (let i = 0; i + 1 < seq.length; i++) if (graph.edges.some((e) => e.from === seq[i] && e.to === seq[i + 1] && !e.delay)) edges.add(seq[i] + ">" + seq[i + 1]);
    return { nodes: new Set(seq), edges };
  }
  async function analyzeCP(graph, tp) {
    try {
      const r = await (await fetch("/api/graph/analyze", { method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ graph, params: tp || { t_mult: 2, t_add: 1 } }) })).json();
      return { sets: cpSets(graph, r.details && r.details.critical_path_nodes), path: r.details && r.details.critical_path_nodes, value: r.values && r.values.critical_path, values: r.values };
    } catch (e) { return { sets: null }; }
  }

  /** ELK layered layout of a graph, snapped to the 20-unit grid: {id: [x, y]}. */
  async function elkPositions(graph) {
    const res = await new window.ELK().layout({ id: "g", layoutOptions: { "elk.algorithm": "layered", "elk.direction": "RIGHT",
      "elk.layered.spacing.nodeNodeBetweenLayers": "80", "elk.spacing.nodeNode": "50", "elk.layered.nodePlacement.strategy": "BRANDES_KOEPF" },
      children: graph.nodes.map((n) => ({ id: n.id, width: 24, height: 24 })),
      edges: graph.edges.map((e, i) => ({ id: "e" + i, sources: [e.from], targets: [e.to] })) });
    const snap = (v) => Math.round(v / 20) * 20;
    return Object.fromEntries(res.children.map((c) => [c.id, [snap(c.x + 60), snap(c.y + 60)]]));
  }

  // ---------------------------------------------------------------- 1.2 IIR: every catalogued transformation, valid or not on recursive graphs
  async function renderIirVerdicts(host) {
    const X = await (await fetch("static/transformations.json", { cache: "no-cache" })).json();
    const col = { valid: "#1f7a3a", "valid-restricted": "#9a6b00", invalid: "#b3261e", "not-applicable": "#b3261e", open: "#777" };
    host.innerHTML = `<p>Every transformation in the catalogue (<a href="#lean/xforms">Catalogue of all transformations</a>), checked on recursive (IIR) graphs. The semantics is
      <code>SFG.iirSig</code>: proved to be the unique solution of the node equations of any SFG without a delay-free loop
      (<code>iirSig_isSol</code>, <code>sol_unique</code>), and equal to the FIR semantics on acyclic graphs (<code>acyclic_response</code>).</p>
      <table class="mtab"><tr><th>transformation</th><th>on IIR</th><th>why</th><th>Lean</th></tr>
      ${X.transformations.filter((t) => t.iir).map((t) => `<tr><td><a href="#lean/xforms">${esc(t.name)}</a></td>
        <td><b style="color:${col[t.iir.verdict]}">${esc(t.iir.verdict)}</b></td><td>${esc(t.iir.note)}</td>
        <td><div class="fact"><code>${t.iir.lean.join(", ") || "—"}</code></div></td></tr>`).join("")}</table>
      <p class="muted">valid-restricted: valid only where the stated condition holds (outside loops / on feed-forward cutsets).</p>`;
  }

  // ---------------------------------------------------------------- X15: DSE run viewer (format dspkb-run)
  async function renderRuns(host) {
    const st = host._st || (host._st = { run: null, gen: null, sel: null, playing: null, file: null, sort: "cost", asc: true, frontOnly: false, verify: null });
    if (!st.run) {
      const idx = await (await fetch("static/runs/index.json", { cache: "no-cache" })).json().catch(() => ({ runs: [] }));
      st.index = idx.runs || [];
      st.file = st.file || (st.index[0] && st.index[0].file);
      if (st.file) st.run = await (await fetch("static/runs/" + st.file, { cache: "no-cache" })).json();
      st.verify = null;
    }
    const R = st.run;
    if (!R) { host.innerHTML = "<p>No run loaded.</p>"; return; }
    if (!host._X) [host._X, host._V] = await Promise.all([fetch("static/transformations.json").then((r) => r.json()), fetch("/api/version").then((r) => r.json()).catch(() => ({}))]);
    const X = host._X, V = host._V;
    const G = R.generations, last = G.length - 1;
    if (st.gen === null || st.gen > last) st.gen = last;
    const g = st.gen, byId = Object.fromEntries(R.candidates.map((c) => [c.id, c]));
    const seen = R.candidates.filter((c) => c.gen <= g);
    const front = new Set(G[g].front), best = G[g].best, prevFront = new Set(g ? G[g - 1].front : []);
    const sel = byId[st.sel] && byId[st.sel].gen <= g ? byId[st.sel] : byId[best];
    const KEYS = (R.objective && R.objective.keys) || Object.keys(R.candidates[0].objectives);
    const W8 = (R.objective && R.objective.weights) || Object.fromEntries(KEYS.map((k) => [k, 1]));
    const REF = (R.objective && R.objective.reference_values) || R.candidates[0].objectives;
    const SH = { mults: "M", adds: "A", regs: "R", io: "IO", mults_per_sample: "M/L", adds_per_sample: "A/L", regs_per_sample: "R/L", io_per_sample: "IO/L", cp_mults_per_sample: "cpM/L", cp_adds_per_sample: "cpA/L" };
    const sh = (k) => SH[k] || k;
    const o = (c) => c.objectives || {};
    const fmt = (v) => (v === undefined || v === null ? "—" : Number.isInteger(v) ? String(v) : (+v).toFixed(3).replace(/\.?0+$/, ""));
    const opName = (op) => (X.transformations.find((t) => t.id === op) || {}).name || op || "start";
    const opShort = (c) => !c.op ? "start (specification)" : c.op + (c.op === "pipeline" ? ` (${(c.params.edges || []).length} cut edges, k = ${c.params.k})` :
      c.op === "retime" ? ` r = ${Object.entries(c.params.r || {}).map(([k, v]) => `${k}:${v}`).join(", ")}` : Object.keys(c.params || {}).length ? " " + Object.values(c.params).join(", ") : "");
    const link = (id) => `<a href="#" data-pick="${id}">${id}</a>`;
    // dominance, recomputed here from the recorded objectives (DSP.PPA.IntrDominates on the run's keys)
    const le = (a, b) => KEYS.every((k) => o(a)[k] <= o(b)[k]), lt = (a, b) => KEYS.some((k) => o(a)[k] < o(b)[k]);
    const dom = (a, b) => le(a, b) && lt(a, b);
    const domBy = (c) => seen.filter((d) => d !== c && dom(d, c));
    const cost = (c) => KEYS.reduce((acc, k) => acc + (W8[k] ?? 1) * o(c)[k] / (REF[k] || 1), 0);
    // ---- plot
    const xv = (c) => (o(c).cp_mults_per_sample ?? 0) + (o(c).cp_adds_per_sample ?? 0), yv = (c) => (o(c).mults ?? 0) + (o(c).adds ?? 0) + (o(c).regs ?? 0);
    const sz = (c) => (o(c).regs_per_sample ?? 1);
    const all = R.candidates, xs = all.map(xv), ys = all.map(yv), ss = all.map(sz);
    const W = 600, H = 360, mL = 64, mB = 56, mT = 16, mR = 20, lo = (a) => Math.min(...a), hi = (a) => Math.max(...a);
    const px = (hi(xs) - lo(xs)) * 0.04 || 1, py = (hi(ys) - lo(ys)) * 0.06 || 1;
    const x0 = lo(xs) - px, x1 = hi(xs) + px, y0 = Math.max(0, lo(ys) - py), y1 = hi(ys) + py;
    const sx = (v) => mL + (W - mL - mR) * (x1 === x0 ? 0.5 : (v - x0) / (x1 - x0));
    const sy = (v) => H - mB - (H - mB - mT) * (y1 === y0 ? 0.5 : (v - y0) / (y1 - y0));
    const sr = (v) => 4 + 10 * Math.sqrt(v / Math.max(...ss, 1));
    const ticks = (a, b, n = 5) => Array.from({ length: n }, (_, i) => a + (b - a) * i / (n - 1));
    const svg = `<svg id="r-svg" width="${W + 230}" height="${H}" style="border:1px solid #ddd;background:#fff">
      ${ticks(x0, x1).map((t) => `<line x1="${sx(t)}" y1="${mT}" x2="${sx(t)}" y2="${H - mB}" stroke="#f0f0f0"/><text x="${sx(t)}" y="${H - mB + 14}" font-size="10" text-anchor="middle">${fmt(+t.toFixed(2))}</text>`).join("")}
      ${ticks(y0, y1).map((t) => `<line x1="${mL}" y1="${sy(t)}" x2="${W - mR}" y2="${sy(t)}" stroke="#f0f0f0"/><text x="${mL - 6}" y="${sy(t) + 3}" font-size="10" text-anchor="end">${Math.round(t)}</text>`).join("")}
      <line x1="${mL}" y1="${H - mB}" x2="${W - mR}" y2="${H - mB}" stroke="#444"/><line x1="${mL}" y1="${H - mB}" x2="${mL}" y2="${mT}" stroke="#444"/>
      <text x="${(W + mL) / 2}" y="${H - 18}" text-anchor="middle" font-size="12">critical-path operations per sample, (cpM + cpA)/L  → slower</text>
      <text x="16" y="${(H - mB) / 2}" text-anchor="middle" font-size="12" transform="rotate(-90 16 ${(H - mB) / 2})">resources M + A + R  → larger</text>
      ${seen.map((c) => { const isF = front.has(c.id), isNew = c.gen === g && g > 0, isB = c.id === best, isS = sel && c.id === sel.id;
        return `<circle data-id="${c.id}" cx="${sx(xv(c))}" cy="${sy(yv(c))}" r="${sr(sz(c))}" style="cursor:pointer"
          fill="${isF ? "#1f6fb2" : "#bbb"}" fill-opacity="${isF ? 0.45 : 0.2}" stroke="${isB ? "#1f7a3a" : isNew ? "#e07b00" : isF ? "#1f6fb2" : "#999"}"
          stroke-width="${isB ? 3 : isNew ? 2 : 1}" ${isS ? 'stroke-dasharray="3 2"' : ""}><title>${c.id} (${esc(opShort(c))})
M ${o(c).mults}, A ${o(c).adds}, R ${o(c).regs}, L ${c.intrinsics.par}; cp ops/sample ${fmt(xv(c))}; J ${fmt(cost(c))}${isF ? "; Pareto-optimal" : ""}</title></circle>`; }).join("")}
      ${sel ? `<circle cx="${sx(xv(sel))}" cy="${sy(yv(sel))}" r="${sr(sz(sel)) + 5}" fill="none" stroke="#000" stroke-dasharray="3 2"/>` : ""}
      <g transform="translate(${W + 8},20)" font-size="11">
        <text font-weight="bold">Legend</text>
        <circle cx="8" cy="18" r="6" fill="#1f6fb2" fill-opacity="0.45" stroke="#1f6fb2"/><text x="20" y="22">Pareto-optimal (all ${KEYS.length} objectives)</text>
        <circle cx="8" cy="38" r="6" fill="#bbb" fill-opacity="0.2" stroke="#999"/><text x="20" y="42">dominated design</text>
        <circle cx="8" cy="58" r="6" fill="none" stroke="#e07b00" stroke-width="2"/><text x="20" y="62">new in this generation</text>
        <circle cx="8" cy="78" r="6" fill="none" stroke="#1f7a3a" stroke-width="3"/><text x="20" y="82">best weighted cost J</text>
        <circle cx="8" cy="98" r="8" fill="none" stroke="#000" stroke-dasharray="3 2"/><text x="20" y="102">selected (details below)</text>
        <circle cx="8" cy="122" r="4" fill="#ddd"/><circle cx="28" cy="122" r="9" fill="#ddd"/><text x="42" y="126">size ∝ registers/sample</text>
        <text y="150" fill="#555">A 2-D view of ${KEYS.length} objectives:</text><text y="164" fill="#555">a dominated point can look</text><text y="178" fill="#555">"better" here. The table and</text><text y="192" fill="#555">"dominated by" column are exact.</text>
      </g></svg>`;
    // ---- table rows
    const rowsAll = seen.map((c) => ({ c, J: cost(c), db: domBy(c) }));
    const rows = (st.frontOnly ? rowsAll.filter((r) => front.has(r.c.id)) : rowsAll).slice();
    const sk = st.sort, sv = (r) => sk === "cost" ? r.J : sk === "id" ? +r.c.id.slice(1) : sk === "gen" ? r.c.gen : sk === "op" ? (r.c.op || "") : sk === "par" ? r.c.intrinsics.par : sk === "dom" ? r.db.length : o(r.c)[sk];
    rows.sort((a, b) => { const A = sv(a), B = sv(b); return (A < B ? -1 : A > B ? 1 : 0) * (st.asc ? 1 : -1); });
    const th = (k, lab, tip = "") => `<th data-sort="${k}" title="${esc(tip)}" style="cursor:pointer">${lab}${st.sort === k ? (st.asc ? " ▲" : " ▼") : ""}</th>`;
    const table = `<div style="overflow-x:auto;max-height:460px;overflow-y:auto;border:1px solid #eee"><table class="mtab" id="r-tab" style="font-size:12px">
      <tr>${th("id", "design")}${th("gen", "gen")}${th("op", "made by", "operator and parameters applied to the parent")}<th>parent</th>${th("par", "L", "degree of parallelism (samples per clock)")}
      ${KEYS.map((k) => th(k, sh(k), k)).join("")}${th("cost", "J", "weighted cost Σ w·o/ref, ref = " + R.candidates[0].id)}${th("dom", "status", "Pareto-optimal, or the designs that dominate it")}</tr>
      ${rows.map(({ c, J, db }) => `<tr${sel && c.id === sel.id ? ' style="background:#eef5ff"' : ""}><td>${link(c.id)}${c.id === best ? " ★" : ""}</td><td>${c.gen}</td><td>${esc(opShort(c))}</td><td>${c.parent ? link(c.parent) : "—"}</td><td>${c.intrinsics.par}</td>
        ${KEYS.map((k) => `<td>${fmt(o(c)[k])}</td>`).join("")}<td><b>${fmt(J)}</b></td>
        <td>${db.length ? `dominated by ${db.slice(0, 3).map((d) => link(d.id)).join(", ")}${db.length > 3 ? ` +${db.length - 3}` : ""}` : '<span style="color:#1f6fb2">Pareto ✓</span>'}</td></tr>`).join("")}</table></div>`;
    // ---- selected design: evidence
    const lineage = []; for (let c = sel; c; c = byId[c.parent]) lineage.unshift(c);
    const x = sel.intrinsics, an = sel.analysis || {};
    const calc = [["mults", "M", x.mults, "branches with gain ≠ 1 (SFG.multiplierCount)"], ["adds", "A", x.adds, "Σ (in-degree − 1) over nodes (SFG.adderCount)"],
      ["regs", "R", x.regs, "Σ delays on edges (SFG.delayCount)"], ["io", "IO", x.io, `inputs ${(an.inputs || []).length} + outputs ${(an.outputs || []).length}`],
      ["mults_per_sample", "M/L", `${x.mults}/${x.par}`], ["adds_per_sample", "A/L", `${x.adds}/${x.par}`], ["regs_per_sample", "R/L", `${x.regs}/${x.par}`],
      ["io_per_sample", "IO/L", `${x.io}/${x.par}`], ["cp_mults_per_sample", "cpM/L", `${x.cpM}/${x.par}`], ["cp_adds_per_sample", "cpA/L", `${x.cpA}/${x.par}`]];
    const db = domBy(sel), better = seen.filter((d) => d !== sel && lt(d, sel));
    const domEv = db.length ? (() => { const d = db[0]; return `<p><b>Dominated</b> by ${db.map((e) => link(e.id)).join(", ")}. Evidence for ${link(d.id)}: no worse in every objective and strictly better in at least one.</p>
        <table class="mtab"><tr><th>objective</th>${KEYS.map((k) => `<th>${sh(k)}</th>`).join("")}</tr><tr><td>${d.id}</td>${KEYS.map((k) => `<td>${fmt(o(d)[k])}</td>`).join("")}</tr>
        <tr><td>${sel.id}</td>${KEYS.map((k) => `<td>${fmt(o(sel)[k])}</td>`).join("")}</tr><tr><td></td>${KEYS.map((k) => `<td>${o(d)[k] < o(sel)[k] ? '<b style="color:#1f7a3a">&lt;</b>' : "="}</td>`).join("")}</tr></table>`; })()
      : `<p><b>Pareto-optimal</b> among the ${seen.length} designs up to generation ${g}: ${better.length} designs are better in some objective, and each of them is worse in another:</p>
        <table class="mtab" style="font-size:12px"><tr><th>design</th><th>better than ${sel.id} in</th><th>but worse in</th></tr>${better.slice(0, 8).map((d) => `<tr><td>${link(d.id)}</td>
        <td>${KEYS.filter((k) => o(d)[k] < o(sel)[k]).map(sh).join(", ")}</td><td>${KEYS.filter((k) => o(d)[k] > o(sel)[k]).map(sh).join(", ")}</td></tr>`).join("")}${better.length > 8 ? `<tr><td colspan="3" class="muted">… ${better.length - 8} more, all with a worse objective</td></tr>` : ""}</table>`;
    const flagOk = (front.has(sel.id) === !db.length);
    const detail = `<h4>Design ${sel.id}${sel.id === best ? " ★ best weighted cost" : ""} ${front.has(sel.id) ? '<span class="badge proved">Pareto-optimal</span>' : '<span class="badge planned">dominated</span>'}</h4>
      <p><b>How it was made</b> (each step checked by the KB before it was accepted; click a theorem to open its Lean source):</p>
      <table class="mtab" style="font-size:12px"><tr><th>step</th><th>operator</th><th>behaviour relation to the parent</th><th>validity checks</th><th>Lean theorems</th></tr>
      ${lineage.map((c) => `<tr><td>${link(c.id)}</td><td>${esc(opName(c.op))}<div class="muted">${esc(opShort(c))}</div></td><td>${esc(c.relation || "")}</td>
        <td>${(c.checks || []).map((k) => `<div title="${esc(k.detail)}">${k.ok ? "✓" : "✗"} ${esc(k.id)}</div>`).join("") || (c.op ? "—" : "specification")}</td>
        <td><div class="fact"><code>${(c.lean || []).map(esc).join(", ") || "—"}</code></div></td></tr>`).join("")}</table>
      <p><b>Intrinsics</b> from the analysis of its graph (<code>analyze_graph</code>): critical path ${esc((an.critical_path_nodes || []).join(" → "))} = ${an.critical_path_ut ?? "—"} u.t.
        at T<sub>M</sub> = 2, T<sub>A</sub> = 1, so cpM = ${x.cpM} multiplier(s), cpA = ${x.cpA} adder(s); L = ${x.par} input node(s).</p>
      <table class="mtab" style="font-size:12px"><tr><th>objective</th><th>formula</th><th>value</th><th>reference (${R.candidates[0].id})</th><th>weight</th><th>term w·o/ref</th></tr>
      ${calc.map(([k, lab, v, why]) => `<tr><td>${lab}</td><td>${why ? esc(why) : esc(String(v))}</td><td>${fmt(o(sel)[k])}</td><td>${fmt(REF[k])}</td><td>${W8[k] ?? 1}</td><td>${fmt((W8[k] ?? 1) * o(sel)[k] / (REF[k] || 1))}</td></tr>`).join("")}
      <tr><td colspan="5"><b>J = Σ w·o/ref</b> (DSP.PPA.costNorm; ref 0 counts as 1)</td><td><b>${fmt(cost(sel))}</b></td></tr></table>
      ${domEv}${flagOk ? "" : '<p style="color:#b3261e">The run file\'s Pareto flag disagrees with the recomputation above.</p>'}
      <p><b>Graph</b>: ${sel.graph ? `<button id="r-draw">${st.drawn === sel.id ? "Hide" : "Draw"}</button> <button id="r-ga">Open in Graph analyzer</button>
        <a download="${sel.id}.json" href="data:application/json,${encodeURIComponent(JSON.stringify(sel.graph))}">download JSON</a> (${sel.graph.nodes.length} nodes, ${sel.graph.edges.length} edges)` : '<span class="muted">not stored in this run file</span>'}</p>
      <div id="r-gv"></div>`;
    // ---- generation summary + verification
    const newIds = seen.filter((c) => c.gen === g && g > 0).map((c) => c.id);
    const joined = [...front].filter((id) => !prevFront.has(id)), left = [...prevFront].filter((id) => !front.has(id));
    const ver = V.api_version, old = ver && R.kb && R.kb.api_version && R.kb.api_version.split(".")[0] !== ver.split(".")[0];
    const vr = st.verify;
    host.innerHTML = `<p><b>${esc(R.problem.name)}</b>. Objectives: PPA level <b>${esc(R.objective.mode)}</b> (target-independent; Lean <code>DSP.PPA.absObj</code>), ${KEYS.length} objectives
      all minimised: ${KEYS.map(sh).join(", ")}. Pareto = <code>DSP.PPA.IntrDominates</code>; best = minimum of J = Σ w·o/ref (weights ${[...new Set(Object.values(W8))].join("/")}, reference ${R.candidates[0].id}),
      which Lean proves is Pareto-optimal (<code>weighted_min_pareto</code>). Run made with KB API ${esc((R.kb || {}).api_version || "?")}, rule set <code>${esc(((R.kb || {}).rules_source_sha256 || "").slice(0, 12))}</code>; generator: ${esc(R.generator || "—")}.</p>
      <p class="ga-bar">run <select id="r-file">${st.index.map((r) => `<option value="${esc(r.file)}"${r.file === st.file ? " selected" : ""}>${esc(r.title)}</option>`).join("")}${st.file === "(uploaded)" ? '<option selected>(uploaded file)</option>' : ""}${st.file === "(generated)" ? `<option selected>${esc(R.problem.name)} (run just now)</option>` : ""}</select>
        <label class="btn">load a run file… <input id="r-up" type="file" accept=".json" style="display:none"></label>
        generation <input id="r-gen" type="range" min="0" max="${last}" value="${g}" style="width:12em"> <b>${g}</b> / ${last}
        <button id="r-play">${st.playing ? "❚❚ Pause" : "▶ Play"}</button> <button id="r-verify">Verify with the KB</button>
        ${st.file && !st.file.startsWith("(") ? `<a href="static/runs/${esc(st.file)}" download>run JSON</a>` : `<a download="run.json" href="${URL.createObjectURL(new Blob([JSON.stringify(R)], { type: "application/json" }))}">run JSON</a>`}</p>
      <p class="ga-bar">new search: N taps <input id="r-n" type="number" min="1" max="64" value="${st.newN || 24}" style="width:4.5em">
        generations <input id="r-ng" type="number" min="1" max="20" value="${st.newG || 12}" style="width:4em">
        population <input id="r-np" type="number" min="1" max="10" value="${st.newP || 8}" style="width:4em">
        seed <input id="r-ns" type="number" value="${st.newS || 7}" style="width:4em">
        <button id="r-new" title="POST /api/runs/demo: the toy demo search with the KB's operators and PPA model, on the server">Run search</button>
        <span class="muted small">symbolic taps h0…h(N−1); up to 64 taps; the same toy search as the presets</span> <span id="r-newmsg"></span></p>
      ${old ? `<p style="color:#9a6b00">Made with API ${esc(R.kb.api_version)}; the KB now serves ${esc(ver)} (major version changed).</p>` : ""}
      ${vr ? `<div class="mathbox" style="text-align:left">${vr}</div>` : ""}
      <p><b>Generation ${g}</b>: ${seen.length} designs evaluated; front ${front.size}; best ${link(best)} (J = ${fmt(cost(byId[best]))}).
        ${g ? `New: ${newIds.map(link).join(", ") || "none"}. Joined the front: ${joined.map(link).join(", ") || "none"}. Left the front: ${left.map(link).join(", ") || "none"}.` : "Start: the specification."}</p>
      <div style="display:flex;gap:16px;flex-wrap:wrap;align-items:flex-start">${svg}
        <div style="min-width:260px"><h4 style="margin-top:0">Front size per generation</h4>
          <svg width="260" height="80">${G.map((x, i) => `<rect x="${i * (240 / G.length) + 10}" y="${70 - x.front.length * 3}" width="${240 / G.length - 3}" height="${x.front.length * 3}" fill="${i === g ? "#1f6fb2" : "#c9d9ea"}"><title>gen ${i}: front ${x.front.length}, evaluated ${x.evaluated}</title></rect>`).join("")}</svg>
          <h4>Operators</h4><table class="mtab" style="font-size:12px"><tr><th>transformation</th><th>status</th><th>this run</th></tr>
          ${X.transformations.map((t) => { const n = seen.filter((c) => c.op === t.id).length;
            return `<tr><td>${esc(t.name)}</td><td>${esc(t.status)}</td><td>${n ? `${n} design${n > 1 ? "s" : ""}` : t.status === "proved" ? '<span class="muted">available</span>' : "—"}</td></tr>`; }).join("")}</table>
          <p class="muted">New catalogue transformations appear here automatically.</p></div></div>
      <h4>All designs up to generation ${g} <label style="font-weight:normal;font-size:13px"><input id="r-front" type="checkbox"${st.frontOnly ? " checked" : ""}> Pareto front only</label>
        <span class="muted" style="font-weight:normal;font-size:12px">click a column to sort, a design to see its evidence</span></h4>
      ${table}${detail}`;
    // ---- wiring
    const rerender = () => renderRuns(host);
    $("#r-gen").oninput = (e) => { st.gen = +e.target.value; rerender(); };
    $("#r-play").onclick = () => {
      if (st.playing) { clearInterval(st.playing); st.playing = null; rerender(); return; }
      if (st.gen >= last) st.gen = 0;
      st.playing = setInterval(() => { if (!document.body.contains(host) || st.gen >= last) { clearInterval(st.playing); st.playing = null; rerender(); return; } st.gen++; rerender(); }, 1000);
      rerender();
    };
    $("#r-file").onchange = async (e) => { st.file = e.target.value; st.run = null; st.gen = null; st.sel = null; await rerender(); };
    $("#r-up").onchange = async (e) => { const f = e.target.files[0]; if (!f) return; try { const j = JSON.parse(await f.text());
      if (j.format !== "dspkb-run") throw new Error("not a dspkb-run file"); st.run = j; st.file = "(uploaded)"; st.gen = null; st.sel = null; st.verify = null; rerender(); } catch (err) { st.verify = "Could not load: " + esc(err.message); rerender(); } };
    $("#r-new").onclick = async () => {
      st.newN = +$("#r-n").value; st.newG = +$("#r-ng").value; st.newP = +$("#r-np").value; st.newS = +$("#r-ns").value;
      $("#r-newmsg").textContent = "running…"; $("#r-new").disabled = true;
      const j = await fetch("/api/runs/demo", { method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ taps: st.newN, generations: st.newG, population: st.newP, seed: st.newS }) }).then((r) => r.json()).catch((e) => ({ error: String(e) }));
      if (j.error) { $("#r-newmsg").textContent = j.error; $("#r-new").disabled = false; return; }
      st.run = j; st.file = "(generated)"; st.gen = null; st.sel = null; st.verify = null; st.drawn = null; rerender();
    };
    $("#r-front").onchange = (e) => { st.frontOnly = e.target.checked; rerender(); };
    host.querySelectorAll("#r-tab th[data-sort]").forEach((t) => (t.onclick = () => { const k = t.dataset.sort; st.asc = st.sort === k ? !st.asc : true; st.sort = k; rerender(); }));
    host.querySelectorAll("#r-svg circle[data-id]").forEach((c) => (c.onclick = () => { st.sel = c.dataset.id; rerender(); }));
    host.querySelectorAll("[data-pick]").forEach((a) => (a.onclick = (e) => { e.preventDefault(); st.sel = a.dataset.pick; rerender(); }));
    if (sel.graph) {
      $("#r-draw").onclick = () => { st.drawn = st.drawn === sel.id ? null : sel.id; rerender(); };
      if (st.drawn === sel.id) { const gv = $("#r-gv"); if (host._gv && host._gv.graph === sel.graph) gv._gv = host._gv;
        graphView(gv, sel.graph, { cpNodes: an.critical_path_nodes, cpValue: an.critical_path_ut }).then(() => { host._gv = gv._gv; }); }
      $("#r-ga").onclick = () => { sessionStorage.setItem("ga-load", JSON.stringify({ ...sel.graph, name: `${R.problem.name}: design ${sel.id}` })); location.hash = "lean/graph-metrics"; };
    }
    $("#r-verify").onclick = async () => {
      st.verify = "Verifying with the KB…"; rerender();
      const cands = R.candidates.filter((c) => c.graph);
      // 1. intrinsics + objectives recomputed by the KB from each stored graph (POST /api/ppa, intrinsic mode)
      const pr = await fetch("/api/ppa", { method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ mode: "intrinsic", candidates: cands.map((c) => ({ name: c.id, graph: c.graph })) }) }).then((r) => r.json()).catch((e) => ({ error: String(e) }));
      let objOk = 0, objBad = [];
      if (!pr.error) pr.candidates.forEach((r, i) => { const c = cands[i];
        const same = KEYS.every((k) => Math.abs((r.objectives[k] ?? NaN) - o(c)[k]) < 1e-9) && JSON.stringify(r.intrinsics) === JSON.stringify(c.intrinsics);
        if (same) objOk++; else objBad.push(c.id); });
      // 2. every step replayed: parent graph + operator → the stored graph (POST /api/rules/global)
      const key = (gr) => JSON.stringify(gr.edges.map((e) => [e.from, e.to, e.delay, String(e.gain)]).sort());
      const steps = cands.filter((c) => c.parent && byId[c.parent] && byId[c.parent].graph);
      let stepOk = 0, stepBad = [];
      for (let i = 0; i < steps.length; i += 8) {
        await Promise.all(steps.slice(i, i + 8).map(async (c) => {
          const r = await fetch("/api/rules/global", { method: "POST", headers: { "Content-Type": "application/json" },
            body: JSON.stringify({ op: c.op, graph: byId[c.parent].graph, params: c.params }) }).then((x) => x.json()).catch(() => ({}));
          if (r.valid && r.safe && r.graph && key(r.graph) === key(c.graph)) stepOk++; else stepBad.push(c.id);
        }));
      }
      // 3. Pareto flags of every generation recomputed from the objectives
      let flagBad = 0;
      G.forEach((gg, gi) => { const S = R.candidates.filter((c) => c.gen <= gi); const F = new Set(gg.front);
        S.forEach((c) => { const isF = !S.some((d) => d !== c && dom(d, c)); if (isF !== F.has(c.id)) flagBad++; }); });
      st.verify = `<b>Verification against the live KB (API ${esc(ver || "?")})</b><br>
        ${pr.error ? `PPA recomputation failed: ${esc(pr.error)}` : `${objOk === cands.length ? "✓" : "✗"} intrinsics and all ${KEYS.length} objectives recomputed from the stored graphs (POST /api/ppa): ${objOk}/${cands.length} identical${objBad.length ? `; differ: ${objBad.slice(0, 10).join(", ")}` : ""}`}<br>
        ${stepOk === steps.length ? "✓" : "✗"} every step replayed (parent graph + operator via POST /api/rules/global, with its validity checks): ${stepOk}/${steps.length} valid, safe and give the identical graph${stepBad.length ? `; differ: ${stepBad.slice(0, 10).join(", ")}` : ""}<br>
        ${flagBad === 0 ? "✓" : "✗"} Pareto fronts of all ${G.length} generations recomputed from the objectives: ${flagBad === 0 ? "identical" : flagBad + " flags differ"}`;
      rerender();
    };
    if (host._wire) host._wire();
  }

  // ---------------------------------------------------------------- X14: PPA cost model, Pareto explorer (POST /api/ppa)
  async function renderPpa(host) {
    const L = await (await fetch("static/api/ppa.json", { cache: "no-cache" })).json();
    const KEYS = ["mults", "adds", "regs", "par", "io", "cpM", "cpA"];
    const st = host._st || (host._st = { mode: "intrinsic", W: 16, Ts: "", vs: true, wP: 1, wT: 1, wA: 1, group: L.examples[0].group,
      rows: L.examples.map((e) => ({ group: e.group, name: e.name, ...e.intrinsics })) });
    const groups = [...new Set(st.rows.map((r) => r.group))];
    const rows = st.rows.filter((r) => r.group === st.group);
    const body = { mode: st.mode, word_bits: +st.W, voltage_scaling: st.vs,
      candidates: rows.map((r) => ({ name: r.name, intrinsics: Object.fromEntries(KEYS.map((k) => [k, Math.max(0, Math.round(+r[k] || 0))])) })) };
    if (st.mode !== "intrinsic") body.weights = { P: +st.wP, T: +st.wT, A: +st.wA };
    if (st.mode !== "intrinsic" && st.Ts !== "" && +st.Ts > 0) body.sample_period = +st.Ts;
    let R = null, err = "";
    try { const resp = await fetch("/api/ppa", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) });
      R = await resp.json(); if (R.error) { err = R.error; R = null; } } catch (e) { err = String(e); }
    const f = (v, d = 2) => (v === null || v === undefined ? "—" : Math.abs(v) >= 1000 ? Math.round(v).toLocaleString() : (+v).toFixed(d).replace(/\.?0+$/, ""));
    const C = R ? R.candidates : [];
    const intr = st.mode === "intrinsic";
    // projection for the plot
    const X = (c) => intr ? c.objectives.cp_mults_per_sample + c.objectives.cp_adds_per_sample : c.objectives[body.sample_period ? "A" : "T"];
    const Y = (c) => intr ? c.objectives.mults_per_sample + c.objectives.adds_per_sample : c.objectives.P;
    const S = (c) => intr ? c.objectives.mults + c.objectives.adds + c.objectives.regs : c.objectives.A;
    const xl = intr ? "critical-path operations per sample → slower" : body.sample_period ? `area A${st.mode === "relative" ? " / baseline" : " (cells)"} → larger` : `sample period T${st.mode === "relative" ? " / baseline" : " (u.t.)"} → slower`;
    const yl = intr ? "operations per sample → more work" : `power P${st.mode === "relative" ? " / baseline" : ""} → more`;
    const W = 520, H = 300, m = 46;
    const ok = C.filter((c) => c.objectives);
    const xs = ok.map(X), ys = ok.map(Y), ss = ok.map(S);
    const lo = (a) => Math.min(...a), hi = (a) => Math.max(...a);
    const sx = (v) => m + (W - 2.6 * m) * (hi(xs) === lo(xs) ? 0.5 : (v - lo(xs)) / (hi(xs) - lo(xs)));
    const sy = (v) => H - m - (H - 2 * m) * (hi(ys) === lo(ys) ? 0.5 : (v - lo(ys)) / (hi(ys) - lo(ys)));
    const sr = (v) => (!intr && body.sample_period ? 9 : 5 + 13 * Math.sqrt(v / Math.max(...ss, 1e-9)));
    const svg = ok.length ? `<svg width="${W}" height="${H}" style="border:1px solid #ddd;background:#fff">
      <line x1="${m}" y1="${H - m}" x2="${W - m / 2}" y2="${H - m}" stroke="#444"/><line x1="${m}" y1="${H - m}" x2="${m}" y2="${m / 2}" stroke="#444"/>
      <text x="${W / 2}" y="${H - 12}" text-anchor="middle" font-size="12">${xl}</text>
      <text x="14" y="${H / 2}" text-anchor="middle" font-size="12" transform="rotate(-90 14 ${H / 2})">${yl}</text>
      ${ok.map((c, i) => `<g><circle cx="${sx(X(c))}" cy="${sy(Y(c))}" r="${sr(S(c))}" fill="${c.pareto ? "#1f6fb2" : "none"}" fill-opacity="0.35"
        stroke="${!c.feasible ? "#b3261e" : c.name === R.best ? "#1f7a3a" : "#1f6fb2"}" stroke-width="${c.name === R.best ? 3 : 1.5}" ${c.feasible ? "" : 'stroke-dasharray="4 3"'}/>
        <text x="${sx(X(c)) + sr(S(c)) + 3}" y="${sy(Y(c)) + 4 + (i % 2 ? 12 : -4)}" font-size="11">${esc(c.name)}</text></g>`).join("")}</svg>` : "";
    const OBJ = intr ? R && R.objective_keys || [] : ["P", "T", "A"];
    const lab = { mults: "M", adds: "A", regs: "R", io: "IO", mults_per_sample: "M/L", adds_per_sample: "A/L", regs_per_sample: "R/L", io_per_sample: "IO/L",
      cp_mults_per_sample: "cpM/L", cp_adds_per_sample: "cpA/L", P: st.mode === "relative" ? "P/P<sub>b</sub>" : "P", T: st.mode === "relative" ? "T/T<sub>b</sub>" : "T", A: st.mode === "relative" ? "A/A<sub>b</sub>" : "A" };
    const MODES = { intrinsic: "1. intrinsic (no technology)", relative: "2. relative (technology ratios)", target: "3. target (absolute technology)" };
    const EXPL = {
      intrinsic: `Objectives are the graph's own numbers, all minimised: resources M, A, R, IO (area), work per sample M/L, A/L, R/L, IO/L (power), critical-path operations per sample cpM/L, cpA/L (performance).
        No technology is assumed. A design is dropped only if another is no worse in all ten; <code>intrLe_sound</code> proves such a design can never win after synthesis, for any delays, capacitances, areas and supply.
        The plot is a 2-D view; Pareto status uses all ten. J<sub>w</sub> weighs all ten equally (set other weights through the API).`,
      relative: `P, T, A divided by the first design (the baseline), computed from technology <b>ratios</b> only: T<sub>M</sub>/T<sub>A</sub> = 2, C<sub>M</sub>/C<sub>A</sub> = A<sub>M</sub>/A<sub>A</sub> = W,
        registers like adders, V<sub>t</sub>/V<sub>0</sub> = 0.12 (API parameter <code>ratios</code>). <code>relative_invariant</code> proves no absolute capacitance, area, delay or voltage matters.
        With T<sub>s</sub> (in T<sub>A</sub> units) every design runs at that rate; supply scaling lowers V to βV<sub>0</sub> and P by β² (<code>beta_meets_rate</code>, <code>scaled_power</code>).`,
      target: `Absolute units with <code>Tech.word W</code>: T<sub>M</sub> = 2, T<sub>A</sub> = 1 u.t., C<sub>M</sub> = A<sub>M</sub> = W², C<sub>A</sub> = C<sub>R</sub> = A<sub>A</sub> = A<sub>R</sub> = W, V<sub>0</sub> = 5 V, V<sub>t</sub> = 0.6 V
        (API parameter <code>technology</code>). For synthesis-level characterisation later.` };
    host.innerHTML = `<p>Compare designs of the <b>same function</b>. Rows are the algorithmic intrinsics of each design (editable; the first rows are the Lean examples of <a href="static/api/ppa.json">ppa.json</a>);
      the server evaluates them with <code>POST /api/ppa</code> (MCP <code>ppa_evaluate</code>), the transcription of <code>DSP.PPA</code> that CI checks against Lean.
      Filled circles are Pareto-optimal; the green ring minimises J<sub>w</sub>; dashed red misses the rate.</p>
      <p class="ga-bar">model <select id="p-m">${Object.entries(MODES).map(([k, v]) => `<option value="${k}"${k === st.mode ? " selected" : ""}>${v}</option>`).join("")}</select>
        function <select id="p-g">${groups.map((g) => `<option${g === st.group ? " selected" : ""}>${esc(g)}</option>`).join("")}</select>
        <span${intr ? ' style="display:none"' : ""}>W <input id="p-W" type="number" min="1" value="${st.W}" style="width:4em">
        T<sub>s</sub> <input id="p-Ts" type="number" min="0" step="0.5" value="${st.Ts}" placeholder="max rate" style="width:6em">
        <label><input id="p-vs" type="checkbox"${st.vs ? " checked" : ""}> supply scaling (β)</label>
        w<sub>P</sub> <input id="p-wP" type="number" min="0.001" step="0.5" value="${st.wP}" style="width:4em">
        w<sub>T</sub> <input id="p-wT" type="number" min="0.001" step="0.5" value="${st.wT}" style="width:4em">
        w<sub>A</sub> <input id="p-wA" type="number" min="0.001" step="0.5" value="${st.wA}" style="width:4em"></span>
        <button id="p-go">Evaluate</button> <button id="p-add">+ design</button></p>
      ${err ? `<p style="color:#b3261e">${esc(err)}</p>` : ""}
      <div style="display:flex;gap:16px;flex-wrap:wrap;align-items:flex-start">${svg}
        <div class="muted" style="max-width:380px">${EXPL[st.mode]}
        ${R ? `<p><b>Pareto front:</b> ${R.front.map(esc).join(", ") || "—"}<br><b>best J<sub>w</sub>:</b> ${esc(R.best || "—")}</p>` : ""}</div></div>
      <div style="overflow-x:auto"><table class="mtab" id="p-tab"><tr><th>design</th>${KEYS.map((k) => `<th>${k}</th>`).join("")}${OBJ.map((k) => `<th>${lab[k] || k}</th>`).join("")}${intr ? "" : "<th>V/V<sub>0</sub></th><th>data rate</th>"}<th>J<sub>w</sub></th><th>Pareto</th></tr>
      ${rows.map((r, i) => { const c = C[i] || {}; const o = c.objectives || {};
        return `<tr><td><input data-i="${i}" data-k="name" value="${esc(r.name)}" style="width:11em"></td>${KEYS.map((k) => `<td><input data-i="${i}" data-k="${k}" type="number" min="0" value="${r[k]}" style="width:3.2em"></td>`).join("")}
        ${OBJ.map((k) => `<td>${f(o[k], 3)}</td>`).join("")}${intr ? "" : `<td>${f(c.beta, 3)}</td><td>${f(c.data_rate, 3)}</td>`}
        <td>${c.feasible === false ? '<span style="color:#b3261e">infeasible</span>' : f(c.cost, 3)}</td><td>${c.pareto ? "✓" : ""}</td></tr>`; }).join("")}</table></div>`;
    const sync = () => { st.mode = $("#p-m").value; st.W = $("#p-W").value; st.Ts = $("#p-Ts").value; st.vs = $("#p-vs").checked; st.wP = $("#p-wP").value; st.wT = $("#p-wT").value; st.wA = $("#p-wA").value;
      host.querySelectorAll("#p-tab input").forEach((el) => { rows[+el.dataset.i][el.dataset.k] = el.dataset.k === "name" ? el.value : +el.value; }); };
    $("#p-go").onclick = () => { sync(); renderPpa(host); };
    $("#p-m").onchange = () => { sync(); renderPpa(host); };
    $("#p-g").onchange = (e) => { sync(); st.group = e.target.value; renderPpa(host); };
    $("#p-add").onclick = () => { sync(); st.rows.push({ ...rows[rows.length - 1], group: st.group, name: `design ${rows.length + 1}` }); renderPpa(host); };
    host.querySelectorAll("input").forEach((el) => el.addEventListener("keydown", (e) => { if (e.key === "Enter") { sync(); renderPpa(host); } }));
  }

  // ---------------------------------------------------------------- X12: the rule set, as generated from Lean
  async function renderRuleSet(host) {
    const R = await (await fetch("api/rules", { cache: "no-cache" })).json();
    const short = (l) => l.replace(/^DSP\.(Rewrite\.|Rules\.|FastFIR\.)?/, "");
    host.innerHTML = `<p>${R.count} local rules, each a Lean value of type <code>DSP.Rules.Rule</code> with its own proof; generated by <code>lake exe dspkb-rules</code>
      (Lean ${esc(R.lean_version)}, sources <code>${esc((R.source_sha256 || "").slice(0, 12))}</code>, content <code>${esc((R.content_sha256 || "").slice(0, 12))}</code>).
      Download: <a href="api/rules">JSON</a> · <a href="api/rules?format=egglog">egglog program</a> · API and MCP tools: <a href="/#mcp">/#mcp</a>.</p>
      <table class="mtab"><tr><th>rule</th><th>lhs ⇄ rhs</th><th>guards</th><th>Δ mults / adds / delays / area</th><th>Lean</th></tr>
      ${R.rules.map((r) => `<tr><td><b>${esc(r.id)}</b><div class="muted">${esc(r.name)}</div><span class="badge planned">${esc(r.kind)}</span></td>
        <td><code>${esc(r.lhs)}</code><br>⇄ <code>${esc(r.rhs)}</code>${r.note ? `<div class="muted">${esc(r.note)}</div>` : ""}</td>
        <td>${r.guards.map((g) => esc(g.text)).join("<br>") || "—"}</td>
        <td>${esc(r.cost_delta.mults)}<br>${esc(r.cost_delta.adds)}<br>${esc(r.cost_delta.delays)}<br><span class="muted">${esc(r.area_delta || "")}</span></td>
        <td><div class="fact"><code>${r.lean.map(short).join(", ")}</code></div></td></tr>`).join("")}</table>
      <h4>Global graph operators</h4>
      <table class="mtab"><tr><th>operator</th><th>relation to the input</th><th>behaviour proof</th><th>safe</th></tr>
      ${R.global_operators.map((g) => `<tr><td><b>${esc(g.id)}</b><div class="muted">${esc(g.name)}</div></td><td>${esc(g.relation)}</td>
        <td>${esc(g.function_status)} ${g.function_lean.length ? `<div class="fact"><code>${g.function_lean.map(short).join(", ")}</code></div>` : ""}</td>
        <td>${g.safe ? "yes" : `no: ${esc(g.why_not_safe)}`}</td></tr>`).join("")}</table>`;
  }

  // ---------------------------------------------------------------- transformation catalogue (DSE)
  async function openXforms(D, n) {
    const X = await loadXF();
    const pg = (b) => `<a href="#page/${b.pdf}">p. ${b.printed}</a>`;
    const EV = { "proved-general": "proved, general", "proved-FIR": "proved for FIR", "proved-example": "proved on example only", "construction": "by construction", "book": "book only", "tested": "tested", "open": "open" };
    const cls = (st) => ({ "proved-general": "proved", "proved-FIR": "proved-example", "proved-example": "proved-example", "construction": "construction", "book": "book", "tested": "tested", "open": "unverified" }[st] || "unverified");
    const codes = (l) => (l || []).map((x) => `<code>${esc(x)}</code>`).join(", ");
    const badge = (st) => `<span class="ev ev-${cls(st)}">${EV[st] || st}</span>`;
    const metRow = ([k, m]) => `<tr><td>${esc(k.replace(/_/g, " "))}</td>
        <td><b>${esc(m.formula)}</b>${m.fir ? `<div>FIR: ${esc(m.fir.formula)} ${badge(m.fir.status)} ${codes(m.fir.lean)}</div>` : ""}${m.note ? `<div class="muted">${esc(m.note)}</div>` : ""}</td>
        <td>${badge(m.status)}</td><td>${codes(m.lean)}</td>
        <td>${m.example ? `${esc(m.example.value)}${m.example.lean ? `<div>${codes(m.example.lean)}</div>` : ""}` : ""}</td></tr>`;
    D.innerHTML = header(n) + `<p>Every rule below is proved once and used three ways: by hand in the Explorer's ribbon, by another program through <code>list_moves</code> and <code>apply_moves</code>, and later by the automatic search, which takes its moves from the same list.</p>
      <table class="mtab" id="xf-index"><tr><th>Transformation</th><th>Tool in the Explorer</th></tr>${X.transformations.map((t) => `<tr><td><a href="#" data-xf="${t.id}">${esc(t.name)}</a></td><td>${toolLine(t)}</td></tr>`).join("")}</table>
      <h3>Details of every rule</h3><p>${esc(X.about)} The same data is served by the MCP tools <code>list_transformations</code> / <code>get_transformation</code>
      and by <a href="api/transformations">/api/transformations</a>. Every entry is a <a href="#lean/c-transpose">structure-to-structure transformation</a> in the ontology.</p>
      <p>Every metric is a formula in the input graph's parameters (${Object.entries(X.parameters).map(([k, v]) => `<b>${esc(k)}</b> ${esc(v)}`).join("; ")}),
      with its status: ${Object.entries(X.status_levels).map(([k, v]) => `${badge(k)} ${esc(v)}`).join("; ")}. Numbers from one book figure are kept apart, in the Example column.
      A consistency check (<code>tools/catalog_check.py</code>, the generated <code>DspKb/CatalogCheck.lean</code> and the server health check) fails if a cited
      Lean name disappears or a "proved" metric cites no theorem, and the auto-deploy then keeps the previous version.</p>` +
      X.transformations.map((t) => `<div class="xf" id="xf-${t.id}"><h3><a href="#lean/c-${t.onto}">${esc(t.name)}</a> <span class="badge ${t.status}">${t.status}</span></h3>${toolLine(t)}
        <p><b>Acts on:</b> ${esc(t.level.join(", "))}${t.parameters.length ? `; <b>parameters:</b> ${t.parameters.map((q) => `${esc(q.name)} (${esc(q.meaning)})`).join("; ")}` : ""}</p>
        <p><b>Precondition:</b> ${esc(t.precondition || "—")}</p>
        ${t.iir ? `<p><b>On IIR (recursive) graphs:</b> <span class="badge ${t.iir.verdict === "open" ? "planned" : "done"}">${esc(t.iir.verdict)}</span> ${esc(t.iir.note)}
          ${t.iir.lean.length ? `<span class="fact"><code>${t.iir.lean.join(", ")}</code></span>` : ""} <a href="#lean/iir">(1.2 IIR)</a></p>` : ""}
        <p><b>Function:</b> ${esc(String(t.preserves.function))}</p>
        <table class="mtab"><tr><th>Metric</th><th>Formula (input-graph parameters)</th><th>Status</th><th>Lean</th><th>Example (one instance)</th></tr>${Object.entries(t.metrics).map(metRow).join("")}</table>
        ${(t.variants || []).length ? `<table class="mtab"><tr><th>System</th><th>Hardware</th><th>Lean</th></tr>${t.variants.map((v) => `<tr><td>${esc(v.system)}</td><td>${esc(v.hardware)}</td><td><code>${esc(v.lean)}</code></td></tr>`).join("")}</table>` : ""}
        ${t.pending ? `<p class="muted">Pending: ${esc(t.pending)}</p>` : ""}
        <p><b>Lean:</b> ${t.lean.length ? t.lean.map((l) => `<code>${esc(l)}</code>`).join(", ") : "—"}</p>
        <p><b>Book:</b> ${t.book.map((b) => `${esc(b.what)} ${pg(b)}`).join("; ") || "—"} · <b>Techniques:</b> ${t.techniques.map((x) => `<a href="#${x}">${x}</a>`).join(", ") || "—"}</p></div>`).join("");
    D.querySelectorAll("[data-xf]").forEach((a) => a.addEventListener("click", (ev) => { ev.preventDefault(); D.querySelector("#xf-" + a.dataset.xf)?.scrollIntoView(); }));
  }

  // ---------------------------------------------------------------- errata and open concerns
  let ERRATA = null;
  const loadErrata = async () => ERRATA || (ERRATA = await (await fetch("static/errata.json", { cache: "no-cache" })).json());
  const errCard = (e) => `<div class="xf" id="err-${e.id}"><h3>${e.id} ${esc(e.title)} <span class="ev ev-${e.status === "open" ? "unverified" : "proved"}">${esc(e.status)}</span>
      <span class="badge planned">${esc(e.kind)}</span></h3>
      ${e.book.map((b) => `<blockquote>"${esc(b.quote)}" <span class="muted">(${esc(b.section || "")}, <a href="#page/${b.pdf}">p. ${b.printed}</a> [${b.pdf}])</span></blockquote>`).join("")}
      <p><b>Claim:</b> ${esc(e.claim)}</p><p><b>Concern:</b> ${esc(e.concern)}</p><p><b>In the KB:</b> ${esc(e.resolution)}</p>
      ${e.evidence.length ? `<p><b>Lean evidence:</b> ${e.evidence.map((v) => `<code>${esc(v.lean)}</code> (${esc(v.what)})`).join("; ")}</p>` : ""}
      ${e.concepts.length ? `<p><b>Concepts:</b> ${e.concepts.map((c) => conceptLink(c)).join(", ")}</p>` : ""}</div>`;
  async function openErrata(D, n) {
    const E = await loadErrata();
    const count = (st) => E.errata.filter((e) => e.status === st).length;
    D.innerHTML = header(n) + `<p>${esc(E.about)} Served by the MCP tools <code>list_errata</code> / <code>get_erratum</code> and by <a href="api/errata">/api/errata</a>;
      the consistency check fails if an entry cites a missing Lean name or concept.</p>
      <p>${E.errata.length} entries: ${count("resolved-in-kb")} resolved in the KB, ${count("open")} open. Kinds: ${Object.entries(E.kinds).map(([k, v]) => `<b>${esc(k)}</b> ${esc(v)}`).join("; ")}.</p>
      <table class="mtab"><tr><th>Id</th><th>Concern</th><th>Kind</th><th>Status</th><th>Book</th></tr>${E.errata.map((e) => `<tr><td><a href="#lean/errata" data-err="${e.id}">${e.id}</a></td><td>${esc(e.title)}</td><td>${esc(e.kind)}</td><td>${esc(e.status)}</td>
        <td>${e.book.map((b) => `<a href="#page/${b.pdf}">p. ${b.printed}</a>`).join(", ")}</td></tr>`).join("")}</table>` + E.errata.map(errCard).join("");
    D.querySelectorAll("[data-err]").forEach((a) => a.addEventListener("click", (ev) => { ev.preventDefault(); D.querySelector("#err-" + a.dataset.err)?.scrollIntoView(); }));
  }

  // ---------------------------------------------------------------- ontology graph (ELK layered layout, SVG)
  const KIND_STYLE = {
    primitive: "#f3efe2", property: "#eef3fb", system: "#e9f5ec", representation: "#f6eef8",
    structure: "#fff6dc", figure: "#f4f4f2", transformation: "#fdeceb", metric: "#e8f6f8",
  };
  async function openOntology(D, n) {
    D.innerHTML = header(n) + `<p class="muted">Concepts of the formalization and how they relate. Border: solid = proved in Lean, dashed = defined or checked on examples,
      dotted = planned. Fill colour = kind. Click a concept for its Lean name, proved facts, book reference and relations, and to highlight its neighbours. Drag to pan, scroll or pinch to zoom, or find a concept by name. Layout by ELK (compact or layered).</p>
      <div class="legendrow">${Object.entries(ONTO.kinds).map(([k, v]) => `<span class="lg" style="background:${KIND_STYLE[k]}">${esc(v)}</span>`).join("")}</div>
      <div class="ontobar"><button data-z="in" title="Zoom in">＋</button><button data-z="out" title="Zoom out">－</button><button data-z="fit" title="Fit the whole graph">Fit</button>
        <button data-z="full" title="Full screen">⛶ Full screen</button>
        <select id="ontolayout" title="Layout"><option value="stress">Compact layout</option><option value="layered">Layered layout (hierarchy)</option></select>
        <input id="ontofind" placeholder="Find a concept…" list="ontolist"><datalist id="ontolist">${ONTO.nodes.map((o) => `<option value="${esc(o.label)}">`).join("")}</datalist>
        <span class="muted">Drag to pan · wheel or pinch to zoom · click a concept to highlight its neighbours</span></div>
      <div class="onto-view" id="ontoview"><svg class="onto" id="ontosvg"></svg></div><div id="ontoinfo" class="sfg-inspect"></div>`;
    const W = (s) => Math.max(100, s.length * 7 + 22);
    const layoutKind = window.__ontoLayout || "stress";
    $("#ontolayout").value = layoutKind;
    $("#ontolayout").addEventListener("change", (e) => { window.__ontoLayout = e.target.value; openOntology(D, n); });
    const graph = {
      id: "root",
      layoutOptions: layoutKind === "stress"
        ? { "elk.algorithm": "stress", "elk.stress.desiredEdgeLength": "190", "elk.spacing.nodeNode": "30", "elk.edgeLabels.inline": "true" }
        : { "elk.algorithm": "layered", "elk.direction": "UP", "elk.spacing.nodeNode": "26",
            "elk.layered.spacing.nodeNodeBetweenLayers": "56", "elk.edgeRouting": "POLYLINE",
            "elk.spacing.edgeLabel": "2", "elk.edgeLabels.placement": "CENTER" },
      children: ONTO.nodes.map((o) => ({ id: o.id, width: W(o.label), height: 32 })),
      edges: ONTO.edges.map((e, i) => ({ id: "e" + i, sources: [e.from], targets: [e.to],
        labels: [{ text: e.rel, width: e.rel.length * 5.6 + 4, height: 11 }] })),
    };
    const res = await new window.ELK().layout(graph);
    const svg = $("#ontosvg");
    const NS = "http://www.w3.org/2000/svg";
    const mk = (t, a, p) => { const e = document.createElementNS(NS, t); for (const k in a) e.setAttribute(k, a[k]); p.appendChild(e); return e; };
    const full = { x: -10, y: -10, w: res.width + 20, h: res.height + 20 };
    svg.style.width = "100%"; svg.style.height = "100%";
    const pz = panZoom(svg, full);
    const defs = mk("defs", {}, svg);
    const m = mk("marker", { id: "oarr", viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto-start-reverse" }, defs);
    mk("path", { d: "M0 0 L10 5 L0 10 z", fill: "#444" }, m);
    const eg = mk("g", {}, svg);
    res.edges.forEach((e, i) => {
      const ed = ONTO.edges[i];
      const eg1 = mk("g", { class: "oedge", "data-from": ed.from, "data-to": ed.to }, eg);
      for (const s of e.sections || []) {
        const pts = [s.startPoint, ...(s.bendPoints || []), s.endPoint];
        mk("path", { d: "M" + pts.map((p) => `${p.x} ${p.y}`).join(" L"), fill: "none", stroke: "#666", "stroke-width": 1, "marker-end": "url(#oarr)", "data-e": e.id }, eg1);
      }
      for (const l of e.labels || []) {
        if (!(l.x > -1e9) && e.sections && e.sections[0]) {
          const s0 = e.sections[0];
          l.x = (s0.startPoint.x + s0.endPoint.x) / 2 - l.width / 2; l.y = (s0.startPoint.y + s0.endPoint.y) / 2 - l.height / 2;
        }
        mk("rect", { x: l.x - 1, y: l.y - 1, width: l.width + 2, height: l.height + 2, fill: "#fff", opacity: 0.85 }, eg1);
        const t = mk("text", { x: l.x + l.width / 2, y: l.y + 9, "text-anchor": "middle", "font-size": 9.5, "font-family": "Times New Roman, serif", "font-style": "italic", fill: "#444" }, eg1);
        t.textContent = l.text;
      }
    });
    for (const c of res.children) {
      const o = ONTO.nodes.find((x) => x.id === c.id);
      const g = mk("g", { class: "onode", "data-id": o.id, transform: `translate(${c.x},${c.y})`, style: "cursor:pointer" }, svg);
      mk("rect", { width: c.width, height: c.height, rx: 6, fill: KIND_STYLE[o.kind] || "#fff", stroke: "#222", "stroke-width": o.status === "proved" ? 1.6 : 1.1,
        "stroke-dasharray": o.status === "proved" ? "" : o.status === "planned" ? "2 3" : "6 3" }, g);
      const t = mk("text", { x: c.width / 2, y: 20, "text-anchor": "middle", "font-size": 12.5, "font-family": "Times New Roman, serif", fill: "#111" }, g);
      t.textContent = o.label;
    }
    const lab = (id) => esc(ONTO.nodes.find((x) => x.id === id).label);
    const info = (o) => {
      svg.querySelectorAll(".onode rect").forEach((r) => r.setAttribute("stroke", "#222"));
      svg.querySelector(`.onode[data-id="${o.id}"] rect`).setAttribute("stroke", "#2b5fd9");
      const nb = new Set([o.id]);
      ONTO.edges.forEach((e) => { if (e.from === o.id) nb.add(e.to); if (e.to === o.id) nb.add(e.from); });
      svg.classList.add("focus");
      svg.querySelectorAll(".onode").forEach((g) => g.classList.toggle("hl", nb.has(g.dataset.id)));
      svg.querySelectorAll(".oedge").forEach((g) => g.classList.toggle("hl", g.dataset.from === o.id || g.dataset.to === o.id));
      $("#ontoinfo").innerHTML = `<a href="#lean/c-${o.id}"><b>${esc(o.label)}</b> · open concept page ›</a> <span class="muted">(${esc(ONTO.kinds[o.kind] || o.kind)})</span> ${statusChip(o.status)}
        ${o.lean ? `<div>Lean: <code>${esc(o.lean)}</code></div>` : ""}${o.book ? `<div>Book: ${esc(o.book)}${o.pdf_page ? ` · <a href="#page/${o.pdf_page}">page</a>` : ""}</div>` : ""}
        ${o.technique ? `<div>Technique: <a href="#${o.technique}">${o.technique}</a></div>` : ""}
        ${(o.facts || []).length ? `<ul>${o.facts.map((f) => `<li><code>${esc(f)}</code></li>`).join("")}</ul>` : ""}
        <div class="muted">Relations: ${ONTO.edges.filter((e) => e.from === o.id || e.to === o.id).map((e) => `${lab(e.from)} <i>${esc(e.rel)}</i> ${lab(e.to)}`).join("; ")}</div>`;
    };
    svg.addEventListener("click", (e) => {
      if (pz.dragged()) return;
      const g = e.target.closest(".onode");
      if (g) info(ONTO.nodes.find((x) => x.id === g.dataset.id));
      else { svg.classList.remove("focus"); }
    });
    const center = (id) => {
      const nb = new Set([id]);
      ONTO.edges.forEach((e) => { if (e.from === id) nb.add(e.to); if (e.to === id) nb.add(e.from); });
      const cs = res.children.filter((x) => nb.has(x.id));
      if (!cs.length) return;
      const x0 = Math.min(...cs.map((c) => c.x)) - 40, x1 = Math.max(...cs.map((c) => c.x + c.width)) + 40;
      const y0 = Math.min(...cs.map((c) => c.y)) - 40, y1 = Math.max(...cs.map((c) => c.y + c.height)) + 40;
      pz.zoomToBox(x0, y0, Math.max(x1 - x0, 700), Math.max(y1 - y0, 300));
      info(ONTO.nodes.find((x) => x.id === id));
    };
    D.querySelectorAll(".ontobar button").forEach((b) => b.addEventListener("click", () => {
      const z = b.dataset.z;
      if (z === "in") pz.zoom(1 / 1.4); else if (z === "out") pz.zoom(1.4); else if (z === "fit") pz.fit();
      else if (z === "full") {
        const v = $("#ontoview");
        if (document.fullscreenElement) document.exitFullscreen(); else if (v.requestFullscreen) v.requestFullscreen();
      }
    }));
    document.addEventListener("fullscreenchange", () => setTimeout(() => pz.fit(), 50));
    $("#ontofind").addEventListener("change", (e) => {
      const q = e.target.value.trim().toLowerCase();
      const o = ONTO.nodes.find((x) => x.label.toLowerCase() === q) || ONTO.nodes.find((x) => x.label.toLowerCase().includes(q) || (x.aliases || []).some((a) => a.toLowerCase().includes(q)));
      if (o) center(o.id);
    });
    const f0 = window.__ontoFocus; window.__ontoFocus = null;
    if (f0) center(f0);
    $("#ontoinfo").innerHTML = '<span class="muted">Click a concept.</span>';
  }

  // Pan (drag) and zoom (wheel, pinch, buttons) an SVG by changing its viewBox.
  function panZoom(svg, full) {
    let vb = { ...full }, drag = null, moved = false;
    const set = () => svg.setAttribute("viewBox", `${vb.x} ${vb.y} ${vb.w} ${vb.h}`);
    const aspect = () => { const r = svg.getBoundingClientRect(); return r.height ? r.width / r.height : 1.6; };
    const fit = () => {
      const a = aspect();
      vb = full.w / full.h > a ? { x: full.x, w: full.w, h: full.w / a, y: full.y - (full.w / a - full.h) / 2 }
                               : { y: full.y, h: full.h, w: full.h * a, x: full.x - (full.h * a - full.w) / 2 };
      set();
    };
    const toSvg = (cx, cy) => { const r = svg.getBoundingClientRect(); return { x: vb.x + (cx - r.left) / r.width * vb.w, y: vb.y + (cy - r.top) / r.height * vb.h }; };
    const zoomAt = (f, px, py) => {
      const nw = Math.min(Math.max(vb.w * f, 60), full.w * 4);
      const k = nw / vb.w;
      vb = { x: px - (px - vb.x) * k, y: py - (py - vb.y) * k, w: vb.w * k, h: vb.h * k };
      set();
    };
    svg.addEventListener("wheel", (e) => { e.preventDefault(); const p = toSvg(e.clientX, e.clientY); zoomAt(Math.exp(e.deltaY * 0.0015), p.x, p.y); }, { passive: false });
    const pts = new Map();
    svg.addEventListener("pointerdown", (e) => { pts.set(e.pointerId, { x: e.clientX, y: e.clientY }); drag = { x: e.clientX, y: e.clientY, vb: { ...vb } }; moved = false; });
    svg.addEventListener("pointermove", (e) => {
      if (!pts.has(e.pointerId)) return;
      if (pts.size === 2) {
        const [a, b] = [...pts.values()];
        const d0 = Math.hypot(a.x - b.x, a.y - b.y);
        pts.set(e.pointerId, { x: e.clientX, y: e.clientY });
        const [a2, b2] = [...pts.values()];
        const d1 = Math.hypot(a2.x - b2.x, a2.y - b2.y);
        const m = toSvg((a2.x + b2.x) / 2, (a2.y + b2.y) / 2);
        if (d0 && d1) zoomAt(d0 / d1, m.x, m.y);
        moved = true; return;
      }
      if (!drag) return;
      const r = svg.getBoundingClientRect();
      const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
      if (Math.abs(dx) + Math.abs(dy) > 3) { moved = true; svg.setPointerCapture(e.pointerId); svg.classList.add("grabbing"); }
      vb = { ...vb, x: drag.vb.x - dx / r.width * vb.w, y: drag.vb.y - dy / r.height * vb.h };
      set();
    });
    const up = (e) => { pts.delete(e.pointerId); if (!pts.size) { drag = null; svg.classList.remove("grabbing"); } };
    svg.addEventListener("pointerup", up); svg.addEventListener("pointercancel", up);
    fit();
    return {
      fit, dragged: () => moved,
      zoom: (f) => zoomAt(f, vb.x + vb.w / 2, vb.y + vb.h / 2),
      zoomToBox: (x, y, w, h) => {
        const a = aspect(), cx = x + w / 2, cy = y + h / 2;
        if (w / h < a) w = h * a; else h = w / a;
        vb = { x: cx - w / 2, y: cy - h / 2, w, h }; set();
      },
      zoomTo: (cx, cy, w) => { const a = aspect(); vb = { x: cx - w / 2, y: cy - w / a / 2, w, h: w / a }; set(); },
    };
  }


  // ---------------------------------------------------------------- graph metrics & transformations (F4)
  /** A folded architecture drawn like Parhi Fig. 6.4: each unit with a switch (multiplexer) per input, the register chain at
      each unit's output (one tapped chain per unit, its length the longest D_F of the edges leaving it), and on every switch
      input the time N·l + v at which it is selected. Optional dotted frame around the folded datapath (Fig. 6.1(b)). */
  /** Positions for the folded block diagram that follow the drawing of the design before folding, and orthogonal edge
      routes; returns an ELK-like result {children, edges, width, height, x0, y0} or null when the base has no layout. */
  function foldedPlaces(base, fg, nodes, lab, edges) {
    const B0 = firPositions(base);
    if (!B0) return null;
    const ops = fg.ops, at = {}, RW = 40;   // RW: room per register in a chain
    const opPos0 = (v) => { const m = /^×\((.+)→(.+?)\)/.exec(v);
      if (m && B0[m[1]] && B0[m[2]]) return [(B0[m[1]][0] + B0[m[2]][0]) / 2, (B0[m[1]][1] + B0[m[2]][1]) / 2];
      return B0[v] || null; };
    // the input's register chain replaces the original delay line: the register that feeds an operation sits in that
    // operation's column. Stretch the whole drawing evenly (never reshuffle it) until the registers fit between columns.
    const anchors = {};
    for (const e of fg.folded_edges) if (fg.io[e.from] === "input") { const q = opPos0(e.to); if (q) (anchors[e.from] = anchors[e.from] || []).push([e.DF, q[0]]); }
    let S = 1.5;
    for (const [src, A] of Object.entries(anchors)) {
      const pts = [[0, B0[src][0]], ...A].sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      anchors[src] = pts.filter((p, i) => !i || p[0] !== pts[i - 1][0]);
      for (let i = 1; i < anchors[src].length; i++) { const [d1, x1] = anchors[src][i - 1], [d2, x2] = anchors[src][i];
        if (x2 > x1) S = Math.max(S, ((d2 - d1) * RW + 10) / (x2 - x1)); else { delete anchors[src]; break; } } }
    S = Math.min(S, 6);
    const B = Object.fromEntries(Object.entries(B0).map(([k, [x, y]]) => [k, [x * S, y * 1.5]]));
    const opPos = (v) => { const q = opPos0(v); return q && [q[0] * S, q[1] * 1.5]; };
    const chainX = (src, d) => { const A = anchors[src]; if (!A) return null;
      for (let i = 1; i < A.length; i++) if (d <= A[i][0]) { const [d1, x1] = A[i - 1], [d2, x2] = A[i]; return (x1 + (x2 - x1) * (d - d1) / (d2 - d1)) * S; }
      const [dl, xl] = A[A.length - 1]; return xl * S + (d - dl) * RW; };
    const box = (id, cx, cy) => { const n = nodes.find((q) => q.id === id); at[id] = { id, x: cx - n.width / 2, y: cy - n.height / 2, width: n.width, height: n.height }; };
    // 1. fixed: input/output and the units (at the operation they run in their first time slot)
    for (const n of nodes) if (lab[n.id].kind === "io") { const q = B[n.id]; if (!q) return null; box(n.id, q[0], q[1]); }
    for (const n of nodes) if (lab[n.id].kind === "mult" || lab[n.id].kind === "add") {
      const first = Object.entries(ops).filter(([, o]) => o.unit === n.id).sort((a, b) => a[1].order - b[1].order)[0];
      const q = first && opPos(first[0]); if (!q) return null; box(n.id, q[0], q[1]); }
    // 2. the rest, each placed by its anchor and moved down (only) until it is free
    const placed = () => Object.values(at);
    const hit = (a, b) => a.x < b.x + b.width + 6 && b.x < a.x + a.width + 6 && a.y < b.y + b.height + 6 && b.y < a.y + a.height + 6;
    const put = (id, cx, cy) => { box(id, cx, cy); const me = at[id]; let k = 0;
      while (placed().some((o) => o !== me && hit(me, o)) && k++ < 60) me.y += 14; };
    for (const n of nodes) if (lab[n.id].kind === "coef") { const u = at[n.id.slice(2)]; put(n.id, u.x - n.width / 2 - 12, u.y + u.height / 2); }
    const muxes = nodes.filter((n) => lab[n.id].kind === "mux");
    for (const n of muxes) { const [u, i] = n.id.slice(2).split("|"), U = at[u], k = muxes.filter((m) => m.id.slice(2).split("|")[0] === u).length;
      put(n.id, U.x - 30, U.y + U.height / 2 + (+i - (k - 1) / 2) * (n.height + 8)); }
    const regs = nodes.filter((n) => lab[n.id].kind === "reg");
    for (const n of regs) { const [, src, d] = n.id.split(":"), S = at[src];
      const prev = +d === 1 ? S : at[`R:${src}:${+d - 1}`];
      const isIo = lab[src] && lab[src].kind === "io";
      const cx = isIo && chainX(src, +d) !== null ? chainX(src, +d) : prev.x + prev.width + 14 + n.width / 2;
      put(n.id, cx, +d === 1 && !isIo ? S.y + S.height + 26 : prev.y + prev.height / 2); }
    // 3. orthogonal routes: leave the source on the right, enter the target from the left; backward edges go round below
    const all = placed(), yMax = Math.max(...all.map((c) => c.y + c.height));
    const inCount = {}, inIdx = {}; edges.forEach((e, i) => { inIdx[i] = inCount[e.to] = (inCount[e.to] || 0) + 1; });
    let back = 0;
    const R = edges.map((e, i) => { const a = at[e.from], b = at[e.to], k = inCount[e.to], j = inIdx[i] - 1;
      const sx = a.x + a.width, sy = a.y + a.height / 2, tx = b.x, ty = b.y + (k > 1 ? (b.height * (j + 1)) / (k + 1) : b.height / 2);
      let pts;
      if (lab[e.from].kind === "coef") pts = [{ x: a.x + a.width / 2, y: a.y + a.height }, { x: a.x + a.width / 2, y: b.y + b.height / 2 }, { x: b.x, y: b.y + b.height / 2 }];
      else if (tx >= sx + 12) { const mx = Math.max(sx + 6, tx - 10 - 5 * j);
        pts = Math.abs(sy - ty) < 0.5 ? [{ x: sx, y: sy }, { x: tx, y: ty }] : [{ x: sx, y: sy }, { x: mx, y: sy }, { x: mx, y: ty }, { x: tx, y: ty }]; }
      else if (a.y + a.height < b.y - 4) {   // source above and to the right (a tap of the delay line): drop down in front of the target
        const yc = b.y - 10 - 6 * j, xc = tx - 12 - 5 * j;
        pts = [{ x: a.x + a.width / 2, y: a.y + a.height }, { x: a.x + a.width / 2, y: yc }, { x: xc, y: yc }, { x: xc, y: ty }, { x: tx, y: ty }]; }
      else { const yb = yMax + 18 + 9 * back++;
        pts = [{ x: sx, y: sy }, { x: sx + 8, y: sy }, { x: sx + 8, y: yb }, { x: tx - 12, y: yb }, { x: tx - 12, y: ty }, { x: tx, y: ty }]; }
      const lt = e.label ? [{ text: e.label, width: e.label.length * 6.2 + 6, height: 12, x: pts[pts.length - 2].x - (e.label.length * 6.2 + 6) - 2, y: ty - 13 }] : [];
      return { id: "e" + i, sections: [{ startPoint: pts[0], bendPoints: pts.slice(1, -1), endPoint: pts[pts.length - 1] }], labels: lt }; });
    const xs = all.map((c) => c.x), ys = all.map((c) => c.y);
    const x0 = Math.min(...xs) - 40, y0 = Math.min(...ys) - 30;
    return { children: all, edges: R, x0, y0, width: Math.max(...all.map((c) => c.x + c.width)) - x0 + 20, height: yMax + 18 + 9 * back - y0 + 10 };
  }

  async function drawFoldedBlock(svg, fg, opts = {}) {
    const NS = "http://www.w3.org/2000/svg", N = fg.N;
    const mk = (t, a, p) => { const e = document.createElementNS(NS, t); for (const k in a) e.setAttribute(k, a[k]); p.appendChild(e); return e; };
    svg.innerHTML = "";
    const ops = fg.ops, io = fg.io, unitOf = (v) => (ops[v] ? ops[v].unit : v);
    const sub = (k) => String(k).replace(/\d/g, (d) => "₀₁₂₃₄₅₆₇₈₉"[+d]);
    const gl = (g) => String(g).replace(/^\((.*)\)$/, "$1").replace(/([habcd])(\d+)/g, (_, c, k) => c + sub(k));
    // the chain at each source's output, as long as its longest folded edge
    const chain = {};
    for (const e of fg.folded_edges) { const s = unitOf(e.from); chain[s] = Math.max(chain[s] || 0, e.DF); }
    const tap = (s, d) => (d === 0 ? s : `R:${s}:${d}`);
    // switch inputs per (unit, port): port i of V = its i-th incoming folded edge
    const ins = {}; for (const e of fg.folded_edges) (ins[e.to] = ins[e.to] || []).push(e);
    const ports = {};   // "unit|port" -> Map(tap -> [slots])
    const outs = [];
    for (const [v, es] of Object.entries(ins)) es.forEach((e, i) => {
      const src = tap(unitOf(e.from), e.DF), slot = ops[v] ? ops[v].order : 0;
      if (!ops[v]) { outs.push({ src, to: v, slot, f: e.sign || 1 }); return; }
      const key = ops[v].unit + "|" + i; (ports[key] = ports[key] || new Map());
      const m = ports[key]; const sl = m.get(src) || []; sl.push(slot); if ((e.sign || 1) !== 1) (sl.fac = sl.fac || {})[slot] = e.sign; m.set(src, sl); });
    const nodes = [], edges = [], lab = {};
    const node = (id, w, h, kind, text) => { nodes.push({ id, width: w, height: h }); lab[id] = { kind, text }; };
    for (const [v, op] of Object.entries(io)) node(v, 30, 30, "io", Object.values(io).filter((q) => q === op).length > 1 ? v : opts.base && opts.base.mult ? (op === "input" ? "a(n)" : "p(n)") : op === "input" ? "x(n)" : "y(n)");
    const units = fg.nodes.filter((n) => n.op === "mult" || n.op === "add");
    for (const u of units) {
      node(u.id, 40, 40, u.op, u.id);
      if (u.op === "mult") {   // the coefficient switch: h_k at the time slot of its operation
        const cs = (u.ops || []).map((v) => `${gl(ops[v].gain)} @${ops[v].order}`);
        node("C:" + u.id, Math.max(...cs.map((c) => c.length)) * 6.6 + 14, 14 * cs.length + 8, "coef", cs);
        edges.push({ from: "C:" + u.id, to: u.id, label: "" });
      }
    }
    for (const [s, L] of Object.entries(chain)) for (let d = 1; d <= L; d++) { node(tap(s, d), 26, 22, "reg", "D"); edges.push({ from: tap(s, d - 1), to: tap(s, d), label: "", reg: true }); }
    const facTxt = (f) => (f === -1 ? "−" : `×${f}`);
    const fmtSlots = (sl) => [...new Set(sl)].sort((a, b) => a - b).map((x) => `${N}l+${x}`).join(", ") + (sl.fac ? ` (${[...new Set(Object.values(sl.fac))].map((f) => f !== -1 && [...new Set(sl)].every((x) => sl.fac[x] === f) ? facTxt(f) : `${facTxt(f)} at ${Object.keys(sl.fac).filter((x) => sl.fac[x] === f).map((x) => `${N}l+${x}`).join(", ")}`).join("; ")})` : "");   // − : subtracted in that slot, ×2: shifted
    for (const [key, m] of Object.entries(ports)) {
      const [u, i] = key.split("|");
      if (m.size === 1) { const [[src, sl]] = [...m.entries()]; edges.push({ from: src, to: u, label: fmtSlots(sl) }); continue; }
      const mx = `M:${key}`; node(mx, 16, 12 + 14 * m.size, "mux", "");
      for (const [src, sl] of m) edges.push({ from: src, to: mx, label: fmtSlots(sl) });
      edges.push({ from: mx, to: u, label: "" });
    }
    for (const o of outs) edges.push({ from: o.src, to: o.to, label: fmtSlots([o.slot]) + (o.f !== 1 ? ` (${facTxt(o.f)})` : "") });
    const tw = (t) => t.length * 6.2 + 6;
    // Layout. With the design before folding (opts.base) every unit stays where its first operation was drawn (book grid or
    // ELK), the input/output keep their places, register chains run along the row of their source and switches sit just
    // in front of their unit; anything that would overlap moves down only, one step at a time. Without a base: ELK.
    const res = (opts.base && foldedPlaces(opts.base, fg, nodes, lab, edges)) || await new window.ELK().layout({ id: "f", layoutOptions: { "elk.algorithm": "layered", "elk.direction": "RIGHT", "elk.edgeRouting": "ORTHOGONAL",
        "elk.spacing.nodeNode": "26", "elk.layered.spacing.nodeNodeBetweenLayers": "44", "elk.edgeLabels.placement": "CENTER", "elk.layered.feedbackEdges": "true" },
      children: nodes, edges: edges.map((e, i) => ({ id: "e" + i, sources: [e.from], targets: [e.to], labels: e.label ? [{ text: e.label, width: tw(e.label), height: 12 }] : [] })) });
    const W = res.width + 60, H = res.height + 70;
    svg.setAttribute("viewBox", `${(res.x0 || 0) - 30} ${(res.y0 || 0) - 40} ${W} ${H}`); svg.style.width = "100%"; svg.style.maxWidth = W * 1.25 + "px"; svg.style.height = "auto";
    const m = mk("marker", { id: "farr", viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto-start-reverse" }, mk("defs", {}, svg));
    mk("path", { d: "M0 0 L10 5 L0 10 z", fill: "#111" }, m);
    const C = Object.fromEntries(res.children.map((c) => [c.id, c]));
    if (opts.frame) {   // dotted frame around the folded datapath (everything but the input and output)
      const inner = res.children.filter((c) => lab[c.id].kind !== "io");
      const x0 = Math.min(...inner.map((c) => c.x)) - 14, y0 = Math.min(...inner.map((c) => c.y)) - 22, x1 = Math.max(...inner.map((c) => c.x + c.width)) + 14, y1 = Math.max(...inner.map((c) => c.y + c.height)) + 14;
      mk("rect", { x: x0, y: y0, width: x1 - x0, height: y1 - y0, fill: "none", stroke: "#888", "stroke-dasharray": "5 4", rx: 6 }, svg);
      mk("text", { x: x0 + 6, y: y0 - 6, "font-size": 11, fill: "#555" }, svg).textContent = `folded datapath, N = ${N} (one ${Object.values(io).filter((q) => q === "input").length > 1 ? "block" : "sample"} every ${N} clocks)`;
    }
    res.edges.forEach((e, i) => {
      for (const sct of e.sections || []) {
        const pts = [sct.startPoint, ...(sct.bendPoints || []), sct.endPoint];
        mk("path", { d: "M" + pts.map((p) => `${p.x} ${p.y}`).join(" L"), fill: "none", stroke: "#111", "stroke-width": 1.2, "marker-end": "url(#farr)" }, svg);
      }
      for (const l of e.labels || []) {
        mk("text", { x: l.x + l.width / 2, y: l.y + 10, "text-anchor": "middle", "font-size": 10.5, fill: "#1f6fb2", "font-family": "Times New Roman, serif", "font-style": "italic" }, svg).textContent = l.text;
      }
    });
    for (const n of nodes) {
      const c = C[n.id], L = lab[n.id], g = mk("g", { transform: `translate(${c.x},${c.y})`, "data-hl": /^(R|C):/.test(n.id) ? n.id.split(":")[1] : /^M:/.test(n.id) ? n.id.slice(2).split("|")[0] : n.id }, svg), w = c.width, h = c.height;
      if (L.kind === "io") { mk("circle", { cx: w / 2, cy: h / 2, r: w / 2, fill: "#fff", stroke: "#111" }, g); mk("text", { x: w / 2, y: -6, "text-anchor": "middle", "font-size": 12, "font-style": "italic", "font-family": "Times New Roman, serif" }, g).textContent = L.text; }
      else if (L.kind === "mult" || L.kind === "add") {
        mk("circle", { cx: w / 2, cy: h / 2, r: w / 2, fill: L.kind === "mult" ? "#fff6dc" : "#eef3fb", stroke: "#111", "stroke-width": 1.3 }, g);
        mk("text", { x: w / 2, y: h / 2 + 7, "text-anchor": "middle", "font-size": 22 }, g).textContent = L.kind === "mult" ? "×" : "+";
        mk("text", { x: w / 2, y: h + 13, "text-anchor": "middle", "font-size": 10.5, fill: "#555" }, g).textContent = `${L.text} (P = ${fg.P[L.kind]})`;
      } else if (L.kind === "reg") { mk("rect", { width: w, height: h, fill: "#fff", stroke: "#111" }, g); mk("text", { x: w / 2, y: h / 2 + 4, "text-anchor": "middle", "font-size": 11 }, g).textContent = "D"; }
      else if (L.kind === "mux") { mk("path", { d: `M 0 0 L ${w} 5 L ${w} ${h - 5} L 0 ${h} Z`, fill: "#f4f4f2", stroke: "#111" }, g); }
      else if (L.kind === "coef") {
        mk("rect", { width: w, height: h, fill: "#fff", stroke: "#999", "stroke-dasharray": "2 2", rx: 3 }, g);
        L.text.forEach((t, i) => { mk("text", { x: 7, y: 15 + 14 * i, "font-size": 11, "font-family": "Times New Roman, serif", "font-style": "italic" }, g).textContent = t; });
      }
      if (opts.diff && (L.kind === "mux" || L.kind === "coef")) g.classList.add("added");
      mk("title", {}, g).textContent = L.kind === "reg" ? `register ${n.id.split(":")[2]} of the chain at ${n.id.split(":")[1]}` : L.kind === "mux" ? "switch: selects the input labelled with the current time N·l + v" : L.kind === "coef" ? "coefficient switch (time slot of each multiplication)" : n.id;
    }
  }

  async function drawGraph(svg, graph, opts = {}) {
    const NS = "http://www.w3.org/2000/svg";
    const mk = (t, a, p) => { const e = document.createElementNS(NS, t); for (const k in a) e.setAttribute(k, a[k]); p.appendChild(e); return e; };
    svg.innerHTML = "";
    const nodes = graph.nodes || [], edges = graph.edges || [];
    if (nodes.length > 600) { mk("text", { x: 10, y: 20, "font-size": 12 }, svg).textContent = `${nodes.length} nodes: too large to draw`; svg.setAttribute("viewBox", "0 0 300 30"); return; }
    const isIO = (n) => n.op === "input" || n.op === "output";
    const lbl = (e) => {
      const g = e.gain === undefined || String(e.gain) === "1" ? "" : String(e.gain);
      const d = e.delay ? (e.delay === 1 ? "D" : `${e.delay}D`) : "";
      return [g, d, e.switch ? "→ " + e.switch : ""].filter(Boolean).join(" · ");
    };
    const res = await new window.ELK().layout({
      id: "g", layoutOptions: { "elk.algorithm": "layered", "elk.direction": "RIGHT", "elk.spacing.nodeNode": "28",
        "elk.layered.spacing.nodeNodeBetweenLayers": "54", "elk.edgeRouting": "POLYLINE", "elk.edgeLabels.placement": "CENTER" },
      children: nodes.map((n) => ({ id: String(n.id), width: isIO(n) ? 30 : n.op === "node" || !n.op ? 14 : 34, height: isIO(n) ? 30 : n.op === "node" || !n.op ? 14 : 34 })),
      edges: edges.map((e, i) => ({ id: "e" + i, sources: [String(e.from)], targets: [String(e.to)],
        labels: lbl(e) ? [{ text: lbl(e), width: lbl(e).length * 6.5 + 4, height: 12 }] : [] })),
    });
    svg.setAttribute("viewBox", `-20 -20 ${res.width + 40} ${res.height + 40}`);
    svg.style.width = "100%"; svg.style.maxWidth = (res.width + 40) * 1.2 + "px"; svg.style.height = "auto";
    const m = mk("marker", { id: "garr", viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto-start-reverse" }, mk("defs", {}, svg));
    mk("path", { d: "M0 0 L10 5 L0 10 z", fill: "#111" }, m);
    res.edges.forEach((e, i) => {
      const E = edges[i];
      for (const s of e.sections || []) {
        const pts = [s.startPoint, ...(s.bendPoints || []), s.endPoint];
        const onCP = opts.cp && !E.delay && opts.cp.has(String(E.from)) && opts.cp.has(String(E.to));
        mk("path", { d: "M" + pts.map((p) => `${p.x} ${p.y}`).join(" L"), fill: "none", stroke: onCP ? "#d0312d" : "#111", "stroke-width": onCP ? 2.4 : E.delay ? 1.6 : 1.1, "marker-end": "url(#garr)", "data-e": i, class: "gedge" }, svg);
      }
      for (const l of e.labels || []) {
        mk("rect", { x: l.x - 1, y: l.y - 1, width: l.width + 2, height: l.height + 2, fill: "#fff", opacity: 0.9 }, svg);
        mk("text", { x: l.x + l.width / 2, y: l.y + 10, "text-anchor": "middle", "font-size": 11, "font-family": "Times New Roman, serif", "font-style": "italic" }, svg).textContent = l.text;
      }
    });
    for (const c of res.children) {
      const n = nodes.find((x) => String(x.id) === c.id);
      const g = mk("g", { transform: `translate(${c.x + c.width / 2},${c.y + c.height / 2})`, class: "gnode", "data-id": c.id, "data-hl": c.id }, svg);
      const r = c.width / 2;
      if (isIO(n)) mk("circle", { r, fill: "#fff", stroke: "#111", "stroke-width": 1.2 }, g);
      else if (n.op === "node" || !n.op) mk("circle", { r: 4, fill: "#111" }, g);
      else mk("circle", { r, fill: n.op === "mult" || n.op === "mult2" ? "#fff6dc" : n.op === "add" ? "#eef3fb" : "#f4f4f2", stroke: opts.cp && opts.cp.has(String(n.id)) ? "#d0312d" : "#111", "stroke-width": opts.cp && opts.cp.has(String(n.id)) ? 2.6 : 1.2 }, g);
      const t = mk("text", { y: n.op === "node" || !n.op ? -9 : 4, "text-anchor": "middle", "font-size": 11.5, "font-family": "Times New Roman, serif", "font-style": "italic" }, g);
      t.textContent = n.op === "mult2" ? "×②" : n.ops ? String(n.id) : n.op === "mult" ? (n.gain !== undefined && String(n.gain).length <= 6 ? String(n.gain) : "×") : String(n.id).length > 8 ? String(n.id).slice(0, 7) + "…" : n.id;
      mk("title", {}, g).textContent = n.label || `${n.id}${n.op ? ` (${n.op}${n.time !== undefined ? `, ${n.time} u.t.` : ""})` : ""}`;
    }
  }

  async function openMetrics(D, n) {
    const GM = window.GraphMetrics, DEFS = await GM.defs();
    const ex = DEFS.examples;
    D.innerHTML = header(n) + `<p>Performance measures of a signal-flow graph (SFG) or data-flow graph (DFG), each with the book
      definition it implements, and the transformations that change them. The same functions serve the MCP tools
      <code>analyze_graph</code>, <code>transform_graph</code>, <code>fir_sfg</code> and <code>graph_metric_definitions</code>, and the HTTP API
      <code>POST /api/graph/analyze</code>, <code>POST /api/graph/transform</code>. The status bar under the FIR editor uses a JavaScript copy of the same algorithms.</p>` +
      tabBar([["an", "Analyzer"], ["defs", "Definitions"], ["fmt", "Graph format & MCP"]]) +
      `<div class="subpane active" data-p="an">
        <div class="ga-bar">
          <label>example <select id="ga-ex"><option value="">—</option>${Object.entries(ex).map(([k, g]) => `<option value="${k}">${esc(g.name)}</option>`).join("")}</select></label>
          <label title="Multiplier time (u.t.), SFG only">T<sub>M</sub> <input id="ga-tm" type="number" value="2" step="0.5" min="0"></label>
          <label title="Adder time (u.t.), SFG only">T<sub>A</sub> <input id="ga-ta" type="number" value="1" step="0.5" min="0"></label>
          <label>ns/u.t. <input id="ga-ns" type="number" value="1" step="0.1" min="0.01"></label>
          <label>W <input id="ga-w" type="number" value="16" min="1"></label>
          <label title="Override the degree of parallelism (default: number of input nodes)">L <input id="ga-l" type="number" min="0" value="0"></label>
          <button id="ga-run" class="primary">Analyze</button>
        </div>
        <div class="ga-grid">
          <div><textarea id="ga-json" spellcheck="false"></textarea>
            <div class="ga-bar">transform:
              <select id="ga-op">${DEFS.transformations.map((t) => `<option value="${t.id}">${esc(t.name)}</option>`).join("")}</select>
              <input id="ga-par" placeholder='params, e.g. {"J": 2}' style="flex:1">
              <button id="ga-tr">Apply</button> <button id="ga-undo" title="Back to the previous graph">Undo</button></div>
            <div id="ga-trinfo" class="muted small"></div>
          </div>
<div id="ga-gv"></div>
        </div>
        <div id="ga-out"></div>
      </div>
      <div class="subpane" data-p="defs">${DEFS.metrics.map((m) => `<div class="defrow" id="def-${m.id}"><b>${esc(m.name)}</b> <span class="muted">(${esc(m.unit)})</span><div>${GM.defHtml(DEFS, m.id)}</div></div>`).join("")}
        <h4>Transformations</h4>${DEFS.transformations.map((t) => `<div class="defrow"><b>${esc(t.name)}</b> <code>${t.id}</code> <span class="muted">on ${esc(t.applies_to)}</span>
          <div>${esc(t.definition)} ${Object.keys(t.params).length ? `<br>params: ${Object.entries(t.params).map(([k, v]) => `<code>${k}</code> ${esc(v)}`).join("; ")}` : ""}
          <br><span class="refs">${t.refs.map((r) => `<a target="_blank" href="/#page/${r.pdf_page}">${esc(r.label)} (pdf p. ${r.pdf_page})</a>`).join("; ")}</span>
          ${t.technique ? ` · technique <a href="#${t.technique}">${t.technique}</a>` : ""}</div></div>`).join("")}</div>
      <div class="subpane" data-p="fmt"><pre class="leancode" style="white-space:pre-wrap">{
  "kind": "sfg" | "dfg",
  "nodes": [{"id": "x", "op": "input"}, {"id": "A", "op": "add", "time": 2}, ...],
  "edges": [{"from": "x", "to": "A", "delay": 0, "gain": 1}, ...]
}
SFG: nodes are signals (a node with k inputs = k−1 adders), a branch with gain ≠ 1 is a multiplier
     ("multiplier": true/false overrides), T_M and T_A give their times.
DFG: nodes are operations with "time" in u.t.; "op": "mult" / "add" are counted as multipliers / adders.
Ports: "op": "input" / "output". L defaults to the number of input nodes.

MCP (streamable HTTP at /mcp, Bearer token):
  analyze_graph(graph, t_mult=2, t_add=1, unit_ns=1, word_bits=16, parallelism=None)
  transform_graph(graph, op="transpose"|"retime"|"unfold"|"pipeline", params={...})
  fir_sfg(coefficients=["b0","b1","b2"], form="direct"|"transposed")
  graph_metric_definitions()

HTTP: curl -X POST -H 'Content-Type: application/json' -d '{"graph": {...}, "params": {"t_mult": 2}}' /api/graph/analyze</pre></div>`;
    wireSubtabs(D);
    const ta = $("#ga-json"), hist = [];
    const fmtG = (g) => "{\n" + Object.entries(g).map(([k, v]) => Array.isArray(v)
      ? ` "${k}": [\n${v.map((x) => "  " + JSON.stringify(x)).join(",\n")}\n ]` : ` "${k}": ${JSON.stringify(v)}`).join(",\n") + "\n}";
    const setGraph = (g) => { ta.value = fmtG(g); run(); };
    const params = () => ({ t_mult: +$("#ga-tm").value, t_add: +$("#ga-ta").value, unit_ns: +$("#ga-ns").value, word_bits: +$("#ga-w").value, parallelism: +$("#ga-l").value || null });
    const out = $("#ga-out");
    async function run() {
      let g;
      try { g = JSON.parse(ta.value); } catch (e) { out.innerHTML = `<p class="bad">JSON: ${esc(e.message)}</p>`; return; }
      graphView($("#ga-gv"), g).catch(() => {});
      const r = await fetch("/api/graph/analyze", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ graph: g, params: params() }) }).then((x) => x.json());
      if (r.error) { out.innerHTML = `<p class="bad">${esc(r.error)}</p>`; return; }
      out.innerHTML = `<table class="ga-tab"><tr><th>measure</th><th>value</th><th>definition and book reference</th></tr>${DEFS.metrics.map((m) =>
        `<tr><td><b>${esc(m.name)}</b></td><td class="v">${esc(GM.fmtVal(m.id, r.values[m.id]))}</td><td>${GM.defHtml(DEFS, m.id)}${
          m.id === "critical_path" ? `<br><span class="muted">path: ${esc(r.details.critical_path_nodes.join(" → "))}</span>` : ""}${
          m.id === "iteration_bound" && r.details.critical_loop ? `<br><span class="muted">critical loop ${esc(r.details.critical_loop.nodes.join(" → "))}: t = ${r.details.critical_loop.time}, w = ${r.details.critical_loop.delays} (${r.details.loops_found} loops)</span>` : ""}</td></tr>`).join("")}</table>
        ${r.notes.length ? `<div class="sb-notes">${r.notes.map(esc).join("<br>")}</div>` : ""}`;
    }
    $("#ga-run").addEventListener("click", run);
    ["#ga-tm", "#ga-ta", "#ga-ns", "#ga-w", "#ga-l"].forEach((s) => $(s).addEventListener("change", run));
    $("#ga-ex").addEventListener("change", (e) => { if (e.target.value) { hist.length = 0; setGraph(ex[e.target.value]); } });
    const PAR = { transpose: "", retime: '{"r": {"B": 1}}', unfold: '{"J": 2}', pipeline: '{"edges": [["a1", "a2"], ["t1", "t2"]], "k": 1}' };
    $("#ga-op").addEventListener("change", (e) => { $("#ga-par").value = PAR[e.target.value]; });
    $("#ga-tr").addEventListener("click", async () => {
      let g, p;
      try { g = JSON.parse(ta.value); p = $("#ga-par").value.trim() ? JSON.parse($("#ga-par").value) : {}; } catch (e) { $("#ga-trinfo").innerHTML = `<span class="bad">JSON: ${esc(e.message)}</span>`; return; }
      const r = await fetch("/api/graph/transform", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ graph: g, op: $("#ga-op").value, params: p }) }).then((x) => x.json());
      if (r.error) { $("#ga-trinfo").innerHTML = `<span class="bad">${esc(r.error)}</span>`; return; }
      hist.push(ta.value);
      const b = r.metrics_before, a = r.metrics_after;
      $("#ga-trinfo").innerHTML = `<b>${esc(r.transformation.name)}</b> applied. ` + ["multipliers", "adders", "delays", "critical_path", "iteration_bound", "parallelism", "sample_period"]
        .filter((k) => b[k] !== a[k]).map((k) => `${k.replace("_", " ")}: ${GM.fmtVal(k, b[k])} → <b>${GM.fmtVal(k, a[k])}</b>`).join(", ");
      setGraph(r.graph);
    });
    $("#ga-undo").addEventListener("click", () => { if (hist.length) { ta.value = hist.pop(); run(); $("#ga-trinfo").textContent = "undone"; } });
    $("#ga-par").value = PAR.transpose;
    const pend = sessionStorage.getItem("ga-load");  // a design sent here from the DSE run viewer (X15)
    if (pend) { sessionStorage.removeItem("ga-load"); $("#ga-ex").value = ""; try { setGraph(JSON.parse(pend)); return; } catch (e) { /* fall back */ } }
    $("#ga-ex").value = "fir4_direct";
    setGraph(ex.fir4_direct);
  }


  // ---------------------------------------------------------------- concept pages (one per ontology node)
  const STATUS_TO_BADGE = { proved: "done", checked: "partial", defined: "partial", planned: "planned" };
  function buildConceptTree() {
    const groups = Object.entries(ONTO.kinds).map(([k, v]) => ({
      id: "ck-" + k, title: v, type: "conceptindex", kind: k, collapsed: true,
      children: ONTO.nodes.filter((o) => o.kind === k).sort((a, b) => a.label.localeCompare(b.label))
        .map((o) => ({ id: "c-" + o.id, title: o.label, type: "concept", onto: o.id, status: STATUS_TO_BADGE[o.status] })),
    })).filter((g) => g.children.length);
    groups.sort((a, b) => (b.kind === "representation") - (a.kind === "representation"));
        return { id: "concepts", title: "All concepts", type: "conceptindex", collapsed: true, children: groups };
  }
  async function findDecl(name) {
    const noNs = name.replace(/^DSP\./, ""), short = noNs.replace(/^(SFG|DFG|OpDFG|FnDFG)\./, "");
    for (const f of CAT.library.files) {
      const txt = await loadSrc(f);
      const r = declRange(txt, short) || declRange(txt, noNs);
      if (r) return { file: f, range: r, code: txt.split("\n").slice(r[0], r[1] + 1).join("\n") };
    }
    return null;
  }
  function declNames(o) {
    const names = [];
    (o.lean || "").split(",").forEach((x) => { x = x.trim(); if (x) names.push(x); });
    (o.facts || []).forEach((f) => f.split(":")[0].split(",").forEach((x) => { x = x.trim(); if (/^[A-Za-z_][\w.']*$/.test(x)) names.push(x); }));
    return [...new Set(names)];
  }
  const conceptLink = (id) => { const o = ontoNode(id); return o ? `<a href="#lean/c-${id}">${esc(o.label)}</a>` : esc(id); };
  async function openConcept(D, n) {
    const o = ontoNode(n.onto);
    const out = ONTO.edges.filter((e) => e.from === o.id), inc = ONTO.edges.filter((e) => e.to === o.id);
    const pages = all.filter((c) => c.onto === o.id && c.type !== "concept");
    D.innerHTML = header(n) + `<p class="muted">${esc(ONTO.kinds[o.kind] || o.kind)} · ${statusChip(o.status)}
        ${o.book ? ` · book: ${esc(o.book)}${o.pdf_page ? ` (<a href="#page/${o.pdf_page}">open page</a>)` : ""}` : ""}
        ${o.technique ? ` · technique <a href="#${o.technique}">${o.technique}</a>` : ""}
        ${pages.length ? ` · formalization page: ${pages.map((c) => `<a href="#lean/${c.id}">${esc(c.full || c.title)}</a>`).join(", ")}` : ""}</p>
      <h4>Definition</h4><div class="mathbox" style="text-align:left">${esc(o.definition || "(no definition yet)")}</div>
      ${o.overview ? `<div class="overview">${o.overview}</div>` : ""}
      ${(o.aliases || []).length ? `<p class="muted">Also called / search terms: ${o.aliases.map(esc).join(", ")}</p>` : ""}
      ${(o.facts || []).length ? `<h4>Facts</h4><ul>${o.facts.map((f) => `<li>${/open/.test(f) ? "○" : "✓"} ${esc(f)}</li>`).join("")}</ul>` : ""}
      <div id="cerrata"></div>
      <h4>Lean 4: definitions and theorems</h4><div id="cdecls"><span class="muted">loading…</span></div>
      <h4>Relations</h4><ul>${out.map((e) => `<li>${esc(o.label)} <i>${esc(e.rel)}</i> ${conceptLink(e.to)}</li>`).join("")}
        ${inc.map((e) => `<li>${conceptLink(e.from)} <i>${esc(e.rel)}</i> ${esc(o.label)}</li>`).join("")}</ul>
      <p><a href="#lean/ontology" id="ontofocus">Show in the ontology graph ›</a></p>`;
    $("#ontofocus").addEventListener("click", () => { window.__ontoFocus = o.id; });
    loadErrata().then((E) => { const hits = E.errata.filter((e) => e.concepts.includes(o.id));
      if (hits.length && $("#cerrata")) $("#cerrata").innerHTML = `<h4>Errata and open concerns</h4><ul>${hits.map((e) => `<li><a href="#lean/errata">${e.id}</a> ${esc(e.title)} <span class="muted">(${esc(e.kind)}, ${esc(e.status)})</span></li>`).join("")}</ul>`; });
    const names = declNames(o), found = [];
    for (const nm of names) { const d = await findDecl(nm); if (d) found.push([nm, d]); }
    $("#cdecls").innerHTML = found.length ? found.map(([nm, d], i) => `<details ${i < 3 ? "open" : ""} class="decl"><summary><code>${esc(nm)}</code>
        <span class="muted">${esc(d.file)}, line ${d.range[0] + 1}</span></summary><div class="leancode" style="max-height:none">${renderCode(d.code, null)}</div></details>`).join("")
      : `<p class="muted">Not formalized in Lean yet.</p>`;
    addToolLines(D, (t) => t.onto === o.id);
  }
  function openConceptIndex(D, n) {
    const list = n.kind ? ONTO.nodes.filter((o) => o.kind === n.kind) : ONTO.nodes;
    D.innerHTML = `<h2>${esc(n.title)}</h2><p>Every concept of the ontology has its own page: definition with book references, the Lean definitions and
      theorems (with proofs), facts, and relations. Search by name, alias or words of the definition.</p>
      <input id="csearch" placeholder="search concepts, e.g. decimator, multirate, nonlinear, precedence" style="width:100%;padding:6px">
      <div id="clist"></div>`;
    const render = () => {
      const q = $("#csearch").value.toLowerCase().trim();
      const hit = (o) => !q || [o.label, o.definition, ...(o.aliases || []), ...(o.facts || []), o.lean || ""].join(" ").toLowerCase().includes(q);
      $("#clist").innerHTML = list.filter(hit).sort((a, b) => a.label.localeCompare(b.label)).map((o) => `<div class="defrow"><a href="#lean/c-${o.id}"><b>${esc(o.label)}</b></a>
        <span class="muted">${esc(ONTO.kinds[o.kind] || o.kind)}</span> ${statusChip(o.status)}<div>${esc(o.definition || "")}</div></div>`).join("") || `<p class="muted">No match.</p>`;
    };
    $("#csearch").addEventListener("input", render); render();
  }

  async function init() {
    [CAT, ONTO] = await Promise.all([
      fetch("/static/lean-catalog.json", { credentials: "same-origin", cache: "no-cache" }).then((r) => r.json()),
      fetch("/static/ontology.json", { credentials: "same-origin", cache: "no-cache" }).then((r) => r.json()),
    ]);
    CAT.roots.forEach((r, i) => index(r, null, String(i + 1)));
    const concepts = buildConceptTree(); CAT.roots.push(concepts); index(concepts, null);
    renderTree();
    $("#leantree").addEventListener("click", (e) => {
      if (e.target.tagName === "SUMMARY" && !e.target.dataset.id) return;   // arrow: just fold/unfold
      const n = e.target.closest("[data-id]");
      if (n) { e.preventDefault(); location.hash = "lean/" + n.dataset.id; }
    });
  }
  window.LeanTab = { init, open, explorer: openExplorer };
})();
