"use strict";
const $ = (s) => document.querySelector(s);
const esc = (s) => String(s ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const snip = (s) => esc(s).replace(/\[/g, "<mark>").replace(/\]/g, "</mark>");
const api = (p) => fetch(p, { credentials: "same-origin" }).then((r) => r.json());
const debounce = (f, ms = 180) => { let t; return (...a) => { clearTimeout(t); t = setTimeout(() => f(...a), ms); }; };

let FACETS = null;

// ---------------------------------------------------------------- tabs + hash routing
function markMenus() {   // a menu header is active when one of its items is
  document.querySelectorAll("nav .menu").forEach((m) => m.querySelector(".menu-h").classList.toggle("active", !!m.querySelector(".menu-items button.active")));
}
function showTab(name) {
  document.querySelectorAll("nav button[data-tab]").forEach((b) => b.classList.toggle("active", b.dataset.tab === name));
  document.querySelectorAll(".tab").forEach((s) => s.classList.toggle("active", s.id === "tab-" + name));
  markMenus();
}
document.querySelectorAll("nav button[data-tab]").forEach((b) => b.addEventListener("click", () => { location.hash = b.dataset.tab; const m = b.closest(".menu"); if (m) { m.classList.remove("open"); m.classList.add("shut"); } }));
document.querySelectorAll("nav .menu").forEach((m) => m.addEventListener("mouseleave", () => m.classList.remove("shut")));
document.querySelectorAll("nav .menu-h").forEach((h) => h.addEventListener("click", (e) => { e.stopPropagation(); h.parentElement.classList.toggle("open"); }));
document.addEventListener("click", () => document.querySelectorAll("nav .menu.open").forEach((m) => m.classList.remove("open")));
function route() {
  const h = decodeURIComponent(location.hash.slice(1));
  if (/^T\d{3}$/.test(h)) { showTab("tech"); openTech(h); return; }
  if (h.startsWith("page/")) { showTab("book"); openPage(+h.slice(5)); return; }
  if (h.startsWith("section/")) { showTab("book"); openSection(h.slice(8)); return; }
  if (h.startsWith("lean")) {
    const id = h.split("/")[1] || "fir-direct";
    showTab("lean");
    // the Ontology / Graph analyzer top tabs are shortcuts into the Lean tab
    document.querySelectorAll("nav button[data-tab]").forEach((b) => b.classList.toggle("active",
      b.dataset.tab === "lean/" + id || (b.dataset.tab === "lean" && !["ontology", "graph-metrics"].includes(id))));
    markMenus();
    window.LeanTab.open(id); return;
  }
  if (h === "explorer") { showTab("explorer"); window.LeanTab.explorer($("#explorerpane")); return; }
  if (h.startsWith("slide/")) { const [, d, n] = h.split("/"); showTab("book"); openSlide(d, +n); return; }
  if (["tech", "book", "pubs", "mcp"].includes(h)) { showTab(h); return; }
  if (!h) { showTab("explorer"); window.LeanTab.explorer($("#explorerpane")); }   // landing page
}
window.addEventListener("hashchange", route);

// ---------------------------------------------------------------- techniques (book-order tree)
let OUTLINE = [];
const openState = new Set(); // keys of open chapters/sections

function fillSelect(el, items, label = (x) => x.id) {
  el.insertAdjacentHTML("beforeend", items.map((x) => `<option value="${esc(x.id)}">${esc(label(x))} (${x.count ?? ""})</option>`).join(""));
}
const curFilters = () => {
  const f = {};
  document.querySelectorAll("#tab-tech select[data-k]").forEach((s) => { if (s.value) f[s.dataset.k] = s.value; });
  return f;
};

async function runTech() {
  const q = $("#tq").value.trim();
  const f = curFilters();
  const filtered = q || Object.keys(f).length || $("#firOnly").checked;
  let hits = null;
  if (filtered) {
    const p = new URLSearchParams({ q, fir_only: $("#firOnly").checked ? "1" : "0", ...f });
    const res = await api("/api/techniques?" + p);
    hits = new Map(res.map((t) => [t.id, t]));
  }
  renderTree(hits, filtered && (q || Object.keys(f).length));
  const total = OUTLINE.reduce((a, c) => a + c.count, 0);
  $("#tstatus").textContent = hits ? `${hits.size} of ${total} techniques` : `${total} techniques in book order`;
}

function renderTree(hits, autoOpen) {
  const html = [];
  for (const c of OUTLINE) {
    const secs = [];
    let ccount = 0;
    for (const s of c.children) {
      const items = s.children.filter((t) => !hits || hits.has(t.id));
      if (!items.length) continue;
      ccount += items.length;
      const sopen = autoOpen || openState.has("s:" + s.key) || items.some((t) => t.id === curTech);
      secs.push(`<details class="sec" data-key="s:${esc(s.key)}"${sopen ? " open" : ""}>
        <summary>${/^[PR]\./.test(s.key) ? "" : `<span class="num">${esc(s.key.replace("Appendix ", ""))}</span>`}<span>${esc(s.title)}</span><span class="cnt">${items.length}</span></summary>
        ${items.map((t) => {
          const h = hits && hits.get(t.id);
          return `<div class="tech${t.fir_relevance === "IIR-only" ? " iir" : ""}${t.id === curTech ? " sel" : ""}" data-id="${t.id}" title="${esc(t.where ? "§" + t.where + " " + t.where_title : "")}">
            <span class="seq">${t.seq}.</span><span class="nm">${esc(t.name)}</span>
            ${t.where && t.where !== s.key ? `<span class="where">§${esc(t.where)}</span>` : ""}<span class="tid">${t.id}</span></div>
            ${h && h.snippet ? `<div class="snip">${snip(h.snippet)}</div>` : ""}`;
        }).join("")}</details>`);
    }
    if (!ccount) continue;
    const copen = autoOpen || openState.has("c:" + c.key) || secs.join("").includes(`data-id="${curTech}"`);
    const label = /^\d+$/.test(c.key) ? `Chapter ${c.key}` : "";
    html.push(`<details class="ch" data-key="c:${esc(c.key)}"${copen ? " open" : ""}>
      <summary>${label ? `<span class="num">${label}</span>` : ""}<span>${esc(c.title)}</span><span class="cnt">${ccount}</span></summary>${secs.join("")}</details>`);
  }
  $("#tree").innerHTML = html.join("") || '<p class="muted">No techniques match.</p>';
}
$("#tree").addEventListener("toggle", (e) => {
  const d = e.target; if (!d.dataset || !d.dataset.key) return;
  if (d.open) openState.add(d.dataset.key); else openState.delete(d.dataset.key);
}, true);
$("#tree").addEventListener("click", (e) => { const t = e.target.closest(".tech"); if (t) location.hash = t.dataset.id; });
$("#expandAll").addEventListener("click", () => document.querySelectorAll("#tree details").forEach((d) => { d.open = true; }));
$("#collapseAll").addEventListener("click", () => document.querySelectorAll("#tree details").forEach((d) => { d.open = false; }));
let curTech = null;
function markSel() {
  document.querySelectorAll("#tree .tech").forEach((c) => c.classList.toggle("sel", c.dataset.id === curTech));
  const el = document.querySelector(`#tree .tech[data-id="${curTech}"]`);
  if (el) {
    for (let d = el.parentElement; d && d.id !== "tree"; d = d.parentElement) if (d.tagName === "DETAILS") { d.open = true; openState.add(d.dataset.key); }
    const r = el.getBoundingClientRect(), pr = $(".treepane").getBoundingClientRect();
    if (r.top < pr.top || r.bottom > pr.bottom) el.scrollIntoView({ block: "center" });
  }
}

function srcHtml(s) {
  if (s.type === "book") return `<div class="src">📖 Book ch.${esc(s.chapter)} §${esc(s.section)} — <a href="${s.link}" target="_blank">PDF p.${s.pdf_page}</a>
    (printed p.${esc(s.printed_page)}) · <span class="linkish" data-page="${s.pdf_page}">read OCR text</span></div>`;
  if (s.type === "slides") return `<div class="src">🖥 Slides ${esc(s.deck)} — pages ${(s.slide_pages || []).map((n) =>
    `<a href="/files/${esc(s.file)}#page=${n}" target="_blank">${n}</a>`).join(", ")}</div>`;
  if (s.type === "paper") return `<div class="src">📄 <a href="${s.link}" target="_blank">${esc(s.title)}</a>, p.${esc(s.pdf_page)}${s.where ? " — " + esc(s.where) : ""}</div>`;
  return `<div class="src">${esc(s.title || s.citation || s.file)} ${s.link ? `<a href="${s.link}" target="_blank">open</a>` : ""}</div>`;
}
const techLink = (t) => `<div class="src"><a href="#${t.id}">#${t.seq} ${t.id}</a> ${esc(t.name)} <span class="muted">${esc(t.outline || "")}</span></div>`;
// the Lean knowledge base concepts and catalogue transformations that formalize a technique (ontology "technique"/"techniques")
let ontoCache = null, xfCache = null;
async function leanFor(tid) {
  try {
    ontoCache = ontoCache || await (await fetch("/static/ontology.json")).json();
    xfCache = xfCache || await (await fetch("/static/transformations.json")).json();
  } catch (e) { return ""; }
  const cs = ontoCache.nodes.filter((n) => n.technique === tid || (n.techniques || []).includes(tid));
  const xs = xfCache.transformations.filter((x) => (x.techniques || []).includes(tid));
  if (!cs.length && !xs.length) return `<h4>Lean knowledge base</h4><div class="muted">not formalized yet</div>`;
  return `<h4>Lean knowledge base</h4>${cs.map((n) => `<div class="src"><a href="#lean/c-${esc(n.id)}">${esc(n.label)}</a> <span class="muted">(${esc(n.kind)}, ${esc(n.status)})</span>${n.lean ? ` · <code>${esc(n.lean)}</code>` : ""}</div>`).join("")}
    ${xs.filter((x) => !cs.some((n) => n.id === x.onto)).map((x) => `<div class="src"><a href="#lean/c-${esc(x.onto)}">${esc(x.name)}</a> <span class="muted">(catalogue, ${esc(x.status)})</span></div>`).join("")}`;
}
async function openTech(id) {
  curTech = id; markSel();
  const t = await api("/api/techniques/" + id);
  if (t.error) { $("#tdetail").innerHTML = `<p>Not found: ${esc(id)}</p>`; return; }
  const row = (k, v) => v ? `<h4>${k}</h4><div>${esc(v)}</div>` : "";
  $("#tdetail").innerHTML = `<div class="muted"><b>#${t.seq}</b> · ${esc(t.outline || "")} · ${t.id} · ${esc(t.group_id)} ${esc(t.group)}</div>
    <h2>${esc(t.name)}</h2>
    <div class="chips"><span class="chip lvl">${esc(t.level)}</span><span class="chip">${esc(t.fir_relevance)}</span>
      ${t.operates_on ? `<span class="chip">operates on: ${esc(t.operates_on)}</span>` : ""}
      ${(t.special_cases || []).map((s) => `<span class="chip">${esc(s)}</span>`).join("")}
      ${(t.tags || []).map((s) => `<span class="chip">#${esc(s)}</span>`).join("")}</div>
    ${(t.aliases || []).length ? `<h4>Also known as</h4><div>${t.aliases.map(esc).join(", ")}</div>` : ""}
    ${row("Description", t.description)}${row("Parameters", t.parameters)}${row("Effect", t.effect)}${row("Constraints", t.constraints)}
    ${t.uses_detail.length ? `<h4>Uses</h4>${t.uses_detail.map(techLink).join("")}` : ""}
    ${t.used_by_detail.length ? `<h4>Used by</h4>${t.used_by_detail.map(techLink).join("")}` : ""}
    ${await leanFor(t.id)}
    <h4>Sources</h4>${(t.sources || []).map(srcHtml).join("") || '<div class="muted">none</div>'}
    ${(t.further_reading || []).length ? `<h4>Further reading (publication list)</h4>${t.further_reading.map((f) =>
      `<div class="src">${esc(f.citation)} <a href="${f.link}" target="_blank">list p.${f.pdf_page}</a></div>`).join("")}` : ""}`;
  $("#tdetail").scrollTop = 0;
}
$("#tdetail").addEventListener("click", (e) => { const p = e.target.dataset.page; if (p) location.hash = "page/" + p; });

// ---------------------------------------------------------------- book & slides
async function runBook() {
  const q = $("#bq").value.trim();
  if (!q) { $("#bstatus").textContent = ""; $("#blist").innerHTML = ""; return; }
  const p = new URLSearchParams({ q, kind: $("#bkind").value, chapter: $("#bchap").value, limit: 60 });
  const res = await api("/api/search?" + p);
  $("#bstatus").textContent = `${res.length} page hit${res.length === 1 ? "" : "s"}${res.length === 60 ? " (top 60)" : ""}`;
  $("#blist").innerHTML = res.map((h) => {
    if (h.kind === "book") return `<div class="card hit" data-go="page/${h.pdf_page}"><div class="meta">📖 Book · PDF p.${h.pdf_page}
      (printed ${h.printed_page ?? "–"}) · §${esc(h.section || "")} ${esc(h.section_title || "")}</div><div class="snip">${snip(h.snippet)}</div></div>`;
    if (h.kind === "slides") return `<div class="card hit" data-go="slide/${h.deck}/${h.page}"><div class="meta">🖥 Slides ${esc(h.deck)} · page ${h.page}</div>
      <div class="snip">${snip(h.snippet)}</div></div>`;
    return `<div class="card hit" data-href="${h.link}"><div class="meta">📄 2025 paper · page ${h.page}</div><div class="snip">${snip(h.snippet)}</div></div>`;
  }).join("");
}
$("#blist").addEventListener("click", (e) => {
  const c = e.target.closest(".card"); if (!c) return;
  if (c.dataset.go) location.hash = c.dataset.go; else window.open(c.dataset.href, "_blank");
});
function hl(text) {
  const words = $("#bq").value.replace(/\bOR\b/g, " ").match(/[\w\-]{3,}/g) || [];
  let h = esc(text);
  for (const w of words) h = h.replace(new RegExp(`\\b(${w.replace(/[-]/g, "\\-")}\\w*)`, "gi"), "<mark>$1</mark>");
  return h;
}
async function openPage(n) {
  const p = await api("/api/book/page/" + n);
  if (p.error) { $("#bdetail").innerHTML = `<p>No page ${n}</p>`; return; }
  $("#bdetail").innerHTML = `<div class="pager"><button data-go="page/${n - 1}">◀</button>
      <b>PDF p.${n}</b> <span class="muted">printed ${p.printed_page ?? "–"} · ch.${p.chapter ?? "–"} §${esc(p.section || "")} ${esc(p.section_title || "")}</span>
      <button data-go="page/${n + 1}">▶</button> <a href="${p.link}" target="_blank">open scanned page</a></div><pre>${hl(p.text)}</pre>`;
  $("#bdetail").scrollTop = 0;
}
async function openSlide(deck, n) {
  const s = await api(`/api/slides/${deck}/${n}`);
  if (s.error) { $("#bdetail").innerHTML = `<p>No slide ${esc(deck)} p.${n}</p>`; return; }
  $("#bdetail").innerHTML = `<div class="pager"><button data-go="slide/${deck}/${n - 1}">◀</button><b>${esc(deck)} · page ${n}</b>
    <button data-go="slide/${deck}/${n + 1}">▶</button> <a href="${s.link}" target="_blank">open slide PDF</a></div><pre>${hl(s.text)}</pre>`;
}
let SECTIONS = [];
function openSection(num) {
  const s = SECTIONS.find((x) => x.section === num);
  if (s) openPage(s.pdf_page);
}
$("#bdetail").addEventListener("click", (e) => { const g = e.target.dataset.go; if (g) location.hash = g; });
$("#toc").addEventListener("click", (e) => { const g = e.target.dataset.go; if (g) location.hash = g; });

// ---------------------------------------------------------------- publications
async function runPubs() {
  const p = new URLSearchParams({ q: $("#pq").value, section: $("#psec").value, from: $("#pfrom").value, to: $("#pto").value });
  const res = await api("/api/publications?" + p);
  $("#pstatus").textContent = `${res.length} entr${res.length === 1 ? "y" : "ies"}`;
  $("#plist").innerHTML = res.map((x) => `<div class="pub"><span class="muted">${esc(x.section)} #${x.num}${x.year ? " · " + x.year : ""}</span><br>
    ${esc(x.text)} <a href="${x.link}" target="_blank">list p.</a></div>`).join("");
}

// ---------------------------------------------------------------- MCP / API reference
const TOOL_GROUPS = [
  ["Rewrite rules for e-graph / OpenEvolve DSE (generated from Lean)", ["list_rewrite_rules", "certify_rewrites", "apply_global_rewrite"]],
  ["Transformations, errata and formulas (DSE)", ["list_transformations", "get_transformation", "list_errata", "get_erratum"]],
  ["Graphs: metrics and transformations", ["analyze_graph", "transform_graph", "fir_sfg", "graph_metric_definitions"]],
  ["Ontology and Lean", ["get_ontology", "search_concepts", "get_concept", "get_lean_source"]],
  ["FIR techniques", ["search_techniques", "get_technique", "get_outline", "list_facets"]],
  ["Book, slides, publications", ["search_book", "get_book_page", "get_book_section", "list_book_sections", "search_slides", "get_slide", "search_publications"]],
];
function schemaParams(sch) {
  const props = (sch && sch.properties) || {}, req = new Set((sch && sch.required) || []);
  const ty = (p) => p.type || (p.anyOf || []).map((x) => x.type).filter(Boolean).join(" | ") || (p.enum ? "enum" : "any");
  const rows = Object.entries(props).map(([k, p]) => `<tr><td><code>${esc(k)}</code>${req.has(k) ? " <b>*</b>" : ""}</td><td>${esc(ty(p))}</td>
    <td>${p.default !== undefined && p.default !== null ? `<code>${esc(JSON.stringify(p.default))}</code>` : ""}</td><td>${esc(p.description || "")}</td></tr>`).join("");
  return rows ? `<table class="mtab"><tr><th>Parameter</th><th>Type</th><th>Default</th><th>Meaning</th></tr>${rows}</table>` : `<p class="muted">No parameters.</p>`;
}
async function renderMcp() {
  const [i, v, T, O, X, R] = await Promise.all([api("/api/mcp-info"), api("/api/version"), api("/static/api/mcp-tools.json"), api("/api/openapi.json"), api("/api/transformations"), api("/api/rules")]);
  const kinds = R.kinds.map((k) => `${R.rules.filter((r) => r.kind === k).length} ${esc(k)}`).join(", ");
  const LV = ["proved-general", "proved-FIR", "proved-example", "construction", "book", "tested", "open"];
  const xRows = X.transformations.map((t) => { const ms = Object.entries(t.metrics || {});
    const cnt = LV.map((l) => [l, ms.filter(([, m]) => m.status === l).length]).filter(([, c]) => c);
    return `<tr><td><code>${esc(t.id)}</code></td><td><a href="#lean/c-${esc(t.onto)}">${esc(t.name)}</a></td><td>${esc(t.status)}</td>
      <td>${cnt.map(([l, c]) => `${c} ${esc(l)}`).join(", ")}</td><td>${(t.lean || []).length}</td></tr>`; }).join("");
  const base = i.mcp_url.replace(/\/mcp$/, "");
  const auth = i.auth !== "none";
  const hdr = auth ? ` --header "Authorization: Bearer $DSP_KB_TOKEN"` : "";
  const hdrJson = auth ? `,\n      "headers": { "Authorization": "Bearer \${DSP_KB_TOKEN}" }` : "";
  const byName = Object.fromEntries(T.tools.map((t) => [t.name, t]));
  const grouped = new Set(TOOL_GROUPS.flatMap((g) => g[1]));
  const groups = [...TOOL_GROUPS, ["Other", T.tools.map((t) => t.name).filter((n) => !grouped.has(n))]].filter((g) => g[1].some((n) => byName[n]));
  const toolCard = (t) => `<details class="decl"><summary><code>${esc(t.name)}</code> <span class="muted">${esc(t.description.slice(0, 140))}${t.description.length > 140 ? "…" : ""}</span></summary>
    <p>${esc(t.description)}</p>${schemaParams(t.inputSchema)}
    <p class="muted">Output schema:</p><pre>${esc(JSON.stringify(t.outputSchema, null, 1))}</pre></details>`;
  const restRows = Object.entries(O.paths).flatMap(([path, ops]) => Object.entries(ops).map(([m, op]) => `<tr><td><code>${m.toUpperCase()}</code></td><td><code>${esc(path)}</code></td>
    <td>${esc(op.summary || "")}${(op.parameters || []).length ? `<div class="muted">${op.parameters.map((q) => `${esc(q.name)}${q.in === "path" ? " (path)" : ""}`).join(", ")}</div>` : ""}</td>
    <td>${op.security && !op.security.length ? "none" : "Bearer"}</td></tr>`)).join("");
  const schemas = Object.entries(v.schemas).map(([k, u]) => `<a href="${esc(u)}" target="_blank">${esc(k)}</a>`).join(" · ");
  $("#mcpinfo").innerHTML = `<h2>Use this knowledge base from other projects</h2>
  <p>API contract <b>v${esc(v.api_version)}</b>${v.deployed_rev ? ` · deployed commit <code>${esc(v.deployed_rev.slice(0, 7))}</code>` : ""}${v.lean_version ? ` · ${esc(v.lean_version)}` : ""}.
    The same data is served over <b>MCP</b> (<code>${esc(i.mcp_url)}</code>, streamable HTTP) and <b>REST</b> (<code>${esc(base)}/api/…</code>).
    Machine-readable: <a href="/api/openapi.json" target="_blank">OpenAPI 3.1</a> · <a href="/static/api/mcp-tools.json" target="_blank">MCP tool reference</a> ·
    JSON Schemas: ${schemas} · <a href="/api/version" target="_blank">/api/version</a>. Full guide: <code>docs/API.md</code> in the repository.</p>

  <h3>For e-graph and OpenEvolve exploration: rewrite rules with Lean as the single root of trust</h3>
  <p><b>${R.count} local rewrite rules</b> (${kinds}) for equality saturation, and <b>${R.global_operators.length} global graph operators</b> for mutations.
    Each local rule is a Lean value (<code>DSP.Rules.Rule</code> in <a href="#lean/rules">Rules.lean, Rewrite rules</a>) that cannot exist without its soundness proof;
    the JSON and the egglog program below are <b>generated</b> from those values by <code>lake exe dspkb-rules</code>, never written by hand.
    They carry the hash of the Lean sources (<code>${esc((R.source_sha256 || "").slice(0, 12))}</code>) and of their content (<code>${esc((R.content_sha256 || "").slice(0, 12))}</code>);
    CI regenerates them and fails on any difference, and <code>/healthz</code> fails (so the auto-deploy rolls back) if the served files do not match the deployed Lean.</p>
  <table class="mtab"><tr><th>Step</th><th>MCP tool</th><th>REST</th></tr>
    <tr><td>Load the rules: term IR, cost model, per rule lhs/rhs, guards, egglog lines for each usable direction, cost-delta formulas, Lean names</td><td><code>list_rewrite_rules</code></td><td><code>GET /api/rules</code> (<code>?kind=</code>, <code>?safe_only=1</code>)</td></tr>
    <tr><td>The whole egglog program (datatype, guard relations, rewrites): paste and run</td><td><code>list_rewrite_rules(format="egglog")</code></td><td><a href="/api/rules?format=egglog" target="_blank"><code>GET /api/rules?format=egglog</code></a></td></tr>
    <tr><td>Check a search result in Lean: replay <code>{start, steps: [{rule, dir, path?, subst?}], expect?}</code>; the result comes with its equivalence proof</td><td><code>certify_rewrites</code></td><td><code>POST /api/rules/certify</code></td></tr>
    <tr><td>Mutate a graph with a global operator after executable precondition checks (pipeline, unfold, transpose, retime)</td><td><code>apply_global_rewrite</code></td><td><code>POST /api/rules/global</code></td></tr></table>
  <p><b>Soundness.</b> Every local rule is <b>proved-general</b> and marked <code>safe</code>: it may be used automatically in both directions. A global operator is
    <code>safe</code> only when its behaviour preservation is proved-general in Lean and the server checks all its preconditions (today: pipeline, unfold, transpose; retime is not,
    its Lean proof is still planned). The certificate checker runs where the Lean binary is built (<code>cd lean && lake build dspkb-rules</code>); <code>/api/rules/certify</code> answers 503
    until it is installed on this server${v.rules && v.rules.certifier ? " (installed here)" : " (not installed here yet)"}.</p>
  <details class="decl"><summary>Rules at a glance</summary><table class="mtab"><tr><th>id</th><th>lhs ⇄ rhs</th><th>guards</th><th>Δ mults · adds · delays</th></tr>
    ${R.rules.map((r) => `<tr><td><code>${esc(r.id)}</code></td><td><code>${esc(r.lhs)}</code> ⇄ <code>${esc(r.rhs)}</code></td><td>${r.guards.map((g) => esc(g.text)).join("; ") || "—"}</td>
      <td>${esc(r.cost_delta.mults)} · ${esc(r.cost_delta.adds)} · ${esc(r.cost_delta.delays)}</td></tr>`).join("")}</table></details>
  <p>Example certificate: <code>{"start": "(Seq (Seq (Gain 3) (Delay 2)) (Down 2))", "steps": [{"rule": "gain-delay"}, {"rule": "seq-assoc"}, {"rule": "linear-gain", "path": [1]}, {"rule": "seq-assoc", "dir": "bwd"}, {"rule": "noble-down"}], "expect": "(Seq (Seq (Down 2) (Delay 1)) (Gain 3))"}</code></p>

  <h3>For design-space exploration: Lean-verified transformations and metrics</h3>
  <p>The core of the API is the <b>transformation catalogue</b>: every structure-to-structure transformation with its precondition, what it preserves, and each metric
    (multipliers, adders, delays, critical path, sample period, power, …) as a <b>formula in the input graph's parameters</b> with a <b>proof status</b> and the
    <b>Lean 4 theorem names</b> that back it (their source comes with <code>get_transformation</code>). Every cited theorem is checked to exist at build and at <code>/healthz</code>.</p>
  <table class="mtab"><tr><th>Step</th><th>MCP tool</th><th>REST</th></tr>
    <tr><td>List transformations (filter by status)</td><td><code>list_transformations</code></td><td><code>GET /api/transformations?status=proved</code></td></tr>
    <tr><td>One transformation + Lean sources of its theorems</td><td><code>get_transformation</code></td><td><code>GET /api/transformations/{id}</code></td></tr>
    <tr><td>Evaluate a candidate graph; each value carries its evidence (<code>min_status=tested</code> keeps only Lean-backed, test-checked metrics)</td><td><code>analyze_graph</code></td><td><code>POST /api/graph/analyze</code></td></tr>
    <tr><td>Apply a transformation to a graph; returns the new graph, before/after metrics, evidence and the catalogue entry</td><td><code>transform_graph</code></td><td><code>POST /api/graph/transform</code></td></tr>
    <tr><td>Known disagreements with the book, open concerns</td><td><code>list_errata</code></td><td><code>GET /api/errata</code></td></tr></table>
  <p>Proof status of a formula: <b>proved-general</b> (Lean theorem for every graph), <b>proved-FIR</b>, <b>proved-example</b> (one book figure; the number is in <code>example</code>),
    <b>construction</b> (true by how the structure is built), <b>book</b>, <b>tested</b>, <b>open</b>. Analyzer values: <b>tested</b>, <b>book</b>, <b>derived</b>.
    A DSE tool should rank or filter by these.</p>
  <table class="mtab"><tr><th>id</th><th>Transformation</th><th>Status</th><th>Metric formulas by proof status</th><th>Lean theorems</th></tr>${xRows}</table>

  <h3>1. Connect</h3>
  <table class="mtab"><tr><th>Setting</th><th>Suggested env var</th><th>Value</th></tr>
    <tr><td>Base URL</td><td><code>DSP_KB_URL</code></td><td><code>${esc(base)}</code> (internal network / VPN only)</td></tr>
    <tr><td>Token</td><td><code>DSP_KB_TOKEN</code></td><td>${auth ? "the server's <code>ACCESS_TOKEN</code> (in <code>~/dsp-kb/.env</code> on the server; never commit it)" : "not required on this deployment"}</td></tr></table>
  <p>Every request except <code>/healthz</code> sends <code>Authorization: Bearer $DSP_KB_TOKEN</code>. Rotate by editing <code>.env</code> and running <code>systemctl --user restart dsp-kb</code>.</p>
  <h4>Claude Code</h4><pre>claude mcp add --transport http dsp-kb ${esc(i.mcp_url)}${esc(hdr)}</pre>
  <h4>Any MCP client (JSON config)</h4><pre>{
  "mcpServers": {
    "dsp-kb": {
      "type": "http",
      "url": "${esc(i.mcp_url)}"${esc(hdrJson)}
    }
  }
}</pre>
  <h4>REST</h4><pre>curl -H "Authorization: Bearer $DSP_KB_TOKEN" "$DSP_KB_URL/api/version"
curl -H "Authorization: Bearer $DSP_KB_TOKEN" "$DSP_KB_URL/api/transformations?status=proved"
curl -H "Authorization: Bearer $DSP_KB_TOKEN" -H 'content-type: application/json' \\
     -d '{"graph": {"kind": "dfg", "nodes": [{"id": "a", "op": "add", "time": 1}], "edges": []}}' "$DSP_KB_URL/api/graph/analyze"</pre>

  <h3>2. Health and version</h3>
  <p><code>GET /healthz</code> (no auth) returns <code>ok</code>, or 500 listing inconsistencies between the catalogue, errata and the Lean sources (the auto-deploy then rolls back).
    <code>GET /api/version</code> returns the API version, deployed commit, schema links, changelog and deprecations. Every <code>/api</code> response carries <code>X-KB-API-Version</code>:
    check the major version at start-up.</p>

  <h3>3. MCP tools (${T.tools.length})</h3>
  ${groups.map(([g, names]) => `<h4>${esc(g)}</h4>${names.filter((n) => byName[n]).map((n) => toolCard(byName[n])).join("")}`).join("")}
  <p class="muted">Resources: <code>dsp-kb://techniques.json</code> (whole technique catalogue) and <code>dsp-kb://technique/{id}</code>.</p>

  <h3>4. REST endpoints (${Object.keys(O.paths).length})</h3>
  <table class="mtab"><tr><th>Method</th><th>Path</th><th>What</th><th>Auth</th></tr>${restRows}</table>

  <h3>5. Data contracts</h3>
  <p>Catalogue metrics are <code>{formula, status, lean?, fir?, example?, note?}</code>; <code>status</code> ∈ proved-general, proved-FIR, proved-example, construction, book, tested, open.
    Trust a formula only as far as its status; one-figure numbers appear only under <code>example</code>. Ids are stable and never reused (transformation ids, T001–T162, E01…, concept ids,
    cited Lean names). Schemas: ${schemas}.</p>

  <h3>6. Versioning and deprecation</h3>
  <ul><li><b>MAJOR</b>: something removed or renamed, or a type or meaning changed (fields, routes, tools, parameters, enum values).</li>
    <li><b>MINOR</b>: additions (fields, routes, tools, optional parameters, enum values). Clients must ignore unknown fields.</li>
    <li><b>PATCH</b>: fixes and data updates that keep every shape (new transformations, errata, concepts).</li>
    <li>Deprecated items are announced in <code>/api/version</code> (with replacement and removal version), keep working for at least one MINOR release, and go only in the next MAJOR.</li>
    <li>CI (<code>tools/api_check.py</code>) fails if the spec, the routes, the MCP tools and the data files disagree.</li></ul>
  <h4>Deprecations</h4>${v.deprecations.length ? `<ul>${v.deprecations.map((d) => `<li>${esc(JSON.stringify(d))}</li>`).join("")}</ul>` : `<p class="muted">None.</p>`}
  <h4>Changelog</h4><ul>${v.changelog.map((c) => `<li><b>${esc(c.version)}</b> (${esc(c.date)}): ${c.changes.map(esc).join(" ")}</li>`).join("")}</ul>`;
}

// ---------------------------------------------------------------- init
(async function init() {
  // the Resources tabs (techniques, book, slides, publications) need the server's data; the public static site has none,
  // so a failure here must not stop the Explorer and the Lean knowledge base
  try {
  FACETS = await api("/api/facets");
  fillSelect($("#f-level"), FACETS.levels);
  fillSelect($("#f-relevance"), FACETS.relevance);
  fillSelect($("#f-special"), FACETS.special_cases);
  fillSelect($("#f-tag"), FACETS.tags);
  document.querySelectorAll("#tab-tech select[data-k]").forEach((s) => s.addEventListener("change", runTech));
  OUTLINE = await api("/api/outline");
  $("#tq").addEventListener("input", debounce(runTech));
  $("#firOnly").addEventListener("change", runTech);
  $("#bq").addEventListener("input", debounce(runBook, 250));
  $("#bkind").addEventListener("change", runBook);
  $("#bchap").addEventListener("change", runBook);
  for (let c = 1; c <= 18; c++) $("#bchap").insertAdjacentHTML("beforeend", `<option value="${c}">Chapter ${c}</option>`);
  ["#pq", "#pfrom", "#pto"].forEach((s) => $(s).addEventListener("input", debounce(runPubs)));
  $("#psec").addEventListener("change", runPubs);
  ["Journal Publications", "Conference Publications", "Books", "Book Chapters", "US Patents (Issued)"].forEach((s) =>
    $("#psec").insertAdjacentHTML("beforeend", `<option>${s}</option>`));
  SECTIONS = await api("/api/book/sections");
  $("#toc").innerHTML = SECTIONS.map((s) => `<div class="s l${s.section.split(".").length}">
    <span class="linkish" data-go="page/${s.pdf_page}">${esc(s.section)} ${esc(s.title)}</span> <span class="muted">p.${s.printed_page}</span></div>`).join("");
  } catch (e) { console.warn("resources unavailable:", e.message); }
  await window.LeanTab.init();
  for (const f of [runTech, runPubs, renderMcp]) { try { await f(); } catch (e) { /* resources unavailable */ } }
  route();
})();
