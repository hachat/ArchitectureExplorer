/* Public static site only (added by tools/build_static.py): there is no server, so every /api call is answered by the
 * knowledge base's own Python modules (app/static_api.py) running in the browser with Pyodide, and absolute /static and
 * /lean-src paths are mapped under the site's base path (GitHub Pages serves a project site from /<repo>/). */
(() => {
  const BASE = new URL(".", document.baseURI).pathname;   // e.g. "/parhi-dsp-explorer/"
  const origFetch = window.fetch.bind(window);
  let boot = null, toast = null;
  const say = (t) => {
    if (!toast) { toast = document.createElement("div"); toast.className = "py-toast"; document.body.appendChild(toast); }
    toast.textContent = t; toast.style.display = t ? "block" : "none";
  };
  const loadScript = (src) => new Promise((ok, bad) => { const s = document.createElement("script"); s.src = src; s.onload = ok; s.onerror = bad; document.head.appendChild(s); });
  function engine() {
    if (!boot) boot = (async () => {
      say("Starting the knowledge-base engine (Python in your browser, first time only)…");
      await loadScript(BASE + "pyodide/pyodide.js");
      const py = await loadPyodide({ indexURL: BASE + "pyodide/" });
      const files = await (await origFetch(BASE + "py/manifest.json")).json();
      for (const f of files) {   // the app/ layout: modules at /app, data under /app/static
        const data = new Uint8Array(await (await origFetch(BASE + f.url)).arrayBuffer());
        const path = "/app/" + f.path; py.FS.mkdirTree(path.slice(0, path.lastIndexOf("/"))); py.FS.writeFile(path, data);
      }
      py.runPython("import sys; sys.path.insert(0, '/app'); import static_api");
      say("");
      return py.globals.get("static_api").handle;
    })().catch((e) => { say("The knowledge-base engine could not start: " + e); throw e; });
    return boot;
  }
  window.fetch = async (input, init = {}) => {
    const u = new URL(typeof input === "string" ? input : input.url, location.href);
    if (u.origin === location.origin) {
      let path = u.pathname;
      if (path.startsWith(BASE)) path = "/" + path.slice(BASE.length);
      if (path.startsWith("/api/")) {
        const handle = await engine();
        const r = handle((init.method || "GET").toUpperCase(), path, u.search, typeof init.body === "string" ? init.body : "");
        const [status, body] = r.toJs(); r.destroy();
        return new Response(body, { status, headers: { "Content-Type": "application/json" } });
      }
      if (path.startsWith("/static/") || path.startsWith("/lean-src/")) return origFetch(BASE + path.slice(1) + u.search, init);
    }
    return origFetch(input, init);
  };
  // the book, slides, techniques and publications are not public: their links explain that instead of opening an empty page
  const OFF = /^#(page\/|section\/|slide\/|T\d{3}$|tech$|book$|pubs$|mcp$)/;
  document.addEventListener("click", (e) => {
    const a = e.target.closest && e.target.closest("a[href]"); if (!a) return;
    const h = a.getAttribute("href");
    if (OFF.test(h) || /^\/?files\//.test(h)) {
      e.preventDefault(); e.stopPropagation();
      say(`The book text, slides and PDFs are not part of the public version${/^#page\//.test(h) ? ` (this link points to pdf page ${h.slice(6)})` : ""}.`);
      setTimeout(() => say(""), 4000);
    }
  }, true);
  window.addEventListener("hashchange", (e) => { if (OFF.test(location.hash)) { e.stopImmediatePropagation(); history.replaceState(null, "", "#explorer"); } });
  window.addEventListener("load", () => setTimeout(engine, 300));   // warm up while the page draws
})();
