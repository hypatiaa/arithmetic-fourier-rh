/* Shared keyword search for the full and minimal Proof Atlas. */
const AtlasSearch = (() => {
  const batchSize = 10;
  const fold = text => text.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase();
  const tokens = text => fold(text).match(/[\p{L}\p{N}]+/gu) || [];
  const pieces = value => Array.isArray(value) ? value.flatMap(pieces)
    : value && typeof value === "object" ? Object.values(value).flatMap(pieces)
    : typeof value === "string" && !/^(?:https?:|\.\.\/|evidence\/)/.test(value) ? [value] : [];

  function lookup(index, query) {
    const words = [...new Set(tokens(query))];
    if (!words.length) return [];
    const phrase = words.join(" ");
    return index.flatMap(item => {
      if (!words.every(word => item.searchText.includes(word))) return [];
      const titleHits = words.filter(word => item.titleText.includes(word)).length;
      const score = (item.titleText.includes(phrase) ? words.length + 1 : 0) + titleHits;
      return [{item, score}];
    }).sort((a, b) => b.score - a.score || a.item.order - b.item.order).map(hit => hit.item);
  }

  function excerpt(item, query) {
    const words = tokens(query);
    const part = item.parts.find(s => words.some(word => fold(s).includes(word))) || item.parts[0] || "";
    const position = words.map(word => fold(part).indexOf(word)).filter(i => i >= 0);
    const start = Math.max(0, (position.length ? Math.min(...position) : 0) - 36);
    const trimmed = part.slice(start, start + 155).trim();
    return (start ? "…" : "") + trimmed + (start + 155 < part.length ? "…" : "");
  }

  function mount(root, {nodes, routes, nodeHref, evidencePrefix = "", small = false}) {
    const routeByNode = new Map();
    for (const route of routes) {
      for (const id of route.steps) if (!routeByNode.has(id)) routeByNode.set(id, route.title);
    }
    const graphEntries = nodes.flatMap(node => {
      const route = routeByNode.get(node.id);
      const href = route ? nodeHref(node.id, route) : node.url;
      if (!href) return [];
      return [{
        title: node.label || node.id,
        href,
        kind: "Proof step",
        parts: pieces([AtlasEST.searchable(node.id,small), node.desc, node.summary, node.status, node.ref, node.code,
                       node.formula, node.evidence, node.relatedLinks, node.id, route]),
      }];
    });
    const declarations = nodes.flatMap(node => AtlasEST.searchEntries(node, small));
    const entries = graphEntries.concat(declarations, (window.ATLAS_EVIDENCE_SEARCH || []).map(entry => ({
      title: entry.title,
      href: evidencePrefix + entry.href,
      kind: entry.kind,
      parts: entry.parts,
    })));
    const index = entries.map((entry, order) => ({
      ...entry,
      order,
      titleText: tokens(entry.title).join(" "),
      searchText: tokens([entry.title, ...entry.parts].join(" ")).join(" "),
    }));

    root.innerHTML = `<form role="search" aria-label="Proof Atlas">
      <label for="atlas-search-query">Search Proof Atlas</label>
      <div class="atlas-search-controls">
        <input id="atlas-search-query" type="search" maxlength="200"
          placeholder="Search titles and text" aria-controls="atlas-search-results">
        <button type="submit">Search</button>
      </div>
    </form>
    <p class="atlas-search-status" role="status" hidden></p>
    <ol id="atlas-search-results" hidden></ol>
    <button type="button" class="atlas-search-more" hidden>Show more results</button>`;
    const form = root.querySelector("form");
    const input = root.querySelector("input");
    const status = root.querySelector("[role=status]");
    const results = root.querySelector("ol");
    const more = root.querySelector(".atlas-search-more");
    let hits = [];
    let shown = 0;

    function showMore() {
      const end = Math.min(shown + batchSize, hits.length);
      for (const hit of hits.slice(shown, end)) {
        const row = document.createElement("li");
        const link = document.createElement("a");
        link.href = hit.href;
        link.textContent = hit.title;
        const kind = document.createElement("span");
        kind.textContent = hit.kind;
        const body = document.createElement("p");
        body.textContent = excerpt(hit, input.value);
        row.append(link, kind, body);
        results.append(row);
      }
      shown = end;
      more.hidden = shown >= hits.length;
    }

    function search() {
      const active = tokens(input.value).length > 0;
      hits = active ? lookup(index, input.value) : [];
      shown = 0;
      results.replaceChildren();
      results.hidden = !hits.length;
      status.hidden = !active;
      status.textContent = active ? (hits.length
        ? `${hits.length} result${hits.length === 1 ? "" : "s"}`
        : "No matching titles or text.") : "";
      showMore();
    }

    input.addEventListener("input", search);
    input.addEventListener("keydown", event => {
      if (event.key === "Escape") {
        input.value = "";
        search();
      }
    });
    form.addEventListener("submit", event => {
      event.preventDefault();
      search();
      results.querySelector("a")?.focus();
    });
    more.addEventListener("click", () => {
      const next = shown;
      showMore();
      results.children[next]?.querySelector("a").focus();
    });
  }

  return {mount};
})();
