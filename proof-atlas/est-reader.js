/* Offline theorem readings stay in the inspector that owns the selection. */
const AtlasEST = (() => {
  const {records, full, minimal, notes} = ESTCatalog;
  function el(tag, text) {
    const item = document.createElement(tag);
    if (text !== undefined) item.textContent = text;
    return item;
  }
  function keys(id, small) { return (small ? minimal : full)[id] || []; }
  function searchable(id, small) {
    return [notes[id] || "", ...keys(id,small).flatMap(k => {
      const r = records[k]; return [r.name, ...r.paragraphs];
    })];
  }
  function searchEntries(node, small) {
    return keys(node.id, small).map(key => {
      const r = records[key];
      const query = new URLSearchParams(small ? {id: node.id} : {node: node.id});
      query.set("theorem", key);
      return {title: r.name, kind: ESTCatalog.contextOnly.includes(node.id) ? "Related Lean" : "Lean theorem", href: (small ? "#node?" : "#est?") + query,
              parts: [node.label || node.id, ...r.paragraphs, r.signature]};
    });
  }
  function compare(r, small) {
    const d=el("section");
    const kind = r.kind;
    const label = kind === "excerpt" ? "Lean excerpt" : kind && !["theorem","lemma","axiom"].includes(kind) ? "Lean " + kind : "Lean statement";
    d.append(el("h4",label),el("pre",r.signature));
    if (r.scope?.length) {
      const context=el("details");
      context.append(el("summary","Variables and assumptions declared in this section"),el("pre",r.scope.join("\n")));
      d.append(context);
    }
    if (r.translation) {
      d.append(el("p","Lean "+r.leanVersion+" replayed this declaration."));
      const audit=el("details");
      audit.append(el("summary","Show compiler details"),el("pre",r.translation));
      d.append(audit);
    } else {
      d.append(el("small", r.method==="Edited reading" ? "Edited English reading of the linked Lean source." : r.method==="Lean syntax" ? "EST reading from the pinned Lean source. Lean checked the source syntax." : "EST reading from the source signature. Mathematical notation follows the declaration."));
    }
    if(r.audit)for(const [name,url] of [["Compiler and axiom receipt",r.audit],["Module replay",r.kernel]]){
      const link=el("a",name+" ↗");link.href=url;link.target="_blank";link.rel="noopener noreferrer";d.append(link);
    }
    if (r.proofStatus) d.append(el("p",r.proofStatus));
    if (r.sourceNote) d.append(el("p",r.sourceNote));
    else {
      const a=el("a",r.source.startsWith("https:")?"Open the pinned Lean source ↗":"Open Lean source ↗");
      a.href=(small && !r.source.startsWith("https:") ? "../" : "") + r.source;
      a.target="_blank";a.rel="noopener noreferrer";d.append(a);
    }
    return d;
  }
  function readingColumns(r, small) {
    const english=el("section");
    english.append(el("h4","Plain English"));
    for (const paragraph of r.paragraphs) english.append(el("p",paragraph));
    const columns=el("div");
    columns.className="est-comparison";
    columns.append(english,compare(r,small));
    return columns;
  }
  function showRelated(host, fullNodeIds) {
    for (const id of fullNodeIds) {
      for (const key of keys(id,false)) {
        const r=records[key], item=el("details");
        item.append(el("summary",r.name),readingColumns(r,true));
        host.append(item);
      }
    }
  }
  function show(node, small=false) {
    const host=document.getElementById("est-reading");
    const ids=keys(node.id,small);
    const query=new URLSearchParams(location.hash.split("?")[1] || "");
    const preferred=query.get("node")===node.id || query.get("id")===node.id ? query.get("theorem") : "";
    const identity=[small,node.id,preferred||""].join("/");
    if (host.dataset.selection===identity) return;
    host.dataset.selection=identity;
    delete host.dataset.theorem;
    host.replaceChildren();host.hidden=!ids.length && !notes[node.id];
    if (host.hidden) return;
    if (notes[node.id]) host.append(el("h3","This step in plain English"),el("p",notes[node.id]));
    if (!ids.length) {
      host.append(el("small","No matching Lean declaration is linked to this step."));
      return;
    }
    if(ESTCatalog.contextOnly.includes(node.id))host.append(el("small","Related Lean only. The statement below does not establish the full claim above."));
    const body=el("div");
    const choices = ids.map(k=>records[k].name);
    function render(k) {
      const r=records[k];
      body.replaceChildren();
      body.append(el("h3",r.name),readingColumns(r,small));
      host.dataset.theorem=k;
    }
    if (ids.length>1) {
      const label=el("label","Read a theorem ");
      const select=el("select");
      for(const [i,k] of ids.entries()) {
        const r=records[k], extra=choices.indexOf(r.name)!==choices.lastIndexOf(r.name);
        select.add(new Option(r.name+(extra?" · "+r.source.split("/").at(-1): ""),k));
      }
      select.value=ids.includes(preferred)?preferred:ids[0];
      select.onchange=()=>{
        const q=new URLSearchParams(small ? {id:node.id} : {node:node.id});
        q.set("theorem",select.value);
        history.replaceState(null,"",(small?"#node?":"#est?")+q);
        host.dataset.selection=[small,node.id,select.value].join("/");
        render(select.value);
      };
      label.append(select);host.append(label);
    }
    render(ids.includes(preferred)?preferred:ids[0]);host.append(body);
  }
  return {show,showRelated,searchable,searchEntries,has:id=>!!full[id]?.length};
})();

document.addEventListener("click", event => {
  const button = event.target.closest("[data-est-inline]");
  if (!button) return;
  const reading = document.getElementById(button.getAttribute("aria-controls"));
  if (!reading) return;
  reading.hidden = !reading.hidden;
  button.setAttribute("aria-expanded", String(!reading.hidden));
});
