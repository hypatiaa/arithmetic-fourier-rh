/* A source color is independent of a mathematical viewpoint or proof status. */
const AtlasTopics = (() => {
 const palette={
  "FVLT":"#c4efa2","Alpöge · Sernau · Liu":"#53d7ff","OpenAI":"#c4a5ec",
  "AxiomMath":"#ff94c1","Public libraries · Mathlib / PhysLib":"#d2d8e0","Mercuri–Mehta":"#f5d366",
  "DataDot Foundation":"#52e0b2","BLGGT and collaborators":"#f99187",
  "Harris–Labesse":"#dbd275","Yamana":"#64c3ae","Open obligation":"#ffb477"
 };
 const focus={
  bsdHeckePair:["Frog","Quadratic twist sign"],
  bsdGaussian:["Frog","Gaussian traces on 17 and 34"],
  bsdTunnell:["Frog","Tunnell’s count and descent"],
  bsdRankWindow:["Bird","Analytic rank from a weighted sum"],
  oaiWeakBSD:["Bird","Weak BSD rank theorem"],
  bsdLeading:["Bird","Rank and the leading coefficient"]
 };
 const rankSource="https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L356-L378";
 const rankText="Elliptic RH puts the nontrivial zeros of the curve’s L-function on the line Re(s) = 1 in this normalization. The triangular weight then isolates the order of vanishing at s = 1 in the limit. The next step applies the Lean-verified weak BSD theorem to identify the order of vanishing with algebraic rank. Finite windows alone cannot certify it.";
 const info="Follow the two twists from finite point counts to the rank theorem. The leading coefficient requires a separate argument.";
 const group="Alpöge · Sernau · Liu";
 function source(n) {
   if(n.id==="oaiWeakBSD")return "OpenAI";
   if(focus[n.id])return "FVLT";
   if (["open","fvltOpen"].includes(n.kind)) return "Open obligation";
   if (["liu","liu_heavy","alpoge_heavy","minimal"].includes(n.kind)||/^https:\/\/github.com\/(TomasOrtega|lsernau)\//.test(n.url||"")||n.id==="erhAlpogeStub")return group;
   if (n.id.startsWith("oai"))return "OpenAI";
   if (n.kind==="axiommath")return "AxiomMath";
   if (/github\.com\/(leanprover-community|[^/]+\/(?:PhysLib|PhysLean)\/)/i.test(n.url||"")&&n.kind!=="target")return "Public libraries · Mathlib / PhysLib";
   if (n.id==="r5Mercuri")return "Mercuri–Mehta";
   if (n.url?.includes("/DataDotFoundation/"))return "DataDot Foundation";
   if (n.id==="ext_blggt")return "BLGGT and collaborators";
   if (n.id==="ext_harris")return "Harris–Labesse";
   if (n.id==="ext_yamana")return "Yamana";
   if (["ours","kernel","fvltWritten","fvltChecked","fvltFinite"].includes(n.kind)||n.url?.includes("/hypatiaa/FVLT/"))return "FVLT";
   return "";
 }
 const color=n=>palette[n.atlasSource]||colors[n.kind];
 const isRoute=r=>r.title==="Gaussian twists and BSD";
 let initialTitle,originalHeader;
 function init(data,small){

   initialTitle=document.title;
   originalHeader=document.querySelector("header .crumb + span").textContent;
   const present=new Set();
   for(const n of data.nodes){
     n.atlasSource=source(n);present.add(n.atlasSource);
     if(!focus[n.id])continue;
     const [view,title]=focus[n.id];
     n.label="BSD · "+title;
     n.viewpoint=view;
     if(n.id==="bsdRankWindow"){
       if(small)n.summary=n.full_weight=n.evidence.verified=rankText;
       else n.desc=rankText;
     }
     if(small){
       n.evidence.title=n.label;
       n.evidence.remaining=n.elegance_note=info;
     }
   }
   data.routes.find(isRoute).info=info;
   const key=document.querySelector(".rail .key");
   key.replaceChildren();
   for (const [name,ink] of Object.entries(palette))if(present.has(name)||name.startsWith("Public libraries")){
      const row=document.createElement("span"),dot=document.createElement("i");
      dot.className="dot";dot.style.background=ink;
      row.append(dot,name);key.append(row);
   }
   const legend=document.createElement("details");legend.id="sourceKey";
   const summary=document.createElement("summary");summary.textContent="Source colors and viewpoints";
   legend.append(summary,key.cloneNode(true));
   const hint=document.createElement("p");hint.textContent="Bird looks from high above. Frog works on or below the surface. Color identifies the source. Amber marks an open obligation.";
   legend.append(hint);
   document.querySelector(".inspector").before(legend);
   const style=document.createElement("style");
   style.textContent=`
    .rail .key{max-height:11rem;overflow:auto}
    #sourceKey{margin:8px 16px;font-size:13px;color:#d2d8e0}
    #sourceKey summary{cursor:pointer}
    #sourceKey .key{display:flex;flex-wrap:wrap;gap:8px 16px;padding:12px 0}
    #sourceKey .key span{display:flex;align-items:center;gap:6px}
    #sourceKey .key i{width:9px;height:9px;border-radius:100%}
    body.bsdFocus header{height:auto;min-height:49px;padding-block:8px}
    body.bsdFocus .workspace{min-width:0}
    .topicNote{padding:.6rem 0;line-height:1.55;font-size:13px;overflow-wrap:anywhere}
    .topicNote a{display:inline-block;margin-right:1em;color:#9de7fa}
    body.bsdFocus header>a:not(.bsdReturn),body.bsdFocus header .source,body.bsdFocus header #towerNav,
    body.bsdFocus #cancellationAtlasNav,body.bsdFocus .mapControls>a[href="#alpoge-erh"],
    body.bsdFocus .labStrip,body.bsdFocus #weightDrawer,body.bsdFocus #arcadeDrawer,
    body.bsdFocus #topicIndex,body.bsdFocus .workspaceNav,body.bsdFocus .rail .key,
    body.bsdFocus #birdView,body.bsdFocus #perspective,body.bsdFocus .layerLegend{display:none!important}
    body.bsdFocus header .crumb+span,body.bsdFocus header .honestyPill{display:inline!important}
    body.bsdFocus header{flex-wrap:wrap}
   `;
   document.head.append(style);
   const ret=document.querySelector("header>a");
   if(small&&ret)ret.classList.add("bsdReturn");
   const note=document.createElement("div");note.id="sourceNote";note.className="topicNote";
   document.getElementById("detailName").after(note);
 }
 function show(n,r,active){
   const bsd=active&&(isRoute(r)||!!focus[n.id]);
   document.body.classList.toggle("bsdFocus",bsd);
   const header=document.querySelector("header .crumb + span");
   header.textContent=bsd?"BSD":originalHeader;
   document.title=bsd?n.label+" · Proof Atlas":initialTitle;
   const note=document.getElementById("sourceNote");note.replaceChildren();
   const badge=document.getElementById("honestyPill");
   if(badge){
      badge.textContent=bsd?"Birch and Swinnerton-Dyer":"Candidate Proof Walkthrough · NOT a verified proof of RH";
      document.querySelector(".bsdReturn").href=bsd?"../index.html#path?walk=Gaussian%20twists%20and%20BSD&node="+(focus[n.id]?n.id:"sectionTeeth"):"../#liu-ab-evidence";
   }else document.getElementById("minimalSpineNav").href=bsd?"liu-minimal/index.html#node?id="+(focus[n.id]?n.id:"vhClock")+"&route=route_bsd_hecke":"liu-minimal/";
   note.hidden=!n.atlasSource&&!n.viewpoint;

   note.style.color=color(n);
   if(n.atlasSource)note.append(n.atlasSource);
   const dependency=(label,href)=>{
     const a=document.createElement("a");a.href=href;a.textContent=label+" ↗";a.style.color="#d2d8e0";
     a.target="_blank";a.rel="noopener noreferrer";note.append(document.createElement("br"),a);
   };
   if(n.id==="exactEmbed"){
     dependency("Imported library · PhysLib ket and qubit types","https://github.com/leanprover-community/physlib/blob/9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0/QuantumInfo/States/Pure/Braket.lean#L40");
     dependency("Import chain · Evaluate → Realize → Branch → Walker → VernierPhoton","https://github.com/hypatiaa/FVLT/blob/c56febcadeecfb6d4de4d8756893eb1b0a5cc848/Lean/projects/serena-exact-fock/VernierPhoton.lean#L1-L4");
   }
   if(n.id==="exactPhoton")dependency("Imported library · Mathlib via ArithmeticWalk","https://github.com/hypatiaa/FVLT/blob/c56febcadeecfb6d4de4d8756893eb1b0a5cc848/Lean/projects/serena-exact-fock/ArithmeticWalk.lean#L1-L2");
   if(n.viewpoint){
     note.append(" · ",n.viewpoint==="Bird"?"Bird · High-level view":"Frog · On or below the surface");
     if(n.id==="oaiWeakBSD"){dependency("Lean 4.34.1 · Replay and axioms",(badge?"../":"")+"evidence/bsd-rank/index.html");}
     if(n.id==="bsdLeading"){
       const a=document.createElement("a");a.href="https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf#page=3";
       a.textContent="OpenAI · Separate low-corank leading-term theorem ↗";a.style.color=palette.OpenAI;a.target="_blank";a.rel="noopener noreferrer";note.append(document.createElement("br"),a);
     }
     if(n.id==="bsdRankWindow"){
       const a=document.createElement("a");a.href=rankSource;a.style.color=palette.OpenAI;a.textContent="OpenAI · Elliptic RH · Corollary 1.4 ↗";a.target="_blank";a.rel="noopener noreferrer";
       note.append(document.createElement("br"),a);
     }
   }
 }
 return {init,show,color,isRoute,focus};
})();
