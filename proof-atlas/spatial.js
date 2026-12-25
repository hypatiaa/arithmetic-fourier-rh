// Build once per snapshot. No persistent coordinates, server, or animation loop.
window.AtlasSpatial = function (graph, catalog, which) {
  const ids = graph.nodes.map(n=>n.id).sort(), n=ids.length;
  const index=new Map(ids.map((id,i)=>[id,i])), links=new Map(), owners=new Map();
  const add=(src,dst,weight,kind)=>{
    if(src===dst || !index.has(src) || !index.has(dst))return;
    const a=index.get(src), b=index.get(dst), key=Math.min(a,b)*n+Math.max(a,b);
    if((links.get(key)?.weight||0)<weight)links.set(key,{src,dst,a,b,weight,kind});
  };
  for(const route of graph.routes){
    if(route.kind==='summary')continue;
    route.steps.slice(1).forEach((id,i)=>add(route.steps[i],id,/comparison/i.test(route.kind)?.19:.35,'route'));
  }
  for(const [a,b,type] of graph.overviewLayout?.full?.links||[]){
    if(type!=='summary')add(a,b,type==='reference'?.62:.22,type);
  }
  for(const e of graph.edges||[])add(e.src,e.dst,e.kind==='MP_DEPENDS'?1:e.kind==='MP_VERIFIED_BY'?.56:.23,e.kind);
  for(const node of graph.nodes){
    for(const id of node.dependsOn||[])add(id,node.id,1,'dependency');
    for(const key of catalog[which][node.id]||[]){
      if(!owners.has(key))owners.set(key,[]);
      owners.get(key).push(node.id);
    }
  }
  for(const [key,refs] of Object.entries(window.AtlasSourceRefs||{})){
    for(const id of owners.get(key)||[])for(const ref of refs){
      for(const parent of owners.get(ref)||[])add(parent,id,.86,'source');
    }
  }
  const edges=[...links.values()].sort((l,r)=>l.a-r.a||l.b-r.b);
  const evidence=edges.filter(e=>['source','dependency','MP_DEPENDS'].includes(e.kind));
  let cache;
  function solve(){
    if(cache)return cache;
    const vector=()=>new Float64Array(n), x=vector(),y=vector(),z=vector(),dx=vector(),dy=vector(),dz=vector(),degree=vector();
    const radius=Math.max(2,Math.sqrt(n)*.64);
    // Seed small connected groups together, strongest links first.
    const group=ids.map((_,i)=>i), size=ids.map(()=>1);
    function root(i){while(group[i]!==i)i=group[i];return i}
    for(const edge of [...edges].sort((a,b)=>b.weight-a.weight)){
      const a=root(edge.a),b=root(edge.b);
      if(a!==b && size[a]+size[b]<=28){
        group[b]=a; size[a]+=size[b];
      }
    }
    for(let i=0;i<n;i++){
      let seed=2166136261;
      for(const ch of ids[root(i)])seed=Math.imul(seed^ch.charCodeAt(0),16777619);
      const rand=()=>((seed=Math.imul(seed,1664525)+1013904223)>>>0)/4294967296;
      const angle=rand()*Math.PI*2, r=radius*Math.sqrt(rand());
      z[i]=radius*(rand()-.5);
      for(const ch of ids[i])seed=Math.imul(seed^ch.charCodeAt(0),16777619);
      x[i]=r*Math.sin(angle)+3*(rand()-.5);
      y[i]=r*Math.cos(angle)+3*(rand()-.5);
    }
    for(const {a,b,weight} of edges){degree[a]+=weight;degree[b]+=weight}
    // Short strong springs for recorded dependencies, soft ones for reading order.
    // Local repulsion uses a grid in the default viewing plane to avoid stacking.
    const next=new Int32Array(n), stride=Math.ceil(4*radius)+100;
    const cells=new Map();
    for(let pass=0;pass<170;pass++){
      dx.fill(0);dy.fill(0);dz.fill(0);cells.clear();
      for(const {a,b,weight} of edges){
        const u=x[b]-x[a],v=y[b]-y[a],w=z[b]-z[a],d=Math.sqrt(u*u+v*v+w*w)+1e-7;
        const f=.19*weight*(1-(2.3-weight)/d);
        dx[a]+=f*u;dy[a]+=f*v;dz[a]+=f*w;
        dx[b]-=f*u;dy[b]-=f*v;dz[b]-=f*w;
      }
      for(let i=0;i<n;i++){
        const key=Math.floor(x[i]/3)*stride+Math.floor(y[i]/3);
        for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++){
          for(let j=cells.get(key+a*stride+b)??-1;j>=0;j=next[j]){
            const u=x[i]-x[j],v=y[i]-y[j],d2=u*u+v*v;
            if(d2>=9)continue;
            const f=.135*(1-d2/9)/(d2+.02);
            dx[i]+=u*f;dy[i]+=v*f;dx[j]-=u*f;dy[j]-=v*f;
          }
        }
        next[i]=cells.get(key)??-1;cells.set(key,i);
      }
      const limit=1.5*(1-pass/170)+.02;
      for(let i=0;i<n;i++){
        const g=.08/radius, mass=Math.max(1,degree[i]*.4);
        const u=(dx[i]-x[i]*g)/mass,v=(dy[i]-y[i]*g)/mass;
        const step=Math.min(1,limit/(Math.sqrt(u*u+v*v)+1e-8));
        x[i]+=u*step;y[i]+=v*step;z[i]+=dz[i]*.55/mass;
      }
    }
    cache=new Map(ids.map((id,i)=>[id,[x[i]*3.35/radius,y[i]*2/radius,z[i]*3/radius]]));
    return cache;
  }
  return {solve,evidence};
};
function paintSpatialEvidence(pen, spatial, view, cur, hover) {
  pen.save();
  for (const {src,dst,kind} of spatial.evidence) {
    const a=view[src], b=view[dst];
    if (!a || !b) continue;
    const lit=[src,dst].includes(hover || cur);
    pen.lineWidth=lit?2.4:1.3;
    pen.strokeStyle=lit?"#9fe6ff":"#75cbffaa";
    pen.setLineDash(kind==="source"?[2,3]:[]);
    pen.beginPath();pen.moveTo(a[0],a[1]);pen.lineTo(b[0],b[1]);pen.stroke();
  }
  pen.restore();
}
