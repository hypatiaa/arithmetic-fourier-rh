// Snapshot-scoped graph. Only prerequisites and source references determine depth and distance.
window.ProofMap = function(graph,catalog,edition) {
  const ids=graph.nodes.map(n=>n.id).sort(), parents=new Map(), children=new Map(), adj=new Map(), owner=new Map();
  const links=new Map(),context=new Map();
  for(const id of ids){
    parents.set(id,new Set()); children.set(id,new Set()); adj.set(id,new Set());
    for(const k of catalog?.[edition]?.[id]||[]){
      if(!owner.has(k))owner.set(k,[]);
      owner.get(k).push(id);
    }
  }
  const pair=(a,b)=>a<b?a+'|'+b:b+'|'+a;
  function add(a,b,kind) {
    if(!adj.has(a)||!adj.has(b)||a===b)return;
    const id=pair(a,b);
    if(kind==='dep'||kind==='ref'){
      if(kind==='ref'&&links.has(id))return;
      if(kind==='dep'&&links.get(id)?.kind==='ref'){
        const old=links.get(id);parents.get(old.b).delete(old.a);children.get(old.a).delete(old.b);
      }
      parents.get(b).add(a);children.get(a).add(b);adj.get(a).add(b);adj.get(b).add(a);
      links.set(id,{a,b,kind});
    }else if(!context.has(id))context.set(id,{a,b,kind});
  }
  for(const n of graph.nodes) for(const p of n.dependsOn||[])add(p,n.id,'dep');
  for(const e of graph.edges||[])add(e.src,e.dst,e.kind==='MP_DEPENDS'?'dep':e.kind==='MP_CONTRASTS'?'compare':'context');
  for(const [key,refs] of Object.entries(window.AtlasSourceRefs||{}))
    for(const b of owner.get(key)||[])for(const ref of refs)for(const a of owner.get(ref)||[])add(a,b,'ref');
  for(const [a,b,k] of graph.overviewLayout?.full?.links||[])
    add(a,b,k==='reference'?'ref':k==='comparison'?'compare':'context');
  for(const r of graph.routes)r.steps.slice(1).forEach((b,i)=>add(r.steps[i],b,/comparison/i.test(r.kind)?'compare':'context'));
  for(const k of links.keys())context.delete(k);

  // Iterative Kosaraju, then longest prerequisite chain on the condensed DAG.
  const order=[],seen=new Set(),comp=new Map(),groups=[];
  for(const id of ids){
    if(seen.has(id))continue;
    const stack=[[id,false]];
    while(stack.length){
      const [u,exit]=stack.pop();
      if(exit){order.push(u);continue}
      if(seen.has(u))continue;
      seen.add(u);stack.push([u,true]);
      for(const v of children.get(u))if(!seen.has(v))stack.push([v,false]);
    }
  }
  for(const root of order.reverse()){
    if(comp.has(root))continue;
    const g={rank:0,members:[]};groups.push(g);
    const stack=[root];
    while(stack.length){
      const u=stack.pop();if(comp.has(u))continue;comp.set(u,g);g.members.push(u);
      for(const v of parents.get(u))stack.push(v);
    }
  }
  for(const group of groups)for(const u of group.members)for(const v of children.get(u)){
    const a=comp.get(u),b=comp.get(v);
    if(a!==b)b.rank=Math.max(b.rank,a.rank+1);
  }
  const rank=id=>comp.get(id).rank;
  function distances(root,visible){
    const d=new Map([[root,0]]);
    for(const [u,i] of d)for(const v of adj.get(u))if(visible.has(v)&&!d.has(v))d.set(v,i+1);
    return d;
  }
  function layers(list,ratio,wide){
    const rows=new Map(),pos=new Map(),lanes=new Map();
    for(const id of list){
      const level=adj.get(id).size?rank(id):Infinity;
      if(!rows.has(level))rows.set(level,[]);
      rows.get(level).push(id);
    }
    const levels=[...rows.keys()].sort((a,b)=>a-b);
    // Alternating barycentre sweeps align adjacent levels without inventing a proof order.
    for(let pass=0;pass<4;pass++)for(const level of pass%2?[...levels].reverse():levels){
      const row=rows.get(level),score=new Map();
      for(const id of row){
        let s=0,n=0;
        for(const nb of adj.get(id))if(lanes.has(nb)){s+=lanes.get(nb);n++}
        score.set(id,n?s/n:lanes.get(id)??.5);
      }
      row.sort((a,b)=>score.get(a)-score.get(b));
      row.forEach((id,i)=>lanes.set(id,(i+.5)/row.length));
    }
    const cap=Math.max(3,Math.ceil(Math.sqrt(list.length*(wide?1/ratio:ratio))*1.18));
    let offset=0;
    for(const level of levels){
      const row=rows.get(level),count=Math.ceil(row.length/cap),cols=Math.ceil(row.length/count);
      row.forEach((id,i)=>{
        const x=Math.floor(i/count)-(cols-1)/2,y=offset+i%count;
        pos.set(id,wide?[y,x,0]:[x,y,0]);
      });
      offset+=count+(list.length>80?.8:1.4);
    }
    return pos;
  }
  function orbit(list,root,ratio){
    const dist=distances(root,new Set(list)), rings=[],outer=[],pos=new Map([[root,[0,0,0]]]);
    for(const id of list)if(id!==root){
      if(dist.has(id))(rings[dist.get(id)]??=[]).push(id);else outer.push(id);
    }
    let r=0;
    function ring(row,step){
      r+=step;
      row.forEach((id,i)=>{
        const a=2*Math.PI*i/row.length-Math.PI/2+r*.13;
        pos.set(id,[Math.cos(a)*r*ratio,Math.sin(a)*r,0]);
      });
    }
    rings.forEach((row,i)=>ring(row,(i===1?2:1)+Math.sqrt(row.length)/4));
    let i=0;
    if(outer.length)r+=.9;
    while(i<outer.length){
      const cap=Math.ceil(7*(r+1));
      ring(outer.slice(i,i+cap),.84);i+=cap;
    }
    return pos;
  }
  function space(list){
    const n=list.length,index=new Map(list.map((id,i)=>[id,i]));
    const edges=[];
    for(const e of links.values())if(index.has(e.a)&&index.has(e.b))
      edges.push({a:index.get(e.a),b:index.get(e.b),weight:e.kind==='dep'?1:.83});
    const ids=list;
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
    for(let pass=0;pass<105;pass++){
      dx.fill(0);dy.fill(0);dz.fill(0);cells.clear();
      for(const {a,b,weight} of edges){
        const u=x[b]-x[a],v=y[b]-y[a],w=z[b]-z[a],d=Math.sqrt(u*u+v*v+w*w)+1e-7;
        const f=.19*weight*(1-(2.6-weight)/d);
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
      const limit=1.5*(1-pass/105)+.02;
      for(let i=0;i<n;i++){
        const g=.08/radius, mass=Math.max(1,degree[i]*.4);
        const u=(dx[i]-x[i]*g)/mass,v=(dy[i]-y[i]*g)/mass;
        const step=Math.min(1,limit/(Math.sqrt(u*u+v*v)+1e-8));
        x[i]+=u*step;y[i]+=v*step;z[i]+=dz[i]*.55/mass;
      }
    }

    return new Map(ids.map((id,i)=>[id,[x[i],y[i],z[i]*.6]]));
  }

  // Path navigation is intentionally independent of the proof-distance calculation.
  const panel=document.getElementById('proofConnections');
  const nodeById=new Map(graph.nodes.map(n=>[n.id,n]));
  const routesAt=new Map(ids.map(id=>[id,[]]));
  for(const r of graph.routes)for(const id of new Set(r.steps))routesAt.get(id)?.push(r);
  let panelKey='';
  function related(root){
    const out=new Set();
    for(const e of context.values())if(e.a===root||e.b===root)out.add(e.a===root?e.b:e.a);
    return out;
  }
  function connections(root,active){
    const key=root+'|'+(active?.id||active?.title);
    if(panelKey===key)return;
    panelKey=key;
    const name=id=>nodeById.get(id)?.label||id;
    const rows=routesAt.get(root)||[];
    panel.querySelector('summary').textContent='Connections · '+adj.get(root).size+' proof links · '+rows.length+(rows.length===1?' path':' paths');
    const body=panel.querySelector('div');
    body.replaceChildren();body.scrollTop=0;
    function item(tag,label){
      const x=document.createElement(tag);x.textContent=label;body.append(x);return x;
    }
    item('strong',name(root));
    function link(id,r,label){
      if(!r){item('span',label+' · No published path');return}
      const a=item('a',label);
      a.href='#follow?'+new URLSearchParams({id,route:r.id||r.title});
      a.onclick=()=>{if(a.hash===location.hash)window.dispatchEvent(new Event('hashchange'))};
    }
    for(const [heading,set] of [['Uses',parents.get(root)],['Used by',children.get(root)],['Other atlas links',related(root)]]){
      if(!set.size)continue;
      item('h4',heading);
      for(const id of set){
        const e=links.get(pair(root,id));
        const route=active?.steps.includes(id)?active:routesAt.get(id)?.[0];
        const tag=e?(e.kind==='dep'?'Recorded dependency':'Source reference'):context.get(pair(root,id))?.kind==='compare'?'Comparison':'Atlas link';
        link(id,route,name(id)+' · '+tag);
      }
    }
    if(rows.length)item('h4','Continue along a path');
    for(const r of rows){
      const i=r.steps.indexOf(root),next=r.steps[i+1];
      const prev=r.steps[i-1];
      if(next)link(next,r,r.title+' → '+name(next));
      else if(prev)link(prev,r,r.title+' · Previous step · '+name(prev));
      else link(root,r,r.title+' · Single step');
    }
  }
  function follow(routes,focusNode,resetCamera){
    if(!location.hash.startsWith('#follow?'))return false;
    const q=new URLSearchParams(location.hash.slice(8)),id=q.get('id');
    const i=routes.findIndex(r=>(r.id||r.title)===q.get('route')&&r.steps.includes(id));
    if(i<0)return false;
    pinned=null;scope=true;
    focusNode(i,id);
    resetCamera();
    document.getElementById('stage').scrollIntoView({block:'center'});
    return true;
  }


  let pinned,cache,scope;
  // Keep the layout anchor and Nearby membership independent of the highlighted node.
  let cleared=false;
  function clearSelection(route,single){
    cleared=true;
    const state={...history.state};
    delete state.proofAtlasOverview;
    history.replaceState(state,'','#map?'+new URLSearchParams({route:route.id||route.title,scope:single?'path':'all'}));
  }
  function restoreMap(routes){
    if(!location.hash.startsWith('#map?'))return null;
    const q=new URLSearchParams(location.hash.slice(5));
    const index=routes.findIndex(r=>(r.id||r.title)===q.get('route'));
    if(index<0)return null;
    cleared=true;
    return {index,single:q.get('scope')==='path'};
  }
  function pick(){
    if(cleared&&location.hash.startsWith('#map?'))history.replaceState(history.state,'',location.href.split('#')[0]);
    cleared=false;
  }
  const nearby=document.getElementById('nearbyGraph');
  const text=(id,value)=>{const el=document.getElementById(id);if(el.textContent!==value)el.textContent=value};
  function draw({active,pen,nodes,marker,width:w,height:h,root,mode,selection,allowed,focus,walk,hover,yaw,pitch,scale,panX,panY,labels,flight}){
    panel.hidden=cleared;
    if(!cleared)connections(root,active);
    const small=w<680;
    const close=scope??(selection&&small&&(allowed.size>25||[...adj.get(root)].some(id=>!allowed.has(id))));
    nearby.hidden=false;
    nearby.setAttribute('aria-pressed',String(close));
    let list;
    if(close){
      const s=new Set([root,...adj.get(root)]);
      if(s.size===1)for(const id of related(root))s.add(id);
      // Keep immediate route steps as context, never as computed prerequisites.
      for(const [a,b] of walk)if(a===root||b===root){s.add(a);s.add(b)}
      list=[...s].sort();
    }else list=ids.filter(id=>allowed.has(id));
    const vis=new Set(list),n=list.length;
    const linked=[...adj.get(root)].filter(v=>vis.has(v)).length;
    const dense=n>80, rad=mode==='radial',layer=mode==='layered';
    const origin=root;
    const showRoot=!cleared&&(selection||rad||close);
    if(cleared){walk=[];focus=new Set()}
    const key=[mode,w,h,rad||close?origin:'',...list].join('|');
    if(key!==cache?.key){
      const relevant=[...links.values()].filter(e=>vis.has(e.a)&&vis.has(e.b));
      const outside=rad?n-distances(origin,vis).size:0;
      cache={key,relevant,outside};
    }
    const {relevant,outside}=cache;
    text('mapStats',n+' of '+ids.length+' nodes · '+relevant.length+' proof links'+(showRoot?' · '+linked+' adjacent':''));
    const fringe=list.filter(id=>!adj.get(id).size).length;
    text('layoutHint',dense?'Click to highlight · Double-click or double-tap to open':layer?(fringe===n?'Path links only · No recorded dependencies here':(w>h?'Prerequisites to the left':'Prerequisites above')+(fringe?' · Unlinked '+(w>h?'at right':'below'):'')):
      rad?('Rings count proof links'+(outside?' · '+outside+' outside component':'')):'Closer groups share proof links');
    const title=document.getElementById('mapTitle').parentElement;
    const top=Math.min(h*.4,title.offsetHeight+title.offsetTop+8);
    const bottom=h-(small?13:31),cx=w/2,cy=(top+bottom)/2;
    const rx=Math.max(28,w/2-(dense?18:34)),ry=Math.max(28,(bottom-top)/2-(dense?13:25));
    const ratio=rx/ry;
    if(!cache.pos||cache.ratio!==ratio){
      cache.pos=layer?layers(list,ratio,w>h):rad?orbit(list,origin,ratio):space(list);
      cache.ratio=ratio;
    }
    const pos=cache.pos,view=Object.create(null),boxes=[],drawn=[];
    let xmax=-Infinity,ymax=-Infinity,xmin=Infinity,ymin=Infinity;
    for(const [id,[x,y,z]] of pos){
      const a=rad?x/ratio:x;
      const X=rad?(a*Math.cos(yaw)-y*Math.sin(yaw))*ratio:x*Math.cos(yaw)+z*Math.sin(yaw);
      const Z=rad?0:z*Math.cos(yaw)-x*Math.sin(yaw);
      const Y=rad?a*Math.sin(yaw)+y*Math.cos(yaw):y*Math.cos(pitch)-Z*Math.sin(pitch);
      view[id]=[X,Y,Z];xmax=Math.max(X,xmax);xmin=Math.min(X,xmin);ymax=Math.max(Y,ymax);ymin=Math.min(Y,ymin);
    }
    const mx=rad?0:(xmin+xmax)/2,my=rad?0:(ymin+ymax)/2;
    const sx=rx/Math.max(.1,xmax-mx,mx-xmin),sy=ry/Math.max(.1,ymax-my,my-ymin);
    const base=Math.min(sx,sy),factor=rad?1:layer?2.4:1.75;
    for(const id of list){
      const p=view[id];
      p[0]=cx+panX+(p[0]-mx)*Math.min(sx,base*factor)*scale;
      p[1]=cy+panY+(p[1]-my)*Math.min(sy,base*factor)*scale;
    }
    pen.save();pen.beginPath();pen.rect(0,top,w,bottom-top);pen.clip();
    const focusId=hover||(showRoot?root:null);
    const hot=id=>id===hover||(!cleared&&(id===root||adj.get(root).has(id)));
    const radius=dense?Math.min(3,Math.max(1.1,Math.sqrt(rx*ry/n)*.28)*Math.sqrt(scale)):n>24?3.1:4.6;
    function line(a,b,kind,selected=false){
      if(!vis.has(a)||!vis.has(b))return;
      const [x,y]=view[a],[u,v]=view[b],lit=a===focusId||b===focusId;
      const proof=kind==='dep'||kind==='ref',cmp=kind==='compare';
      const open=[a,b].some(id=>['open','fvltOpen','elegance'].includes(nodes.get(id).kind));
      pen.strokeStyle=proof?'#76d6ff':open?'#ffb377':cmp?'#d4afe8':'#b2cbaa';
      pen.globalAlpha=lit?.96:selected?.98:proof?(dense?.25:.6):.24;
      pen.lineWidth=selected?3:lit?1.9:dense?.76:1.1;
      pen.setLineDash(kind==='dep'?[]:proof?[2,3]:cmp?[1,4]:[5,4]);
      pen.beginPath();pen.moveTo(x,y);pen.lineTo(u,v);pen.stroke();
      const len=Math.hypot(u-x,v-y);
      if(proof&&len>30&&(lit||!dense)&&!children.get(b).has(a)){
        const c=(u-x)/len,s=(v-y)/len,dx=u-12*c,dy=v-12*s;
        pen.setLineDash([]);pen.beginPath();pen.moveTo(dx-5*c+3*s,dy-5*s-3*c);
        pen.lineTo(dx,dy);pen.lineTo(dx-5*c-3*s,dy-5*s+3*c);pen.stroke();
      }
    }
    const selectedPairs=new Set(walk.map(([a,b])=>pair(a,b)));
    for(const [id,e] of context)if(!selectedPairs.has(id)&&(!dense||[e.a,e.b].includes(focusId)))line(e.a,e.b,e.kind);
    for(const [a,b] of walk)line(a,b,links.get(pair(a,b))?.kind||context.get(pair(a,b))?.kind||'context',true);
    for(const {a,b,kind} of relevant)if(!selectedPairs.has(pair(a,b)))line(a,b,kind);
    pen.setLineDash([]);
    const order=[...list].sort((a,b)=>Number(a===root)-Number(b===root)||view[a][2]-view[b][2]);
    for(const id of order){
      const [x,y]=view[id];if(x<0||x>w||y<top||y>bottom)continue;
      const active=(id===root&&showRoot)||id===hover;
      const node=nodes.get(id),col=AtlasTopics.color(node);
      const r=active?6.2:radius+(focus.has(id)&&dense?1.2:0);
      pen.globalAlpha=active||!dense||focus.has(id)||hot(id)?1:pinned&&!cleared ? .22 : adj.get(id).size?.7:.38;
      if(active){
        pen.strokeStyle=col;pen.lineWidth=1.4;pen.fillStyle='#0c1712';
        pen.beginPath();pen.arc(x,y,r+4,0,2*Math.PI);pen.fill();pen.stroke();
      }
      marker(x,y,r,node.kind,col,active);drawn.push({id,x,y,r});
    }
    pen.globalAlpha=1;
    if(flight&&view[flight[0]]&&view[flight[1]]){
      const [x,y]=view[flight[0]],[u,v]=view[flight[1]],t=flight[2];
      pen.fillStyle='white';pen.beginPath();pen.arc(x+(u-x)*t,y+(v-y)*t,3.6,0,2*Math.PI);pen.fill();
    }
    if(labels){
      const max=small?(dense?5:9):(dense?14:24);
      const candidates=[hover,...(cleared?[]:[root,...adj.get(root)]),...focus,...list.slice().sort((a,b)=>adj.get(b).size-adj.get(a).size)];
      const occupied=(x,y,l,t)=>x>=l-5&&x<=l+tw+5&&y>=t-4&&y<=t+bh+4;
      let tw=0,bh=0;
      for(const id of new Set(candidates)){
        if(!view[id]||boxes.length>=max)continue;
        const [x,y]=view[id];if(x<0||x>w||y<top||y>bottom)continue;
        const primary=(!cleared&&id===root)||id===hover;
        const nd=nodes.get(id);
        let name=nd.mapLabel||nd.label||id;
        pen.font=(primary?'600 ':'')+12+'px "Segoe UI",sans-serif';
        const limit=Math.min(primary?305:205,w*(primary?.78:.448));
        while(name.length>1&&pen.measureText(name).width>limit-15)name=name.slice(0,-2)+'…';
        tw=Math.ceil(pen.measureText(name).width)+10;bh=small?23:20;
        const mid=Math.max(4,Math.min(w-tw-4,x-tw/2));
        const side=[[x+12,y-bh/2],[x-tw-12,y-bh/2]];
        const spots=layer&&w<=h?[...side,[mid,y+13],[mid,y-bh-13]]:[[mid,y+13],[mid,y-bh-13],...side];
        for(const [l,t] of spots){
          if(l<2||l+tw>w-2||t<top||t+bh>bottom)continue;
          if(boxes.some(({rect:[a,b,c,d]})=>l<a+c+4&&l+tw+4>a&&t<b+d+4&&t+bh+4>b))continue;
          if(!primary&&(occupied(...view[root].slice(0,2),l,t)||(!dense&&drawn.some(q=>occupied(q.x,q.y,l,t)))))continue;
          pen.fillStyle='#0b1410ef';pen.fillRect(l,t,tw,bh);
          pen.fillStyle=primary?AtlasTopics.color(nd):'#e3eee8';pen.textAlign='left';pen.textBaseline='middle';
          pen.fillText(name,l+5,t+bh/2);
          boxes.push({id,rect:[l,t,tw,bh]});break;
        }
      }
    }
    pen.restore();
    return {view,drawn,boxes,cx,cy};
  }
  return {clearSelection,restoreMap,pick,get cleared(){return cleared},follow,draw,rank,adj,parents,distances,links,context,previewing(){return pinned!=null},preview(){if(nearby.getAttribute("aria-pressed")!=="true"){scope=false;pinned=true}},reset(){pinned=null;scope=undefined},expand(){pinned=null;scope=false},
    toggle(){pinned=null;scope=nearby.getAttribute('aria-pressed')!=='true'}};
};
