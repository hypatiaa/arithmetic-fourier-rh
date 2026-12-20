// Ring number is shortest undirected distance in the visible atlas graph.
// Comparisons participate in navigation, never in proof verification.
function paintRadial({pen,ids,links,root,nodes,colors,ink=n=>colors[n.kind],marker,width,height,top,scale,dx,dy,angle,hover,labels,focus}) {
  const adj = new Map(ids.map(id=>[id,new Set()]));
  const edges = links.filter(([a,b])=>adj.has(a)&&adj.has(b)&&a!==b);
  for(const [a,b] of edges){adj.get(a).add(b);adj.get(b).add(a)}
  const depth=new Map([[root,0]]), rings=[[root]];
  for(let i=0;i<rings.length;i++){
    const next=[];
    for(const id of rings[i]) for(const k of adj.get(id)) if(!depth.has(k)){
      depth.set(k,i+1);next.push(k);
    }
    if(next.length)rings.push(next);
  }
  const other=ids.filter(id=>!depth.has(id));
  if(other.length) rings.push(other);
  const cx=width/2,cy=(height+top-32)/2;
  const rx=Math.max(40,width*.445)*scale,ry=Math.max(40,(height-top-66)*.48)*scale;
  const view={},drawn=[],boxes=[];
  const dense=ids.length>100;
  const weights=rings.map((r,i)=>i?.25+Math.pow(r.length,.74):0);
  if(rings.length>2)weights[1]=Math.max(weights[1],weights.slice(2).reduce((a,b)=>a+b,0)*.47);
  const total=weights.reduce((a,b)=>a+b,0)||1;
  pen.save();pen.translate(cx+dx,cy+dy);
  let radius=0;
  rings.forEach((ring,i)=>{
    const span=weights[i]/total;
    radius+=span;
    if(i&&(span*ry>7||i===1||ring===other)){
      pen.beginPath();pen.ellipse(0,0,rx*radius,ry*radius,0,0,Math.PI*2);
      pen.strokeStyle=ring===other?'#cba6eb55':'#9ccbb92b';
      pen.setLineDash(ring===other?[2,5]:[]);pen.lineWidth=1;pen.stroke();
    }
    // Children of each breadth-first parent occupy consecutive angular slots.
    const tracks=Math.min(4,Math.max(1,Math.ceil(ring.length/(60*radius||1))));
    ring.forEach((id,j)=>{
      const a=angle-Math.PI/2+2*Math.PI*j/ring.length+(i%2?.17:0)+(ring.length===1?i*2.4:0);
      const r=radius-span*.78*(j%tracks)/tracks;
      view[id]=[cx+dx+rx*r*Math.cos(a),cy+dy+ry*r*Math.sin(a),0];
    });
  });
  pen.restore();pen.save();
  const near=id=>id===root||id===hover;
  const priority=([a,b,, ,hot])=>near(a)||near(b)?2:hot?1:0;
  edges.sort((a,b)=>priority(a)-priority(b));
  for(const e of edges){
    const [a,b,color,dashes]=e,[x,y]=view[a],[u,v]=view[b],p=priority(e);
    pen.globalAlpha=p===2?.94:p===1?.66:dense?.14:.44;
    pen.strokeStyle=color;pen.lineWidth=p===2?2:p===1?1.35:.85;
    pen.setLineDash(dashes);pen.beginPath();pen.moveTo(x,y);
    const pull=depth.get(a)===depth.get(b)?.09:.035;
    pen.quadraticCurveTo((x+u)*(.5-pull/2)+(cx+dx)*pull,(y+v)*(.5-pull/2)+(cy+dy)*pull,u,v);
    pen.stroke();
  }
  pen.globalAlpha=1;pen.setLineDash([]);
  const rank=id=>id===root?6:id===hover?5:depth.get(id)===1?4:focus.has(id)?3:depth.has(id)?2:1;
  const order=ids.slice().sort((a,b)=>rank(a)-rank(b));
  for(const id of order){
    const n=nodes.get(id),[x,y]=view[id],col=ink(n)||'#abe6cd';
    const r=id===root?8:rank(id)>=4?5:dense?Math.min(4,2.1*Math.sqrt(scale)):4;
    if(near(id)){
      pen.beginPath();pen.arc(x,y,r+5,0,2*Math.PI);pen.strokeStyle=col;pen.lineWidth=1;pen.stroke();
    }
    pen.globalAlpha=rank(id)>=3||!dense?1:.59;
    marker(x,y,r,n.kind,col,near(id));drawn.push({id,x,y,r});
  }
  pen.globalAlpha=1;
  if(labels) for(const id of order.reverse()){
    if(dense&&rank(id)<3&&scale<1.6)continue;
    const n=nodes.get(id),[x,y]=view[id];
    if(x<0||x>width||y<top-15||y>height-20)continue;
    pen.font=(id===root?'600 13':'11')+'px Segoe UI,sans-serif';
    let txt=n.mapLabel||n.label;
    const max=width*(id===root?.8:.46);
    if(pen.measureText(txt).width>max) {
      while(txt.length>1&&pen.measureText(txt+'…').width>max)txt=txt.slice(0,-1);
      txt+='…';
    }
    const w=pen.measureText(txt).width+10,h=19;
    const opts=[[x+8,y-10],[x-w-8,y-10],[x-w/2,y+9],[x-w/2,y-28]];
    if(x>cx)opts.reverse();
    if(id===root)opts.unshift([x-w/2,y+16]);
    for(const [l,t] of opts){
      if(l<2||t<top-15||l+w>width-2||t+h>height-15)continue;
      if(l<cx+dx+15&&l+w>cx+dx-15&&t<cy+dy+15&&t+h>cy+dy-15)continue;
      if(boxes.some(({rect:[a,b,c,d]})=>l<a+c+3&&l+w+3>a&&t<b+d+2&&t+h+2>b))continue;
      pen.fillStyle='#0c1512ed';pen.fillRect(l,t,w,h);pen.fillStyle=near(id)?ink(n):'#e0ece6';
      pen.textAlign='left';pen.textBaseline='middle';pen.fillText(txt,l+5,t+h/2);
      boxes.push({id,rect:[l,t,w,h]});break;
    }
  }
  pen.restore();
  return {view,drawn,boxes,cx,cy,other:other.length,degree:adj.get(root).size};
}
