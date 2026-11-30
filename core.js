(function(root){
// ---------- distance transform ----------
function edt1(f,n,d,v,z){let k=0;v[0]=0;z[0]=-1e20;z[1]=1e20;
 for(let q=1;q<n;q++){let s=((f[q]+q*q)-(f[v[k]]+v[k]*v[k]))/(2*q-2*v[k]);
  while(s<=z[k]){k--;s=((f[q]+q*q)-(f[v[k]]+v[k]*v[k]))/(2*q-2*v[k])}
  k++;v[k]=q;z[k]=s;z[k+1]=1e20}
 k=0;for(let q=0;q<n;q++){while(z[k+1]<q)k++;d[q]=(q-v[k])*(q-v[k])+f[v[k]]}}
function distToFg(mask,w,h){const INF=1e12,g=new Float64Array(w*h);
 for(let i=0;i<w*h;i++)g[i]=mask[i]?0:INF;
 const m=Math.max(w,h),f=new Float64Array(m),d=new Float64Array(m),v=new Int32Array(m),z=new Float64Array(m+2);
 for(let x=0;x<w;x++){for(let y=0;y<h;y++)f[y]=g[y*w+x];edt1(f,h,d,v,z);for(let y=0;y<h;y++)g[y*w+x]=d[y]}
 for(let y=0;y<h;y++){for(let x=0;x<w;x++)f[x]=g[y*w+x];edt1(f,w,d,v,z);for(let x=0;x<w;x++)g[y*w+x]=d[x]}
 return g}
function floodBg(solid,w,h){ // returns 1 for pixels connected to border through non-solid
 const out=new Uint8Array(w*h),st=[];
 const push=i=>{if(!solid[i]&&!out[i]){out[i]=1;st.push(i)}};
 for(let x=0;x<w;x++){push(x);push((h-1)*w+x)}for(let y=0;y<h;y++){push(y*w);push(y*w+w-1)}
 while(st.length){const i=st.pop(),x=i%w,y=(i/w)|0;if(x>0)push(i-1);if(x<w-1)push(i+1);if(y>0)push(i-w);if(y<h-1)push(i+w)}
 return out}
function fillHoles(mask,w,h){const bg=floodBg(mask,w,h),o=new Uint8Array(w*h);for(let i=0;i<w*h;i++)o[i]=bg[i]?0:1;return o}
// ---------- mask: auto-detect background ----------
// returns {m: art mask (interior background-coloured regions are 0), hasAlpha}
function makeMask(rgba,w,h,tol){
 let hasAlpha=false;for(let i=0;i<w*h;i++)if(rgba[i*4+3]<250){hasAlpha=true;break}
 const m=new Uint8Array(w*h);
 if(hasAlpha){for(let i=0;i<w*h;i++)m[i]=rgba[i*4+3]>100?1:0;return {m,hasAlpha}}
 const bs=[];const add=i=>bs.push([rgba[i*4],rgba[i*4+1],rgba[i*4+2]]);
 for(let x=0;x<w;x++){add(x);add((h-1)*w+x)}for(let y=0;y<h;y++){add(y*w);add(y*w+w-1)}
 const med=c=>{const a=bs.map(p=>p[c]).sort((p,q)=>p-q);return a[a.length>>1]};
 const B=[med(0),med(1),med(2)],t2=tol*tol;
 for(let i=0;i<w*h;i++){const a=rgba[i*4]-B[0],b=rgba[i*4+1]-B[1],c=rgba[i*4+2]-B[2];m[i]=(a*a+b*b+c*c<=t2)?0:1}
 return {m,hasAlpha}}
function removeSmall(m,W,H,minPx,val){ // remove 8-connected components of value 1 smaller than minPx
 const lab=new Uint8Array(W*H);
 for(let i=0;i<W*H;i++){if(m[i]!==val||lab[i])continue;const st=[i],comp=[i];lab[i]=1;
  while(st.length){const j=st.pop(),x=j%W,y=(j/W)|0;for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){const nx=x+dx,ny=y+dy;if(nx<0||ny<0||nx>=W||ny>=H)continue;const q=ny*W+nx;if(m[q]===val&&!lab[q]){lab[q]=1;st.push(q);comp.push(q)}}}
  if(comp.length<minPx)for(const q of comp)m[q]=1-val}}
// ---------- marching squares on scalar field (inside = v<0) ----------
function marching(v,w,h){
 const segs=new Map(); // key point -> [neighbours]
 const key=(t,x,y)=>t+x+","+y;
 const ptOf=new Map();
 const ep=(t,x,y)=>{ // edge point between (x,y)-(x+1,y) if t='h' ; (x,y)-(x,y+1) if 'v'
  const k=key(t,x,y);let p=ptOf.get(k);if(p)return k;
  const a=v[y*w+x],b=t==='h'?v[y*w+x+1]:v[(y+1)*w+x];const u=a/(a-b);
  ptOf.set(k,t==='h'?[x+u,y]:[x,y+u]);return k};
 const link=(a,b)=>{(segs.get(a)||segs.set(a,[]).get(a)).push(b);(segs.get(b)||segs.set(b,[]).get(b)).push(a)};
 for(let y=0;y<h-1;y++)for(let x=0;x<w-1;x++){
  const a=v[y*w+x]<0,b=v[y*w+x+1]<0,c=v[(y+1)*w+x+1]<0,d=v[(y+1)*w+x]<0;
  const idx=(a?1:0)|(b?2:0)|(c?4:0)|(d?8:0);if(idx===0||idx===15)continue;
  const T=()=>ep('h',x,y),R=()=>ep('v',x+1,y),Bm=()=>ep('h',x,y+1),L=()=>ep('v',x,y);
  switch(idx){case 1:case 14:link(T(),L());break;case 2:case 13:link(T(),R());break;case 3:case 12:link(L(),R());break;
   case 4:case 11:link(R(),Bm());break;case 6:case 9:link(T(),Bm());break;case 7:case 8:link(L(),Bm());break;
   case 5:link(T(),R());link(L(),Bm());break;case 10:link(T(),L());link(R(),Bm());break}}
 const used=new Set(),loops=[];
 for(const [k0] of segs){if(used.has(k0))continue;
  const loop=[];let prev=null,cur=k0;
  while(cur&&!used.has(cur)){used.add(cur);loop.push(ptOf.get(cur));const nb=segs.get(cur);let nx=null;for(const n of nb)if(n!==prev&&!used.has(n)){nx=n;break}prev=cur;cur=nx}
  if(loop.length>3)loops.push(loop)}
 return loops}
function area(p){let a=0;for(let i=0;i<p.length;i++){const q=p[(i+1)%p.length];a+=p[i][0]*q[1]-q[0]*p[i][1]}return a/2}
// ---------- smoothing / simplification ----------
function gaussSmoothClosed(p,sigma,step){ // resample-free: smooth vertex positions with window
 const n=p.length;if(n<8||sigma<=0)return p;const k=Math.max(1,Math.round(sigma));const o=[];
 for(let i=0;i<n;i++){let sx=0,sy=0,sw=0;for(let j=-k*2;j<=k*2;j++){const w=Math.exp(-(j*j)/(2*k*k));const q=p[(i+j+n*8)%n];sx+=q[0]*w;sy+=q[1]*w;sw+=w}o.push([sx/sw,sy/sw])}return o}
function dpOpen(pts,eps){if(pts.length<3)return pts.slice();const keep=new Uint8Array(pts.length);keep[0]=keep[pts.length-1]=1;
 const st=[[0,pts.length-1]];while(st.length){const[lo,hi]=st.pop();const[ax,ay]=pts[lo],[bx,by]=pts[hi],dx=bx-ax,dy=by-ay,L=Math.hypot(dx,dy)||1e-9;let md=0,mi=-1;
  for(let i=lo+1;i<hi;i++){const d=Math.abs((pts[i][0]-ax)*dy-(pts[i][1]-ay)*dx)/L;if(d>md){md=d;mi=i}}
  if(md>eps){keep[mi]=1;st.push([lo,mi],[mi,hi])}}
 return pts.filter((_,i)=>keep[i])}
function dpClosed(p,eps){let fi=0,fd=0;for(let i=1;i<p.length;i++){const d=Math.hypot(p[i][0]-p[0][0],p[i][1]-p[0][1]);if(d>fd){fd=d;fi=i}}
 const a=dpOpen(p.slice(0,fi+1),eps),b=dpOpen(p.slice(fi).concat([p[0]]),eps);return a.concat(b.slice(1,-1))}
// ---------- primitive detection ----------
function fitCircle(p){const n=p.length;let sx=0,sy=0;for(const q of p){sx+=q[0];sy+=q[1]}const mx=sx/n,my=sy/n;
 let suu=0,suv=0,svv=0,suuu=0,svvv=0,suvv=0,svuu=0;
 for(const q of p){const u=q[0]-mx,v=q[1]-my;suu+=u*u;suv+=u*v;svv+=v*v;suuu+=u*u*u;svvv+=v*v*v;suvv+=u*v*v;svuu+=v*u*u}
 const det=suu*svv-suv*suv;if(Math.abs(det)<1e-12)return null;
 const uc=(svv*(suuu+suvv)/2-suv*(svvv+svuu)/2)/det,vc=(suu*(svvv+svuu)/2-suv*(suuu+suvv)/2)/det;
 const cx=uc+mx,cy=vc+my;let r=0;for(const q of p)r+=Math.hypot(q[0]-cx,q[1]-cy);r/=n;
 let err=0;for(const q of p)err=Math.max(err,Math.abs(Math.hypot(q[0]-cx,q[1]-cy)-r));return{cx,cy,r,err}}
// ---------- main ----------
function pip(pt,poly){let c=false;const x=pt[0],y=pt[1];for(let i=0,j=poly.length-1;i<poly.length;j=i++){const a=poly[i],b=poly[j];if((a[1]>y)!==(b[1]>y)&&x<(b[0]-a[0])*(y-a[1])/(b[1]-a[1])+a[0])c=!c}return c}
// o: {dpi, offsetMm, tol, smoothMm, tolMm, holes:'auto'|'yes'|'no'}
function run(rgba,w,h,o){
 const pxmm=o.dpi/25.4,rpx=(o.offsetMm==null?1:o.offsetMm)*pxmm;
 let sc=1;const maxPx=o.maxPx||2200;if(Math.max(w,h)>maxPx)sc=maxPx/Math.max(w,h);
 let W0=w,H0=h,data=rgba;
 if(sc<1){const nw=Math.round(w*sc),nh=Math.round(h*sc),nd=new Uint8ClampedArray(nw*nh*4);
  for(let y=0;y<nh;y++)for(let x=0;x<nw;x++){const sx=Math.min(w-1,Math.floor(x/sc)),sy=Math.min(h-1,Math.floor(y/sc));const a=(sy*w+sx)*4,b=(y*nw+x)*4;nd[b]=rgba[a];nd[b+1]=rgba[a+1];nd[b+2]=rgba[a+2];nd[b+3]=rgba[a+3]}
  data=nd;W0=nw;H0=nh}
 const k=pxmm*sc,r=rpx*sc,sClose=(o.closeMm==null?1.5:o.closeMm)*pxmm*sc,pad=Math.ceil(r+sClose)+6,W=W0+2*pad,H=H0+2*pad;
 let hasAlpha=false;for(let i=0;i<W0*H0;i++)if(data[i*4+3]<250){hasAlpha=true;break}
 const src=new Uint8ClampedArray(W*H*4);
 if(!hasAlpha){const bs=[];for(let x=0;x<W0;x++){bs.push(x*4,((H0-1)*W0+x)*4)}for(let y=0;y<H0;y++){bs.push(y*W0*4,(y*W0+W0-1)*4)}
  const med=c=>{const a=bs.map(i=>data[i+c]).sort((p,q)=>p-q);return a[a.length>>1]};const B=[med(0),med(1),med(2)];
  for(let i=0;i<W*H;i++){src[i*4]=B[0];src[i*4+1]=B[1];src[i*4+2]=B[2];src[i*4+3]=255}}
 for(let y=0;y<H0;y++)for(let x=0;x<W0;x++){const a=(y*W0+x)*4,b=((y+pad)*W+x+pad)*4;src[b]=data[a];src[b+1]=data[a+1];src[b+2]=data[a+2];src[b+3]=data[a+3]}
 const mk=makeMask(src,W,H,o.tol==null?14:o.tol),m=mk.m;
 const minPx=(o.minAreaMm2==null?4:o.minAreaMm2)*k*k;
 removeSmall(m,W,H,minPx,1);               // dust outside
 // closing: bridge small gaps in thin outlines, then everything enclosed is "inside"
 const rc=Math.max(1,Math.min(8,Math.round(0.5*k)));
 const dA=distToFg(m,W,H),mD=new Uint8Array(W*H),rc2=rc*rc;for(let i=0;i<W*H;i++)mD[i]=dA[i]<=rc2?1:0;
 const bg=floodBg(mD,W,H),filled=new Uint8Array(W*H);let filledArea=0;
 for(let i=0;i<W*H;i++){filled[i]=bg[i]?0:1;filledArea+=filled[i]}
 const hmode=o.holes||"auto",lab=new Int32Array(W*H);
 const minA=hmode==="no"?1e18:hmode==="yes"?Math.max(2*k*k,20):Math.max(100*k*k,(mk.hasAlpha?0.02:0.06)*filledArea);
 const minR=hmode==="yes"?0.8*k:(mk.hasAlpha?1.5:3)*k; // a real window is thick; a white sticker border is thin
 for(let i=0;i<W*H;i++){if(!(filled[i]&&!m[i])||lab[i])continue;const st=[i],comp=[i];lab[i]=1;let mx=0;
  while(st.length){const j=st.pop(),x=j%W,y=(j/W)|0;if(dA[j]>mx)mx=dA[j];const nb=[];if(x>0)nb.push(j-1);if(x<W-1)nb.push(j+1);if(y>0)nb.push(j-W);if(y<H-1)nb.push(j+W);
   for(const q of nb)if(filled[q]&&!m[q]&&!lab[q]){lab[q]=1;st.push(q);comp.push(q)}}
  if(comp.length<minA||Math.sqrt(mx)<minR)for(const q of comp)m[q]=1}
 // pixels of the closing band outside the art count as art too (offset is reduced by the same amount below)
 for(let i=0;i<W*H;i++)if(filled[i]&&!m[i]&&bg[i]===0&&mD[i]&&!lab[i])m[i]=1;
 const rEff=Math.max(0,r-rc);
 // components: every separate piece is processed on its own, so neighbours never merge
 const lab2=new Int32Array(W*H),comps=[];
 for(let i=0;i<W*H;i++){if(!m[i]||lab2[i])continue;const id=comps.length+1,st=[i],idx=[i];lab2[i]=id;let cx0=W,cy0=H,cx1=0,cy1=0;
  while(st.length){const j=st.pop(),x=j%W,y=(j/W)|0;if(x<cx0)cx0=x;if(x>cx1)cx1=x;if(y<cy0)cy0=y;if(y>cy1)cy1=y;
   for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){const nx=x+dx,ny=y+dy;if(nx<0||ny<0||nx>=W||ny>=H)continue;const q=ny*W+nx;if(m[q]&&!lab2[q]){lab2[q]=id;st.push(q);idx.push(q)}}}
  comps.push({id,idx,x0:cx0,y0:cy0,x1:cx1,y1:cy1})}
 const smoothPx=(o.smoothMm==null?0.9:o.smoothMm)*k,eps=o.tolMm==null?0.12:o.tolMm;
 const compOut=[];
 for(const c of comps){if(c.idx.length<minPx)continue;
  const P=Math.ceil(rEff+sClose)+5,X0=Math.max(0,c.x0-P),Y0=Math.max(0,c.y0-P),X1=Math.min(W-1,c.x1+P),Y1=Math.min(H-1,c.y1+P),cw=X1-X0+1,ch=Y1-Y0+1;
  const cm=new Uint8Array(cw*ch),om=new Uint8Array(cw*ch);let others=false;
  for(let y=0;y<ch;y++)for(let x=0;x<cw;x++){const l=lab2[(y+Y0)*W+x+X0];if(l===c.id)cm[y*cw+x]=1;else if(l){om[y*cw+x]=1;others=true}}
  let rc_=rEff;
  if(others&&rEff>0){const dO=distToFg(om,cw,ch);let mn=1e18;for(let y=0;y<ch;y++)for(let x=0;x<cw;x++)if(cm[y*cw+x]&&dO[y*cw+x]<mn)mn=dO[y*cw+x];
   const gap=Math.sqrt(mn);rc_=Math.min(rEff,Math.max(0,(gap-1)*0.5-0.6))}
  const d2=distToFg(cm,cw,ch),f=new Float32Array(cw*ch);
  if(rc_>0.01){
   if(sClose>0.4){const M1=new Uint8Array(cw*ch),lim=rc_+sClose+0.5;for(let i=0;i<cw*ch;i++)M1[i]=Math.sqrt(d2[i])<lim?0:1;
    const dB=distToFg(M1,cw,ch);for(let i=0;i<cw*ch;i++)f[i]=sClose+0.5-Math.sqrt(dB[i])}
   else for(let i=0;i<cw*ch;i++)f[i]=Math.sqrt(d2[i])-rc_-0.5}
  else{const g=new Float32Array(cw*ch);for(let i=0;i<cw*ch;i++)g[i]=cm[i]?1:0;const t=new Float32Array(cw*ch);
   for(let pass=0;pass<2;pass++){for(let y=0;y<ch;y++)for(let x=0;x<cw;x++){let s_=0,n=0;for(let j=-2;j<=2;j++){const xx=x+j;if(xx>=0&&xx<cw){s_+=g[y*cw+xx];n++}}t[y*cw+x]=s_/n}
    for(let y=0;y<ch;y++)for(let x=0;x<cw;x++){let s_=0,n=0;for(let j=-2;j<=2;j++){const yy=y+j;if(yy>=0&&yy<ch){s_+=t[yy*cw+x];n++}}g[y*cw+x]=s_/n}}
   for(let i=0;i<cw*ch;i++)f[i]=0.5-g[i]}
  for(let x=0;x<cw;x++){f[x]=Math.max(f[x],0.5);f[(ch-1)*cw+x]=Math.max(f[(ch-1)*cw+x],0.5)}for(let y=0;y<ch;y++){f[y*cw]=Math.max(f[y*cw],0.5);f[y*cw+cw-1]=Math.max(f[y*cw+cw-1],0.5)}
  const loops=marching(f,cw,ch).filter(l=>Math.abs(area(l))>minPx*0.5),ar=loops.map(l=>Math.abs(area(l))),shapes=[];let carea=0;
  loops.forEach((l,i)=>{let depth=0;for(let j=0;j<loops.length;j++)if(j!==i&&ar[j]>ar[i]&&pip(l[0],loops[j]))depth++;
   const isHole=depth%2===1;if(isHole&&(hmode==="no"||ar[i]<minA*0.5))return;
   let pts=l.map(([x,y])=>[(x+X0-pad+0.5)/k,(y+Y0-pad+0.5)/k]);
   if(smoothPx>0)pts=gaussSmoothClosed(pts,smoothPx);
   let shape=null;const cc=fitCircle(pts);if(cc&&cc.r>1&&cc.err<Math.max(0.15,cc.r*0.012)&&cc.err/cc.r<0.02)shape={type:"circle",cx:cc.cx,cy:cc.cy,r:cc.r,hole:isHole};
   shapes.push(shape||{type:"poly",pts:dpClosed(pts,eps),hole:isHole});if(!isHole)carea+=ar[i]});
  compOut.push({area:carea,shapes})}
 // repeated grid: many similar pieces -> drop clearly smaller leftovers (registration marks, triangle, order label)
 let keep=compOut;
 if(o.dropMarks!==false&&compOut.length>=8){const ars=compOut.map(c=>c.area).sort((p,q)=>p-q),med=ars[ars.length>>1];
  const similar=compOut.filter(c=>c.area>0.7*med&&c.area<1.4*med).length;
  if(similar>=5)keep=compOut.filter(c=>c.area>=0.2*med)}
 const out=[];for(const c of keep)for(const sh of c.shapes)out.push(sh);
 let x0=1e9,y0=1e9,x1=-1e9,y1=-1e9;
 for(const sh of out){if(sh.type==="circle"){x0=Math.min(x0,sh.cx-sh.r);x1=Math.max(x1,sh.cx+sh.r);y0=Math.min(y0,sh.cy-sh.r);y1=Math.max(y1,sh.cy+sh.r)}else for(const[x,y]of sh.pts){x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y)}}
 if(!out.length){x0=0;y0=0;x1=w/pxmm;y1=h/pxmm}
 return {shapes:out,wMm:w/pxmm,hMm:h/pxmm,bb:{x0,y0,x1,y1},holes:out.filter(s=>s.hole).length}}
function splitPiece(res){ // one piece per outer shape (with its holes)
 const outers=res.shapes.filter(s=>!s.hole),holes=res.shapes.filter(s=>s.hole);if(outers.length<2)return [res];
 const poly=sh=>sh.type==="circle"?Array.from({length:24},(_,i)=>[sh.cx+sh.r*Math.cos(i*Math.PI/12),sh.cy+sh.r*Math.sin(i*Math.PI/12)]):sh.pts;
 const grp=outers.map(o=>({shapes:[o]}));
 for(const h of holes){const p=poly(h)[0];let best=null,ba=1e18;grp.forEach(g=>{const op=poly(g.shapes[0]);if(pip(p,op)){const a=Math.abs(area(op));if(a<ba){ba=a;best=g}}});(best||grp[0]).shapes.push(h)}
 return grp.map(g=>{let x0=1e9,y0=1e9,x1=-1e9,y1=-1e9;for(const sh of g.shapes){if(sh.type==="circle"){x0=Math.min(x0,sh.cx-sh.r);x1=Math.max(x1,sh.cx+sh.r);y0=Math.min(y0,sh.cy-sh.r);y1=Math.max(y1,sh.cy+sh.r)}else for(const[x,y]of sh.pts){x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y)}}
  return {shapes:g.shapes,wMm:res.wMm,hMm:res.hMm,bb:{x0,y0,x1,y1},holes:g.shapes.length-1}})}
// ---------- nesting (MaxRects, best short side fit, 90deg rotation) ----------
function maxRects(W,H,items,gap,rotate){ // items [{w,h}] -> placements or null entries
 let free=[{x:0,y:0,w:W+gap,h:H+gap}];const res=[];
 const order=items.map((it,i)=>i).sort((a,b)=>Math.max(items[b].w,items[b].h)-Math.max(items[a].w,items[a].h)||items[b].w*items[b].h-items[a].w*items[a].h);
 const out=new Array(items.length).fill(null);
 for(const idx of order){const it=items[idx];let best=null;
  for(const fr of free)for(const rot of rotate?[0,1]:[0]){const w=(rot?it.h:it.w)+gap,h=(rot?it.w:it.h)+gap;if(w<=fr.w+1e-9&&h<=fr.h+1e-9){const sc=Math.min(fr.w-w,fr.h-h),sc2=Math.max(fr.w-w,fr.h-h);if(!best||sc<best.sc||sc===best.sc&&sc2<best.sc2)best={x:fr.x,y:fr.y,w,h,rot,sc,sc2}}}
  if(!best)continue;out[idx]={x:best.x,y:best.y,w:best.w-gap,h:best.h-gap,rot:best.rot};
  const nf=[];for(const fr of free){if(best.x>=fr.x+fr.w||best.x+best.w<=fr.x||best.y>=fr.y+fr.h||best.y+best.h<=fr.y){nf.push(fr);continue}
   if(best.x>fr.x)nf.push({x:fr.x,y:fr.y,w:best.x-fr.x,h:fr.h});if(best.x+best.w<fr.x+fr.w)nf.push({x:best.x+best.w,y:fr.y,w:fr.x+fr.w-best.x-best.w,h:fr.h});
   if(best.y>fr.y)nf.push({x:fr.x,y:fr.y,w:fr.w,h:best.y-fr.y});if(best.y+best.h<fr.y+fr.h)nf.push({x:fr.x,y:best.y+best.h,w:fr.w,h:fr.y+fr.h-best.y-best.h})}
  free=nf.filter((a,i)=>!nf.some((b,j)=>j!==i&&a.x>=b.x&&a.y>=b.y&&a.x+a.w<=b.x+b.w&&a.y+a.h<=b.y+b.h&&(i>j||!(a.x===b.x&&a.y===b.y&&a.w===b.w&&a.h===b.h))))}
 return out}
const SHEETS={A4:[210,297],BIG:[330,488]};
// pieces: [{res,qty}] ; o: {sheet:'auto'|'WxH', marks, gapMm, rotate, orient}
function plan(pieces,o){
 const ms=o.markSizeMm||5,inset=o.markInsetMm||8,edge=(o.marks?inset+ms/2:0)+3,gap=o.gapMm==null?4:o.gapMm;
 const items=[];pieces.forEach((p,pi)=>{const bw=p.res.bb.x1-p.res.bb.x0,bh=p.res.bb.y1-p.res.bb.y0;for(let q=0;q<(p.qty||1);q++)items.push({pi,bw,bh})});
 if(!items.length)return {sheets:[],note:""};
 const tryPack=(SW,SH,allowScale)=>{ // returns sheets list or null
  const aw=SW-2*edge,ah=SH-2*edge;let its=items.map(it=>({...it,s:1}));
  for(const it of its){const fit=Math.max(Math.min(aw/it.bw,ah/it.bh),Math.min(aw/it.bh,ah/it.bw));if(fit<1){if(!allowScale)return null;it.s=fit}}
  const sheets=[];let remaining=its.map((_,i)=>i);let guard=0;
  while(remaining.length&&guard++<200){const sub=remaining.map(i=>({w:its[i].bw*its[i].s,h:its[i].bh*its[i].s}));
   const pl=maxRects(aw,ah,sub,gap,o.rotate!==false);const placed=[],rest=[];
   remaining.forEach((gi,k)=>{if(pl[k])placed.push({gi,p:pl[k]});else rest.push(gi)});
   if(!placed.length)return null;
   if(!allowScale&&rest.length)return null;
   let ex=0,ey=0;for(const{p}of placed){ex=Math.max(ex,p.x+p.w);ey=Math.max(ey,p.y+p.h)}
   const ox=edge+(aw-ex)/2,oy=edge+(ah-ey)/2;
   sheets.push({SW,SH,items:placed.map(({gi,p})=>({pi:its[gi].pi,s:its[gi].s,rot:p.rot,x:p.x+ox,y:p.y+oy,w:p.w,h:p.h}))});remaining=rest}
  return remaining.length?null:sheets};
 let sheets=null,name="";
 if(o.sheet&&o.sheet!=="auto"){const[W,H]=o.sheet.split("x").map(Number);
  const cands=[[W,H],[H,W]];const first=items[0];const landscapeFirst=first.bw>first.bh;
  cands.sort((a,b)=>((b[0]>b[1])===landscapeFirst)-((a[0]>a[1])===landscapeFirst));
  for(const[a,b]of cands){sheets=tryPack(a,b,false);if(sheets){name=Math.min(W,H)+"x"+Math.max(W,H);break}}
  if(!sheets){sheets=tryPack(cands[0][0],cands[0][1],true);name=Math.min(W,H)+"x"+Math.max(W,H)}}
 else{const order=[SHEETS.A4,SHEETS.BIG];const first=items[0];
  outer:for(const[W,H]of order){const cands=[[W,H],[H,W]].sort((a,b)=>((b[0]>b[1])===(first.bw>first.bh))-((a[0]>a[1])===(first.bw>first.bh)));
   for(const[a,b]of cands){sheets=tryPack(a,b,false);if(sheets){name=W===210?"A4":"33×48.8";break outer}}}
  if(!sheets){const[W,H]=SHEETS.BIG;const l=items[0].bw>items[0].bh;sheets=tryPack(l?H:W,l?W:H,true);name="33×48.8"}}
 let note="";if(sheets&&sheets.some(s=>s.items.some(i=>i.s<1)))note="في قطع اتصغرت عشان تدخل الورقة";
 return {sheets,name,note}}
function fullPlan(res,SW,SH){return {sheets:[{SW,SH,items:[{pi:0,s:1,rot:0,x:res.bb.x0,y:res.bb.y0,w:res.bb.x1-res.bb.x0,h:res.bb.y1-res.bb.y0}]}],name:"كاملة "+SW+"×"+SH,note:""}}
function xformShape(sh,p,it,res){const b=res.bb,s=it.s,hh=(b.y1-b.y0)*s;
 const T=([x,y])=>{let qx=(x-b.x0)*s,qy=(y-b.y0)*s;if(it.rot){const t=qx;qx=hh-qy;qy=t}return [qx+it.x,qy+it.y]};
 if(sh.type==="circle"){const c=T([sh.cx,sh.cy]);return {type:"circle",cx:c[0],cy:c[1],r:sh.r*s,hole:sh.hole}}
 return {type:"poly",pts:sh.pts.map(T),hole:sh.hole}}
function sheetGeometry(sheet,pieces,o){
 const ms=o.markSizeMm||5,inset=o.markInsetMm||8;const shapes=[];
 for(const it of sheet.items){const p=pieces[it.pi];for(const sh of p.res.shapes)shapes.push(xformShape(sh,p,it,p.res))}
 const marks=o.marks?[[inset,inset],[sheet.SW-inset,inset],[inset,sheet.SH-inset],[sheet.SW-inset,sheet.SH-inset]].map(([cx,cy])=>({cx,cy,s:ms})):[];
 return {shapes,marks}}
// ---------- outputs ----------
function toSVG(sheet,pieces,o){const F=v=>v.toFixed(3),G=sheetGeometry(sheet,pieces,o);
 let s=`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="${F(sheet.SW)}mm" height="${F(sheet.SH)}mm" viewBox="0 0 ${F(sheet.SW)} ${F(sheet.SH)}">\n`;
 s+=`<rect id="SHEET" x="0" y="0" width="${F(sheet.SW)}" height="${F(sheet.SH)}" fill="none" stroke="#999" stroke-width="0.1"/>\n`;
 let ci=0;if(o.embed!==false){s+=`<g id="ARTWORK">\n`;for(const it of sheet.items){const p=pieces[it.pi];if(!p.href)continue;const b=p.res.bb,hh=(b.y1-b.y0)*it.s;
  const tr=it.rot?`translate(${F(it.x)} ${F(it.y)}) matrix(0 1 -1 0 ${F(hh)} 0) scale(${F(it.s)}) translate(${F(-b.x0)} ${F(-b.y0)})`:`translate(${F(it.x)} ${F(it.y)}) scale(${F(it.s)}) translate(${F(-b.x0)} ${F(-b.y0)})`;
  const cid="c"+(ci++);const cps=p.res.shapes.map(sh=>xformShape(sh,p,it,p.res));
  let dd="";for(const sh of cps){if(sh.type==="circle")dd+=`M${F(sh.cx-sh.r)},${F(sh.cy)} a${F(sh.r)},${F(sh.r)} 0 1,0 ${F(2*sh.r)},0 a${F(sh.r)},${F(sh.r)} 0 1,0 ${F(-2*sh.r)},0 Z `;else dd+=`M${sh.pts.map(q=>F(q[0])+","+F(q[1])).join(" L")} Z `}
  if(p.noClip){s+=`<image transform="${tr}" x="0" y="0" width="${F(p.res.wMm)}" height="${F(p.res.hMm)}" xlink:href="${p.href}"/>\n`;continue}
  s+=`<clipPath id="${cid}"><path clip-rule="evenodd" d="${dd}"/></clipPath>\n<g clip-path="url(#${cid})"><image transform="${tr}" x="0" y="0" width="${F(p.res.wMm)}" height="${F(p.res.hMm)}" xlink:href="${p.href}"/></g>\n`}s+=`</g>\n`}
 s+=`<g id="CUT" fill="none" stroke="#ff0000" stroke-width="0.2" stroke-linejoin="round">\n`;
 for(const sh of G.shapes){if(sh.type==="circle")s+=`<circle cx="${F(sh.cx)}" cy="${F(sh.cy)}" r="${F(sh.r)}"/>\n`;else s+=`<path d="M${sh.pts.map(q=>F(q[0])+","+F(q[1])).join(" L")} Z"/>\n`}
 s+=`</g>\n<g id="MARKS" fill="#000">\n`;for(const m of G.marks)s+=`<circle cx="${F(m.cx)}" cy="${F(m.cy)}" r="${m.s/2}"/>\n`;return s+"</g>\n</svg>\n"}
function toDXF(sheet,pieces,o){const G=sheetGeometry(sheet,pieces,o),H=sheet.SH;let d="0\nSECTION\n2\nHEADER\n9\n$ACADVER\n1\nAC1009\n9\n$INSUNITS\n70\n4\n0\nENDSEC\n0\nSECTION\n2\nENTITIES\n";
 for(const sh of G.shapes){if(sh.type==="circle")d+=`0\nCIRCLE\n8\nCUT\n62\n1\n10\n${sh.cx.toFixed(4)}\n20\n${(H-sh.cy).toFixed(4)}\n30\n0\n40\n${sh.r.toFixed(4)}\n`;
  else{d+="0\nPOLYLINE\n8\nCUT\n62\n1\n66\n1\n70\n1\n";for(const[x,y]of sh.pts)d+=`0\nVERTEX\n8\nCUT\n10\n${x.toFixed(4)}\n20\n${(H-y).toFixed(4)}\n30\n0\n`;d+="0\nSEQEND\n8\nCUT\n"}}
 for(const m of G.marks)d+=`0\nCIRCLE\n8\nMARKS\n62\n7\n10\n${m.cx.toFixed(4)}\n20\n${(H-m.cy).toFixed(4)}\n30\n0\n40\n${(m.s/2).toFixed(4)}\n`;
 d+=`0\nPOLYLINE\n8\nSHEET\n62\n8\n66\n1\n70\n1\n`;for(const[x,y]of[[0,0],[sheet.SW,0],[sheet.SW,sheet.SH],[0,sheet.SH]])d+=`0\nVERTEX\n8\nSHEET\n10\n${x.toFixed(4)}\n20\n${(H-y).toFixed(4)}\n30\n0\n`;d+="0\nSEQEND\n8\nSHEET\n";
 return d+"0\nENDSEC\n0\nEOF\n"}
const api={run,splitPiece,plan,fullPlan,toSVG,toDXF,area,SHEETS};
if(typeof module!=="undefined")module.exports=api;else root.CutCore=api;
})(this);
