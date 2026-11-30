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
function makeMask(rgba,w,h,tol){
 let hasAlpha=false;for(let i=0;i<w*h;i++)if(rgba[i*4+3]<250){hasAlpha=true;break}
 const m=new Uint8Array(w*h);
 if(hasAlpha){for(let i=0;i<w*h;i++)m[i]=rgba[i*4+3]>100?1:0;return m}
 // background colour = median of border pixels; background = pixels close to it connected to border
 const bs=[];const add=i=>bs.push([rgba[i*4],rgba[i*4+1],rgba[i*4+2]]);
 for(let x=0;x<w;x++){add(x);add((h-1)*w+x)}for(let y=0;y<h;y++){add(y*w);add(y*w+w-1)}
 const med=c=>{const a=bs.map(p=>p[c]).sort((p,q)=>p-q);return a[a.length>>1]};
 const B=[med(0),med(1),med(2)];
 const near=new Uint8Array(w*h),t2=tol*tol;
 for(let i=0;i<w*h;i++){const a=rgba[i*4]-B[0],b=rgba[i*4+1]-B[1],c=rgba[i*4+2]-B[2];near[i]=(a*a+b*b+c*c<=t2)?1:0}
 // solid = not near; bg flood through near pixels from border
 const solid=new Uint8Array(w*h);for(let i=0;i<w*h;i++)solid[i]=near[i]?0:1;
 const bg=floodBg(solid,w,h);for(let i=0;i<w*h;i++)m[i]=bg[i]?0:1;
 // drop specks (noise): remove tiny components later in trace
 return m}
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
// o: {dpi, offsetMm, tol, smoothMm, tolMm(simplify), minAreaMm2, fillHoles, marks, markSizeMm, markMarginMm, snapShapes}
function run(rgba,w,h,o){
 const pxmm=o.dpi/25.4,rpx=(o.offsetMm||0)*pxmm;
 // downscale huge images for speed
 let sc=1;const maxPx=o.maxPx||2200;if(Math.max(w,h)>maxPx){sc=maxPx/Math.max(w,h)}
 let W0=w,H0=h,data=rgba;
 if(sc<1){const nw=Math.round(w*sc),nh=Math.round(h*sc),nd=new Uint8ClampedArray(nw*nh*4);
  for(let y=0;y<nh;y++)for(let x=0;x<nw;x++){const sx=Math.min(w-1,Math.floor(x/sc)),sy=Math.min(h-1,Math.floor(y/sc));const a=(sy*w+sx)*4,b=(y*nw+x)*4;nd[b]=rgba[a];nd[b+1]=rgba[a+1];nd[b+2]=rgba[a+2];nd[b+3]=rgba[a+3]}
  data=nd;W0=nw;H0=nh}
 const k=pxmm*sc; // px per mm in working image
 const r=rpx*sc,pad=Math.ceil(r)+6,W=W0+2*pad,H=H0+2*pad;
 let hasAlpha=false;for(let i=0;i<W0*H0;i++)if(data[i*4+3]<250){hasAlpha=true;break}
 const src=new Uint8ClampedArray(W*H*4);
 // pad with background colour (opaque case: border median; alpha case: transparent)
 if(!hasAlpha){const bs=[];for(let x=0;x<W0;x++){bs.push(x*4,((H0-1)*W0+x)*4)}for(let y=0;y<H0;y++){bs.push(y*W0*4,(y*W0+W0-1)*4)}
  const med=c=>{const a=bs.map(i=>data[i+c]).sort((p,q)=>p-q);return a[a.length>>1]};const B=[med(0),med(1),med(2)];
  for(let i=0;i<W*H;i++){src[i*4]=B[0];src[i*4+1]=B[1];src[i*4+2]=B[2];src[i*4+3]=255}}
 for(let y=0;y<H0;y++)for(let x=0;x<W0;x++){const a=(y*W0+x)*4,b=((y+pad)*W+x+pad)*4;src[b]=data[a];src[b+1]=data[a+1];src[b+2]=data[a+2];src[b+3]=data[a+3]}
 let m=makeMask(src,W,H,o.tol==null?40:o.tol);
 // remove specks
 const minPx=(o.minAreaMm2==null?4:o.minAreaMm2)*k*k;
 { const lab=new Int32Array(W*H);for(let i=0;i<W*H;i++){if(!m[i]||lab[i])continue;const st=[i],comp=[i];lab[i]=1;
   while(st.length){const j=st.pop(),x=j%W,y=(j/W)|0;for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){const nx=x+dx,ny=y+dy;if(nx<0||ny<0||nx>=W||ny>=H)continue;const q=ny*W+nx;if(m[q]&&!lab[q]){lab[q]=1;st.push(q);comp.push(q)}}}
   if(comp.length<minPx)for(const q of comp)m[q]=0}}
 if(o.fillHoles!==false)m=fillHoles(m,W,H);
 // field: smooth sub-pixel field. outside: dist-to-fg - r - 0.5 ; inside: negative
 const d2=distToFg(m,W,H),f=new Float32Array(W*H);
 if(r>0.01){for(let i=0;i<W*H;i++)f[i]=Math.sqrt(d2[i])-r-0.5}
 else{ // r=0: blur mask for sub-pixel boundary
  const g=new Float32Array(W*H);for(let i=0;i<W*H;i++)g[i]=m[i]?1:0;const t=new Float32Array(W*H);
  for(let pass=0;pass<2;pass++){for(let y=0;y<H;y++)for(let x=0;x<W;x++){let s=0,c=0;for(let j=-2;j<=2;j++){const xx=x+j;if(xx>=0&&xx<W){s+=g[y*W+xx];c++}}t[y*W+x]=s/c}
   for(let y=0;y<H;y++)for(let x=0;x<W;x++){let s=0,c=0;for(let j=-2;j<=2;j++){const yy=y+j;if(yy>=0&&yy<H){s+=t[yy*W+x];c++}}g[y*W+x]=s/c}}
  for(let i=0;i<W*H;i++)f[i]=0.5-g[i]}
 // make sure border is outside
 for(let x=0;x<W;x++){f[x]=Math.max(f[x],0.5);f[(H-1)*W+x]=Math.max(f[(H-1)*W+x],0.5)}for(let y=0;y<H;y++){f[y*W]=Math.max(f[y*W],0.5);f[y*W+W-1]=Math.max(f[y*W+W-1],0.5)}
 let loops=marching(f,W,H).filter(l=>Math.abs(area(l))>minPx);
 // drop hole loops: loops fully inside another loop (after fill they shouldn't exist, but offset merges can)
 const out=[];
 for(const l of loops){
  let pts=l.map(([x,y])=>[(x-pad+0.5)/k,(y-pad+0.5)/k]); // mm, y down
  const smoothPx=(o.smoothMm==null?0.9:o.smoothMm)*k;
  if(smoothPx>0)pts=gaussSmoothClosed(pts,smoothPx);
  const eps=(o.tolMm==null?0.12:o.tolMm);
  let shape=null;
  const raw=pts;
  if(o.snapShapes!==false){const c=fitCircle(raw);if(c&&c.r>1&&c.err<Math.max(0.15,c.r*0.012)&&c.err/c.r<0.02)shape={type:"circle",cx:c.cx,cy:c.cy,r:c.r}}
  if(shape)out.push(shape);else out.push({type:"poly",pts:dpClosed(pts,eps)});
 }
 return {shapes:out,wMm:w/pxmm,hMm:h/pxmm}}
// ---------- layout on sheet ----------
// o.sheetW/sheetH in mm (omit for "image size"), o.orient: "auto"|"portrait"|"landscape", o.marks, o.markSizeMm, o.markInsetMm
function layout(res,o){
 const ms=o.markSizeMm||5,inset=o.markInsetMm||8,pad=3;
 let minx=1e9,miny=1e9,maxx=-1e9,maxy=-1e9;
 for(const sh of res.shapes){if(sh.type==="circle"){minx=Math.min(minx,sh.cx-sh.r);maxx=Math.max(maxx,sh.cx+sh.r);miny=Math.min(miny,sh.cy-sh.r);maxy=Math.max(maxy,sh.cy+sh.r)}
  else for(const[x,y]of sh.pts){minx=Math.min(minx,x);maxx=Math.max(maxx,x);miny=Math.min(miny,y);maxy=Math.max(maxy,y)}}
 minx=Math.min(minx,0);miny=Math.min(miny,0);maxx=Math.max(maxx,res.wMm);maxy=Math.max(maxy,res.hMm); // artwork + cut line box
 const bw=maxx-minx,bh=maxy-miny,edge=(o.marks?inset+ms/2:0)+pad;
 let SW,SH,scale=1,note="";
 if(o.sheetW&&o.sheetH){SW=o.sheetW;SH=o.sheetH;
  const orient=o.orient||"auto";
  if(orient==="portrait"&&SW>SH||orient==="landscape"&&SW<SH||(orient==="auto"&&((bw>bh)!==(SW>SH))))[SW,SH]=[SH,SW];
  const aw=SW-2*edge,ah=SH-2*edge;scale=Math.min(1,aw/bw,ah/bh);
  if(scale<1)note="الرسمة أكبر من الورقة، اتصغرت إلى "+Math.round(scale*100)+"%";}
 else{SW=bw+2*edge+(o.marks?0:0);SH=bh+2*edge}
 if(!(o.sheetW&&o.sheetH)){ if(!o.marks){SW=bw+2*pad;SH=bh+2*pad}}
 const ox=(SW-bw*scale)/2-minx*scale,oy=(SH-bh*scale)/2-miny*scale;
 const T=([x,y])=>[x*scale+ox,y*scale+oy];
 const shapes=res.shapes.map(sh=>sh.type==="circle"?{type:"circle",cx:sh.cx*scale+ox,cy:sh.cy*scale+oy,r:sh.r*scale}:{type:"poly",pts:sh.pts.map(T)});
 const mk=o.marks?[[inset,inset],[SW-inset,inset],[inset,SH-inset],[SW-inset,SH-inset]].map(([cx,cy])=>({cx,cy,s:ms})):[];
 return {SW,SH,shapes,marks:mk,img:{x:ox,y:oy,w:res.wMm*scale,h:res.hMm*scale},scale,note}}
// ---------- outputs ----------
function toSVG(res,o,href){const L=layout(res,o),F=v=>v.toFixed(3);
 let s=`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="${F(L.SW)}mm" height="${F(L.SH)}mm" viewBox="0 0 ${F(L.SW)} ${F(L.SH)}">\n`;
 s+=`<rect id="SHEET" x="0" y="0" width="${F(L.SW)}" height="${F(L.SH)}" fill="none" stroke="#999" stroke-width="0.1"/>\n`;
 if(href)s+=`<g id="ARTWORK"><image x="${F(L.img.x)}" y="${F(L.img.y)}" width="${F(L.img.w)}" height="${F(L.img.h)}" xlink:href="${href}"/></g>\n`;
 s+=`<g id="CUT" fill="none" stroke="#ff0000" stroke-width="0.2" stroke-linejoin="round">\n`;
 for(const sh of L.shapes){if(sh.type==="circle")s+=`<circle cx="${F(sh.cx)}" cy="${F(sh.cy)}" r="${F(sh.r)}"/>\n`;else s+=`<path d="M${sh.pts.map(q=>F(q[0])+","+F(q[1])).join(" L")} Z"/>\n`}
 s+=`</g>\n<g id="MARKS" fill="#000">\n`;for(const m of L.marks)s+=`<circle cx="${F(m.cx)}" cy="${F(m.cy)}" r="${m.s/2}"/>\n`;return s+"</g>\n</svg>\n"}
function toDXF(res,o){const L=layout(res,o),H=L.SH;let d="0\nSECTION\n2\nHEADER\n9\n$ACADVER\n1\nAC1009\n9\n$INSUNITS\n70\n4\n0\nENDSEC\n0\nSECTION\n2\nENTITIES\n";
 for(const sh of L.shapes){if(sh.type==="circle")d+=`0\nCIRCLE\n8\nCUT\n62\n1\n10\n${sh.cx.toFixed(4)}\n20\n${(H-sh.cy).toFixed(4)}\n30\n0\n40\n${sh.r.toFixed(4)}\n`;
  else{d+="0\nPOLYLINE\n8\nCUT\n62\n1\n66\n1\n70\n1\n";for(const[x,y]of sh.pts)d+=`0\nVERTEX\n8\nCUT\n10\n${x.toFixed(4)}\n20\n${(H-y).toFixed(4)}\n30\n0\n`;d+="0\nSEQEND\n8\nCUT\n"}}
 for(const m of L.marks)d+=`0\nCIRCLE\n8\nMARKS\n62\n7\n10\n${m.cx.toFixed(4)}\n20\n${(H-m.cy).toFixed(4)}\n30\n0\n40\n${(m.s/2).toFixed(4)}\n`;
 d+=`0\nPOLYLINE\n8\nSHEET\n62\n8\n66\n1\n70\n1\n`;for(const[x,y]of[[0,0],[L.SW,0],[L.SW,L.SH],[0,L.SH]])d+=`0\nVERTEX\n8\nSHEET\n10\n${x.toFixed(4)}\n20\n${(H-y).toFixed(4)}\n30\n0\n`;d+="0\nSEQEND\n8\nSHEET\n";
 return d+"0\nENDSEC\n0\nEOF\n"}
const api={run,layout,toSVG,toDXF,area};
if(typeof module!=="undefined")module.exports=api;else root.CutCore=api;
})(this);
