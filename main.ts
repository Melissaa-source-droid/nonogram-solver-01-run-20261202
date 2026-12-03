import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const U=0,F=1,E=2,MW=150000,MT=300000,PC=64,BC=32,CU=20,MR=8;
function P(t){let l=t.split('\n'),a=l[0].trim().split(/\s+/).map(Number),w=a[0],h=a[1],r=[],c=[];
for(let y=0;y<h;y++){let s=(l[1+y]||'0').trim();r.push(s=='0'||!s?[]:s.split(/\s+/).map(Number))}
for(let x=0;x<w;x++){let s=(l[1+h+x]||'0').trim();c.push(s=='0'||!s?[]:s.split(/\s+/).map(Number))}
return{w,h,r,c}}
class W{constructor(L,K){this.a=new Int32Array(L+1);this.b=new Int32Array(L+1);this.f=new Uint8Array((K+1)*(L+1));this.g=new Uint8Array((K+1)*(L+1));this.m=new Int32Array(L+1);this.e=new Uint8Array(L);this.c=new Int32Array((K+1)*(L+1))}}
function S(l,cl,o,k){let L=l.length,n=cl.length,Wd=L+1,{a,b,f,g,m,e}=k;f.fill(0);g.fill(0);
for(let i=0;i<L;i++){a[i+1]=a[i]+(l[i]==F);b[i+1]=b[i]+(l[i]==E)}
let NF=(x,y)=>a[y]-a[x]==0,NE=(x,y)=>b[y]-b[x]==0;
for(let i=0;i<=L;i++)f[i]=NF(0,i)?1:0;
for(let j=1;j<=n;j++){let q=cl[j-1],B=j*Wd,V=(j-1)*Wd;
for(let i=1;i<=L;i++){let ok=f[B+i-1]==1&&l[i-1]!=F,s=i-q;
if(!ok&&s>=0&&NE(s,i)){if(j==1)ok=f[s]==1;else ok=s>=1&&l[s-1]!=F&&f[V+s-1]==1}
f[B+i]=ok?1:0}}
if(f[n*Wd+L]!=1)return false;
for(let i=0;i<=L;i++)g[n*Wd+i]=NF(i,L)?1:0;
for(let j=n-1;j>=0;j--){let q=cl[j],B=j*Wd,N=(j+1)*Wd;
for(let i=L-1;i>=0;i--){let ok=l[i]!=F&&g[B+i+1]==1,y=i+q;
if(!ok&&y<=L&&NE(i,y)){if(j==n-1)ok=g[n*Wd+y]==1;else ok=y<L&&l[y]!=F&&g[N+y+1]==1}
g[B+i]=ok?1:0}}
e.fill(0);
for(let c=0;c<L;c++){if(l[c]==F)continue;
for(let j=0;j<=n;j++)if(f[j*Wd+c]==1&&g[j*Wd+c+1]==1){e[c]=1;break}}
m.fill(0);
for(let j=0;j<n;j++){let q=cl[j];
for(let s=0;s+q<=L;s++){if(!NE(s,s+q))continue;
let lf=j==0?f[s]==1:s>=1&&l[s-1]!=F&&f[j*Wd+s-1]==1;
if(!lf)continue;
let y=s+q,rt=j==n-1?g[n*Wd+y]==1:y<L&&l[y]!=F&&g[(j+1)*Wd+y+1]==1;
if(!rt)continue;m[s]++;m[y]--}}
let r=0;
for(let c=0;c<L;c++){r+=m[c];let cf=r>0,ce=e[c]==1;
if(l[c]==U){if(cf&&!ce)o[c]=F;else if(ce&&!cf)o[c]=E;else if(!cf&&!ce)return false;else o[c]=U}
else if(l[c]==F){if(!cf)return false;o[c]=F}
else{if(!ce)return false;o[c]=E}}
return true}
function C(l,cl,k,cap){let L=l.length,n=cl.length,Wd=L+1,{a,b,c}=k;c.fill(0);
for(let i=0;i<L;i++){a[i+1]=a[i]+(l[i]==F);b[i+1]=b[i]+(l[i]==E)}
let NF=(x,y)=>a[y]-a[x]==0,NE=(x,y)=>b[y]-b[x]==0;
for(let i=0;i<=L;i++)c[i]=NF(0,i)?1:0;
for(let j=1;j<=n;j++){let q=cl[j-1],B=j*Wd,V=(j-1)*Wd;
for(let i=1;i<=L;i++){let v=0;
if(c[B+i-1]>0&&l[i-1]!=F)v+=c[B+i-1];
let s=i-q;
if(s>=0&&NE(s,i)){if(j==1)v+=c[s];else if(s>=1&&l[s-1]!=F)v+=c[V+s-1]}
c[B+i]=v>cap?cap+1:v}}
return c[n*Wd+L]}
function N(l,cl,cap){let L=l.length,n=cl.length,o=[],cur=new Uint8Array(L);
let pl=(j,fr)=>{if(o.length>=cap)return;
if(j==n){for(let i=fr;i<L;i++){if(l[i]==F)return;cur[i]=E}o.push(cur.slice());return}
let q=cl[j],rs=0;
for(let t=j+1;t<n;t++)rs+=cl[t]+1;
let la=L-q-rs;
for(let s=fr;s<=la;s++){let ok=true;
for(let i=s;i<s+q;i++)if(l[i]==E){ok=false;break}
if(!ok)continue;
if(s>0&&l[s-1]==F)continue;
for(let i=fr;i<s;i++){if(l[i]==F){ok=false;break}cur[i]=E}
if(!ok)continue;
for(let i=s;i<s+q;i++)cur[i]=F;
if(s+q<L)cur[s+q]=E;
pl(j+1,s+q+1);
if(o.length>=cap)return}};
pl(0,0);return o}
function V(l,cl){let b=0,r=0;
for(let i=0;i<=l.length;i++){let f=i<l.length&&l[i]==F;
if(f)r++;else if(r>0){if(b>=cl.length||cl[b]!=r)return false;b++;r=0}}
return b==cl.length}
class SV{
constructor(p,lim){this.p=p;let L=Math.max(p.w,p.h),K=0;
for(let c of p.r)K=Math.max(K,c.length);
for(let c of p.c)K=Math.max(K,c.length);
this.wk=new W(L,K);this.lb=new Uint8Array(L);this.lo=new Uint8Array(L);this.work=0;this.lim=lim}
pg(g,dr,dc){let{w,h}=this.p,R=dr||new Uint8Array(h).fill(1),C=dc||new Uint8Array(w).fill(1),q=[];
for(let y=0;y<h;y++)if(R[y])q.push(y);
for(let x=0;x<w;x++)if(C[x])q.push(h+x);
let hd=0;
while(hd<q.length){let id=q[hd++],rw=id<h,ix=rw?id:id-h,Ln=rw?w:h,cl=rw?this.p.r[ix]:this.p.c[ix],D=rw?R:C;
if(!D[ix])continue;D[ix]=0;
let un=0;
for(let i=0;i<Ln;i++){let c=rw?ix*w+i:i*w+ix;this.lb[i]=g[c];if(g[c]==U)un++}
let ln=this.lb.subarray(0,Ln);
if(un==0){if(!V(ln,cl))return'c';continue}
if(++this.work>this.lim)return'o';
this.lo.set(ln);
if(!S(ln,cl,this.lo,this.wk))return'c';
for(let i=0;i<Ln;i++){let c=rw?ix*w+i:i*w+ix;
if(this.lo[i]!=g[c]){g[c]=this.lo[i];
if(rw){if(!C[i]){C[i]=1;q.push(h+i)}}
else if(!R[i]){R[i]=1;q.push(i)}}}}
for(let i=0;i<g.length;i++)if(g[i]==U)return's';
return'v'}
tc(g,cell,val){let n=g.slice();n[cell]=val;let{w,h}=this.p,dr=new Uint8Array(h),dc=new Uint8Array(w);
dr[(cell/w)|0]=1;dc[cell%w]=1;
return{g:n,s:this.pg(n,dr,dc)}}
pb(g){let r=this.pg(g,null,null);
if(r!='s')return r;
for(let mv=true;mv;){mv=false;
for(let cell=0;cell<g.length;cell++){
if(g[cell]!=U)continue;
if(this.work>this.lim)return'o';
let a=this.tc(g,cell,F);
if(a.s=='v'){g.set(a.g);return'v'}
if(a.s=='o')return'o';
let b=this.tc(g,cell,E);
if(b.s=='o')return'o';
if(b.s=='v'&&a.s=='c'){g.set(b.g);return'v'}
if(a.s=='c'&&b.s=='c')return'c';
let ch=false;
if(a.s=='c'){g.set(b.g);ch=true}
else if(b.s=='c'){g.set(a.g);ch=true}
else{for(let i=0;i<g.length;i++)if(g[i]==U&&a.g[i]!=U&&a.g[i]==b.g[i]){g[i]=a.g[i];ch=true}
if(ch){r=this.pg(g,null,null);if(r!='s')return r}}
if(ch)mv=true}}
return's'}
bl(g){let{w,h}=this.p,bst=null;
let cs=(rw,ix,ln,cl)=>{let u=0;
for(let i=0;i<ln.length;i++)if(ln[i]==U)u++;
if(!u||u>CU)return;
let c=C(ln,cl,this.wk,PC);
if(c>PC||!c)return;
if(!bst||c<bst.c)bst={r:rw,i:ix,c}};
for(let y=0;y<h;y++){cs(true,y,g.subarray(y*w,(y+1)*w),this.p.r[y]);if(bst&&bst.c<=1)return bst}
for(let x=0;x<w;x++){for(let y=0;y<h;y++)this.lb[y]=g[y*w+x];cs(false,x,this.lb.subarray(0,h),this.p.c[x]);if(bst&&bst.c<=1)return bst}
return bst}
rl(g,rw,ix){let{w,h}=this.p;
if(rw)return g.slice(ix*w,(ix+1)*w);
let c=new Uint8Array(h);for(let y=0;y<h;y++)c[y]=g[y*w+ix];return c}
al(g,rw,ix,v){let{w,h}=this.p;
if(rw)g.set(v,ix*w);else for(let y=0;y<h;y++)g[y*w+ix]=v[y]}
lp(g){let b=this.bl(g);if(!b)return's';
let cl=b.r?this.p.r[b.i]:this.p.c[b.i],ln=this.rl(g,b.r,b.i),ps=N(ln,cl,PC);
if(!ps.length)return'c';
if(ps.length==1){this.al(g,b.r,b.i,ps[0]);return this.pg(g,null,null)}
let sv=[];
for(let pl of ps){if(this.work>this.lim)return'o';
let n=g.slice();this.al(n,b.r,b.i,pl);
let{w,h}=this.p,dr=new Uint8Array(h),dc=new Uint8Array(w);
if(b.r)for(let x=0;x<w;x++)if(pl[x]!=ln[x])dc[x]=1;
else for(let y=0;y<h;y++)if(pl[y]!=ln[y])dr[y]=1;
let st=this.pg(n,dr,dc);
if(st=='v'){g.set(n);return'v'}
if(st=='o')return'o';
if(st!='c')sv.push(n)}
if(!sv.length)return'c';
if(sv.length==1){g.set(sv[0]);return this.pg(g,null,null)}
let ch=false;
for(let i=0;i<g.length;i++){if(g[i]!=U)continue;
let v=sv[0][i];if(v==U)continue;
let all=true;
for(let s=1;s<sv.length;s++)if(sv[s][i]!=v){all=false;break}
if(all){g[i]=v;ch=true}}
if(!ch)return's';
return this.pg(g,null,null)}
st(g){let r=this.pb(g);if(r!='s')return r;
for(let q=0;q<MR;q++){let b=this.cu(g);
r=this.lp(g);if(r!='s')return r;
if(this.cu(g)>=b)return's';
r=this.pb(g);if(r!='s')return r}
return's'}
cu(g){let n=0;for(let i=0;i<g.length;i++)if(g[i]==U)n++;return n}
bc(g){let{w,h}=this.p,bi=-1,bn=1/0;
for(let y=0;y<h;y++){let n=0,f=-1;
for(let x=0;x<w;x++)if(g[y*w+x]==U){n++;if(f<0)f=y*w+x}
if(n>0&&n<bn){bn=n;bi=f}}
for(let x=0;x<w;x++){let n=0,f=-1;
for(let y=0;y<h;y++)if(g[y*w+x]==U){n++;if(f<0)f=y*w+x}
if(n>0&&n<bn){bn=n;bi=f}}
return bi}
vs(g){let s=this.st(g);
if(s=='v')return g.slice();
if(s!='s')return null;
let b=this.bl(g);
if(b&&b.c<=BC&&b.c>1){let cl=b.r?this.p.r[b.i]:this.p.c[b.i],ln=this.rl(g,b.r,b.i),ps=N(ln,cl,BC);
for(let pl of ps){let n=g.slice();this.al(n,b.r,b.i,pl);
let r=this.vs(n);if(r)return r;
if(this.work>this.lim)return null}
return null}
let cell=this.bc(g);
if(cell<0)return null;
for(let v of[F,E]){let n=g.slice();n[cell]=v;
let r=this.vs(n);if(r)return r;
if(this.work>this.lim)return null}
return null}
solve(){let g=new Uint8Array(this.p.w*this.p.h),r=this.vs(g);
if(r)return r;
let o=g.slice();for(let i=0;i<o.length;i++)if(o[i]==U)o[i]=E;return o}
sf(s){let g=s.slice(),r=this.vs(g);return r||null}
}
class B{constructor(L,K){this.f=new Float64Array((K+1)*(L+1));this.g=new Float64Array((K+1)*(L+1));this.p=new Float64Array(L+1);this.d=new Float64Array(L+1)}}
function SM(w,cl,out,bw){let L=w.length,k=cl.length,Wd=L+1,{f,g,p,d}=bw,mean=0;
for(let i=0;i<L;i++)mean+=w[i];mean/=L;
p[0]=0;for(let i=0;i<L;i++)p[i+1]=p[i]+w[i]-mean;
let bf=(s,e)=>{let a=p[e]-p[s];if(a>700)a=700;else if(a<-700)a=-700;return Math.exp(a)};
for(let i=0;i<=L;i++)f[i]=1;
for(let j=1;j<=k;j++){let q=cl[j-1],B=j*Wd,V=(j-1)*Wd;f[B]=0;
for(let i=1;i<=L;i++){let v=f[B+i-1],s=i-q;
if(s>=0){let F=bf(s,i);
if(j==1)v+=F;else if(s>=1)v+=f[V+s-1]*F}
f[B+i]=v}}
let Z=f[k*Wd+L];
if(!(Z>0)||!isFinite(Z))return false;
for(let i=0;i<=L;i++)g[k*Wd+i]=1;
for(let j=k-1;j>=0;j--){let q=cl[j],B=j*Wd,N=(j+1)*Wd;g[B+L]=0;
for(let i=L-1;i>=0;i--){let v=g[B+i+1],e=i+q;
if(e<=L){let F=bf(i,e);
if(j==k-1)v+=F;else if(e<L)v+=F*g[N+e+1]}
g[B+i]=v}}
d.fill(0);
for(let j=0;j<k;j++){let q=cl[j],N=(j+1)*Wd;
for(let s=0;s+q<=L;s++){let e=s+q,F=bf(s,e);
let be=j==0?1:s>=1?f[j*Wd+s-1]:0;
if(!be)continue;
let af=j==k-1?1:e<L?g[N+e+1]:0;
let co=be*F*af/Z;
if(!co)continue;
d[s]+=co;d[e]-=co}}
let r=0;
for(let c=0;c<L;c++){r+=d[c];out[c]=r}
return true}
function LG(p){if(p<1e-9)p=1e-9;if(p>1-1e-9)p=1-1e-9;return Math.log(p/(1-p))}
function BP(p,mi){let{w,h}=p,N=w*h,L=Math.max(w,h),K=0;
for(let c of p.r)K=Math.max(K,c.length);
for(let c of p.c)K=Math.max(K,c.length);
let bw=new B(L,K),wl=new Float64Array(L),mg=new Float64Array(L),Lr=new Float64Array(N),Lc=new Float64Array(N),bn=new Uint8Array(N),dm=.3;
let cw=v=>v<-15?-15:v>15?15:v;
for(let it=0;it<mi;it++){
for(let y=0;y<h;y++){for(let x=0;x<w;x++)wl[x]=cw(Lc[y*w+x]);
if(!SM(wl.subarray(0,w),p.r[y],mg,bw))return null;
for(let x=0;x<w;x++){let c=y*w+x;Lr[c]=(1-dm)*Lr[c]+dm*(LG(mg[x])-Lc[c])}}
for(let x=0;x<w;x++){for(let y=0;y<h;y++)wl[y]=cw(Lr[y*w+x]);
if(!SM(wl.subarray(0,h),p.c[x],mg,bw))return null;
for(let y=0;y<h;y++){let c=y*w+x;Lc[c]=(1-dm)*Lc[c]+dm*(LG(mg[y])-Lr[c])}}
if((it+1)%25==0||it==mi-1){let vR=0,vC=0;
for(let i=0;i<N;i++)bn[i]=Lr[i]+Lc[i]>=0?1:0;
for(let y=0;y<h;y++)if(!V(bn.subarray(y*w,(y+1)*w),p.r[y]))vR++;
for(let x=0;x<w;x++){for(let y=0;y<h;y++)wl[y]=bn[y*w+x];
if(!V(wl.subarray(0,h),p.c[x]))vC++}
if(!vR&&!vC){let bf2=new Float64Array(N);
for(let i=0;i<N;i++)bf2[i]=Lr[i]+Lc[i];
return{g:bn,b:bf2,vR:0,vC:0}}
if(it==mi-1){let bf2=new Float64Array(N);
for(let i=0;i<N;i++)bf2[i]=Lr[i]+Lc[i];
return{g:bn,b:bf2,vR,vC}}}}
return null}
function GT(p,g){let s='';
for(let y=0;y<p.h;y++){for(let x=0;x<p.w;x++)s+=g[y*p.w+x]==F?'#':'.';s+='\n'}
return s}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
let TW=0;
for(let id of readdirSync(I).sort()){
let p=P(readFileSync(`${I}/${id}/puzzle.txt`,'utf8'));
let lim=Math.min(MW,MT-TW),sv=new SV(p,Math.max(lim,0));
let used=0,grid=null,bp=BP(p,200);
if(bp){let vR=new Set,vC=new Set;
for(let y=0;y<p.h;y++)if(!V(bp.g.subarray(y*p.w,(y+1)*p.w),p.r[y]))vR.add(y);
for(let x=0;x<p.w;x++){let c=new Uint8Array(p.h);
for(let y=0;y<p.h;y++)c[y]=bp.g[y*p.w+x];
if(!V(c,p.c[x]))vC.add(x)}
let nU=vR.size*p.w+vC.size*p.h-vR.size*vC.size;
if(nU/(p.w*p.h)<=.6){let rk=[];
for(let i=0;i<p.w*p.h;i++){let y=(i/p.w)|0,x=i%p.w;
if(!vR.has(y)&&!vC.has(x))rk.push(i)}
rk.sort((a,b)=>Math.abs(bp.b[a])-Math.abs(bp.b[b]));
for(let K of[0,150,400]){let ex=new Set(rk.slice(0,K)),st=new Uint8Array(p.w*p.h);
for(let y=0;y<p.h;y++)for(let x=0;x<p.w;x++){let c=y*p.w+x;
st[c]=vR.has(y)||vC.has(x)||ex.has(c)?U:bp.g[c]==1?F:E}
let rl2=Math.min(30000,Math.max(lim-used,0));
if(rl2<5000)break;
let rs=new SV(p,rl2),res=rs.sf(st);
used+=rs.work;
if(res){let ok=true;
for(let y=0;y<p.h&&ok;y++)if(!V(res.subarray(y*p.w,(y+1)*p.w),p.r[y]))ok=false;
for(let x=0;x<p.w&&ok;x++){let c=new Uint8Array(p.h);
for(let y=0;y<p.h;y++)c[y]=res[y*p.w+x];
if(!V(c,p.c[x]))ok=false}
if(ok){grid=res;break}}}}}
if(!grid){let fs=new SV(p,Math.max(lim-used,0));grid=fs.solve();used+=fs.work}
TW+=used;
mkdirSync(`${O}/${id}`,{recursive:true});
writeFileSync(`${O}/${id}/solution.txt`,GT(p,grid))}
