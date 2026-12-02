import{readdirSync as RD,readFileSync as RF,writeFileSync as WF,mkdirSync as MD}from'node:fs';
let W,H,R,C,N,a,b,F,K,df,cf,ce,po,pi,fx,r2c,c2r,st;
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',Q=35e4,DL=Date.now()+56e3,E=1e-4;
function L(n,cl){let k=cl.length,M=n+1,S=M+1,i,j,t,f,w,l,Z,r=0,q;
for(i=0;i<n;i++){q=fx[i];if(q==1)a[i]=0,b[i]=1;else if(q==2)a[i]=1,b[i]=0;else q=pi[i],q<.5?(a[i]=1,b[i]=q/(1-q)):(b[i]=1,a[i]=(1-q)/q)}
a[n]=1;b[n]=0;F.fill(0);K.fill(0);F[0]=1;K[k*S+M]=1;
for(j=0;j<=k;j++){l=cl[j];for(i=0;i<M;i++)if(f=F[j*S+i]){F[j*S+i+1]+=f*a[i];if(j<k&&i+l<M){w=f*a[i+l];for(t=i;t<i+l;t++)w*=b[t];F[(j+1)*S+i+l+1]+=w}}}
if(!((Z=F[k*S+M])>0))return 0;
for(j=k;j>=0;j--){l=cl[j];for(i=M-1;i>=0;i--){f=a[i]*K[j*S+i+1];if(j<k&&i+l<M&&(w=K[(j+1)*S+i+l+1])){w*=a[i+l];for(t=i;t<i+l;t++)w*=b[t];f+=w}K[j*S+i]=f}}
df.fill(0);cf.fill(0);ce.fill(0);
for(j=0;j<=k;j++)for(i=0;i<n;i++)if(F[j*S+i]*a[i]*K[j*S+i+1]>0)ce[i]=1;
for(j=0;j<k;j++){l=cl[j];for(i=0;i+l<M;i++)if(f=F[j*S+i]){w=f*K[(j+1)*S+i+l+1]*a[i+l];for(t=i;t<i+l;t++)w*=b[t];if(w>0){df[i]+=w;df[i+l]-=w;cf[i]++;cf[i+l]--;ce[i+l]=1}}}
for(i=0;i<n;i++){r+=df[i];q=r/Z;po[i]=q<0?0:q>1?1:q;if(i)cf[i]+=cf[i-1]}return 1}
function P(g,c){let d=new Uint8Array(H+W),z,o,s,n,i,v,m=1;
if(c<0)d.fill(1);else d[c/W|0]=d[H+c%W]=1;
while(m){m=0;for(z=0;z<H+W;z++)if(d[z]){d[z]=0;
if(++st.w>Q||Date.now()>DL)return st.t=1,0;
o=z<H?z*W:z-H;s=z<H?1:W;n=z<H?W:H;
for(i=0;i<n;i++)fx[i]=g[o+i*s],pi[i]=.5;
if(!L(n,z<H?R[z]:C[z-H]))return 0;
for(i=0;i<n;i++)if(!fx[i]){v=cf[i]?ce[i]?0:1:ce[i]?2:3;if(v>2)return 0;if(v)g[o+i*s]=v,d[z<H?H+i:i]=1,m=1}}}
return 1}
function U(g){let u=0;for(const v of g)u+=!v;return u}
function PR(g){let m=1,c,k,x,y,p,q;
while(m){m=0;for(c=0;c<N;c++)if(!g[c]){
x=g.slice();x[c]=1;p=P(x,c);if(st.t)return 0;
y=g.slice();y[c]=2;q=P(y,c);if(st.t)return 0;
if(!p&&!q)return 0;
if(!p||!q){g.set(p?x:y);m=1}else{for(k=0;k<N;k++)if(!g[k]&&x[k]&&x[k]==y[k])g[k]=x[k],m=2;if(m>1&&!P(g,-1))return 0}}}
return 1}
function BP(g){for(let it=0;it<3;it++){st.w+=H+W;for(let z=0;z<H+W;z++){let r=z<H,o=r?z*W:z-H,s=r?1:W,n=r?W:H,i,c,p,q,x,A=r?c2r:r2c,B=r?r2c:c2r;
for(i=0;i<n;i++)c=o+i*s,fx[i]=g[c],pi[i]=A[c];
if(!L(n,r?R[z]:C[z-H]))return 0;
for(i=0;i<n;i++){c=o+i*s;if(g[c])B[c]=g[c]==1?1-E:E;else{p=Math.min(1-1e-12,Math.max(1e-12,po[i]));q=pi[i];x=p/(1-p)/(q/(1-q));x/=1+x;B[c]=(B[c]+Math.min(1-E,Math.max(E,x)))/2}}}}return 1}
function S(g,c){if(!P(g,c))return 0;if(!U(g))return 1;
if(U(g)<=400){if(!PR(g))return 0;if(!U(g))return 1}
if(!BP(g))return 0;
let h=g.slice(),k=0,bc=-1,bv=-1,bq=1,j,v,x,y,q;
for(j=0;j<N;j++)if(!g[j]){x=r2c[j];y=c2r[j];q=x*y/(x*y+(1-x)*(1-y));if(q>1-1e-6)h[j]=1,k++;else if(q<1e-6)h[j]=2,k++;if((v=Math.abs(q-.5))>bv)bv=v,bc=j,bq=q<.5?2:1}
if(k>1&&S(h,-1))return g.set(h),1;
if(st.t)return 0;
for(v of[bq,3-bq]){h=g.slice();h[bc]=v;if(S(h,bc))return g.set(h),1;if(st.t)return 0}return 0}
for(const id of RD(I).sort()){let t=RF(I+'/'+id+'/puzzle.txt','utf8').trim().split('\n'),cl=l=>l.trim()=='0'?[]:l.trim().split(/\s+/).map(Number);
[W,H]=t[0].split(' ').map(Number);R=t.slice(1,1+H).map(cl);C=t.slice(1+H,1+H+W).map(cl);N=W*H;
let m=Math.max(W,H)+2,k=Math.max(...R.concat(C).map(x=>x.length))+1,f=()=>new Float64Array(m);
a=f();b=f();df=f();po=f();pi=f();F=new Float64Array(k*(m+1));K=new Float64Array(k*(m+1));cf=new Int32Array(m);ce=new Uint8Array(m);fx=new Int8Array(m);
r2c=new Float64Array(N).fill(.5);c2r=new Float64Array(N).fill(.5);st={w:0,t:0};
let g=new Int8Array(N);S(g,-1);
MD(O+'/'+id,{recursive:true});
WF(O+'/'+id+'/solution.txt',Array.from({length:H},(_,y)=>Array.from(g.subarray(y*W,y*W+W),v=>v==1?'#':'.').join('')).join('\n')+'\n')}
