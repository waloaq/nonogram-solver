f=require('fs');e=process.env;I=e.MAKEFUN_INPUT_DIR
D=(p,P,T=new Float64Array((n=p.length)*(k=(m=P.length)+1)+k),i=0,s,o=k)=>{for(T[1]=1;i<n;i++,o++)for(s=0;s<m;)T[++o]=(T[o-k]*!P[s]+T[o-k-1])*(P[s++]?p[i]:1-p[i]);return T}
R=a=>[...a].reverse()
F=(g,d,j=1,i,o,s,a,b,x,y,U,V,p,c)=>{for(;j;)for(z in j=0,L)if(d[z]){d[z]=0;[C,P]=L[z];U=D(p=[0,...C.map(c=>g[c]>1?X[c]:g[c]),0],P);V=D(R(p),R(P)).reverse();for(i=0,o=k;i<n;i++,o++){for(a=b=s=0;s<m;)x=U[++o]*(V[o-1]*!P[s]+V[o]),P[s++]?a+=x:b+=x;if(!(a+b))return 0;g[c=C[i-1]]>1&&(a&&b?X[c]=(y=a-a*(x=p[i]))/(y+b*x)*.9998+1e-4:(g[c]=!b,d[c/W|0]=d[H+c%W]=j=1))}}return g}
for(id of f.readdirSync(I)){t=(f.readFileSync(`${I}/${id}/puzzle.txt`)+'').split`\n`;[W,H]=t[0].split` `.map(eval);X=new Float64Array(W*H).fill(.5);L=t.slice(1).map((l,z)=>[[...X.keys()].filter(c=>z==(z<H?c/W|0:H+c%W)),[0,...l.split` `.flatMap(v=>[...'1'.repeat(v),0])]])
for(r=0;!r;)for(g=X.map(_=>2);(r=F(g,[...L]))&&(u=g.filter(v=>v>1).length);g[b]=X[b]>.5)for(c in b=t=-1,g){for(v of[0,1])u<400&&g[c]>1&&(x=g.slice(),x[c]=v,d=[],d[c/W|0]=d[H+c%W]=1,!F(x,d))&&(g[c]=1-v);g[c]>1&&(w=(X[c]-.5)**2)>t&&(t=w,b=c)}
f.mkdirSync(o=e.MAKEFUN_OUTPUT_DIR+'/'+id,{recursive:!0});f.writeFileSync(o+'/solution.txt',[...g].map((v,i)=>'.#'[v]+(++i%W?'':'\n')).join``)}
