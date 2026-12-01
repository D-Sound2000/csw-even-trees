"use strict";

// All quotients used as indices have nonnegative integral operands.
const floorDiv = (a,b) => Number(BigInt(a)/BigInt(b));
const ceilDiv = (a,b) => floorDiv(a+b-1,b);
const insist = (condition, message) => { if (!condition) throw Error(message); };
function profiles(d, independent) {
  const memo = new Map();
  function choose(n,k) {
    if (k < 0 || k > n) return 0n;
    let a=1n;
    for (let i=1; i<=k; ++i) a=a*BigInt(n-i+1)/BigInt(i);
    return a;
  }
  return function F(k,n) {
    if (k===0) return 1n;
    if (k===1) return BigInt(n);
    if (n<k) return 0n;
    if (n<=d) return choose(n,k);
    const key=k+","+n;
    if (memo.has(key)) return memo.get(key);
    const q=floorDiv(n,d), r=n%d, p=floorDiv(k,d), b=k%d;
    const fl=F(p,q), gl=F(p+1,q), fh=F(p,q+1), gh=F(p+1,q+1);
    let crossing=0n;
    if (independent) {
      const v=Array(b+1).fill(0n); v[0]=1n;
      for (let i=0;i<d;i++) {
        const f=i<d-r?fl:fh, g=i<d-r?gl:gh;
        for (let h=b;h>0;--h) v[h]=v[h]*f+v[h-1]*g;
        v[0]*=f;
      }
      crossing=v[b];
    } else {
      for (let i=Math.max(0,b-r);i<=Math.min(b,d-r);i++) {
        crossing+=choose(d-r,i)*choose(r,b-i)*fl**BigInt(d-r-i)*
          gl**BigInt(i)*fh**BigInt(r-b+i)*gh**BigInt(b-i);
      }
    }
    const total=BigInt(d-r)*F(k,q)+BigInt(r)*F(k,q+1)+crossing;
    memo.set(key,total);
    return total;
  };
}
function firstTrue(lo,end,predicate) {
  let a=lo,b=end+1;
  while (a<b) {
    const m=floorDiv(a+b,2);
    if (predicate(m)) b=m;
    else a=m+1;
  }
  return a;
}
function bracket(d,p,normalized,F) {
  const f=n=>F(p,n), g=n=>F(p+1,n);
  const v=normalized?d*p:p;
  const top=s=>floorDiv((d-1)*(v+1)*(s+p+(normalized?2:0))-1,(d-1)*v-1);
  const dense=normalized?floorDiv(Math.max(d,6)*p,2)-1:
    Math.min(d*p-1,ceilDiv(Math.max(d,6)*(p+1),2));
  const left=s=>Math.max(s+(normalized?0:2),dense+1);
  function growth(L,H,x) {
    const y=BigInt((d-1)*(normalized?d:1)*L);
    return normalized?
      1000000n*y*f(H+1)*g(x)>=1000001n*(y+1n)*f(H)*g(x+1):
      y*f(H+1)*g(x-1)>=(y+1n)*f(H)*g(x);
  }
  function prefix(L,H,X) {
    if (!g(L)) return null;
    if (normalized) {
      const num=1000001n*g(X+1)*f(L), den=1000000n*f(X+1)*g(L);
      if (num<=2n*den && X+1<=d*p) return "free";
      if (num>=2n*den || d*L<2*(X+1)) return null;
      const t=BigInt(1+(d-1)*(d*L-2*(X+1))), h=BigInt(H+1), j=BigInt(p);
      const credit=6n*h**3n+6n*t*j*h**2n+3n*t*(t-1n)*j*j*h+t*(t-1n)*(t-2n)*j**3n;
      return credit*(2n*den-num)>=24n*den*h**3n?"paid":null;
    }
    const u=floorDiv(d,2), v=d-1-u, cap=ceilDiv(X,d);
    const den=BigInt(v)*g(L)*f(X), num=den-BigInt(u)*(g(X)*f(L)-g(L)*f(X));
    if (num<0n) return null;
    if (X<d*p || !f(cap)) return "free";
    return num*f(L)**BigInt(d-2)*g(L)>=den*f(cap)**BigInt(d-2)*g(X-2)?"paid":null;
  }
  return {f,g,top,dense,left,growth,prefix};
}
function makeCover(d,p,normalized,F) {
  const {top,dense,left,growth,prefix}=bracket(d,p,normalized,F);
  const last=24*(p+(normalized?1:0))-1, blocks=[];
  function test(L,H,patch) {
    const min=left(L),max=top(H);
    if (min>max) return [L,H,max+1,[]];
    if (normalized && L===p) return null;
    const cut=firstTrue(min,max,x=>growth(L,H,x));
    if (min===cut) return [L,H,cut,[]];
    const tag=prefix(L,H,cut-1);
    if (tag) return [L,H,cut,[[tag,min,cut-1]]];
    if (!patch || normalized || L!==H) return null;
    const segments=[];
    for (let x=min;x<cut;x++) {
      const label=prefix(L,L,x)||"patch";
      if (segments.length && segments.at(-1)[0]===label) segments.at(-1)[2]=x;
      else segments.push([label,x,x]);
    }
    return [L,H,cut,segments];
  }
  for (let L=p;L<=last;) {
    let best=test(L,L,false);
    if (!best) best=test(L,L,true);
    else {
      let low=L,high=last+1;
      while (high-low>1) {
        const m=floorDiv(low+high,2), w=test(L,m,false);
        if (w) { low=m; best=w; } else high=m;
      }
    }
    insist(best,"no cover "+[d,p,L]);
    blocks.push(best); L=best[1]+1;
  }
  return blocks;
}
function patchVertices(d,p,s,x,F) {
  function cross(sizes,b) {
    const v=Array(b+1).fill(0n); v[0]=1n;
    for (const n of sizes) {
      for (let u=b;u>0;--u) v[u]=F(p,n)*v[u]+F(p+1,n)*v[u-1];
      v[0]*=F(p,n);
    }
    return v[b];
  }
  for (let b=0;b<d;b++) {
    const k=d*p+b, loss=F(k,x)-F(k,x-1)-F(k,s+1)+F(k,s);
    insist(loss>=0n,"negative within loss");
    for (let j=0;j<=d-2;j++) {
      const mid=Array(d-2-j).fill(s).concat(Array(j).fill(x));
      const gain=cross([s+1,x-1,...mid],b)-cross([s,x,...mid],b);
      insist(gain*F(p,s)**BigInt(j)>=loss*F(p,x)**BigInt(j),"vertex "+[d,p,s,x,b,j]);
    }
  }
  return d*(d-1);
}
function replay(d,p,normalized,blocks,F) {
  const {f,g,top,dense,left,growth,prefix}=bracket(d,p,normalized,F);
  const last=24*(p+(normalized?1:0))-1;
  let expect=p,cells=0,rows=0,patches=0,vertices=0;
  for (let z=p;z<=top(last);z++) {
    insist(f(z)**2n>=f(z-1)*f(z+1) && g(z)**2n>=g(z-1)*g(z+1),"scalar log concavity");
    insist(f(z+1)>=f(z) && g(z+1)>=g(z) && g(z+1)*f(z)>=g(z)*f(z+1),"ratio");
  }
  for (const [L,H,cut,segments] of blocks) {
    insist(L===expect && H>=L && H<=last,"row bounds");
    expect=H+1;
    const A=left(L), M=top(H);
    insist(cut<=M+1 && (A>M || cut>=A),"cut bounds");
    if (cut<=M) insist(growth(L,H,cut),"suffix endpoint");
    let next=A;
    for (const [label,a,z] of segments) {
      insist(a===next && z>=a,"segment continuity"); next=z+1;
      if (label==="patch") insist(!normalized && H===L,"patch domain");
      else insist(prefix(L,H,z)===label,"prefix endpoint");
    }
    insist(A>M || next===cut,"prefix coverage");
    for (let s=L;s<=H;s++) {
      rows++;
      for (let x=s+(normalized?0:2);x<=top(s);x++) {
        cells++;
        if (x<=dense) continue;
        if (x>=cut) { insist(growth(s,s,x),"pointwise growth"); continue; }
        const segment=segments.find(t=>t[1]<=x && x<=t[2]);
        insist(segment,"pointwise coverage");
        if (segment[0]==="patch") { patches++; vertices+=patchVertices(d,p,s,x,F); }
        else insist(!!prefix(s,s,x),"pointwise prefix");
      }
    }
  }
  insist(expect===last+1,"last interval");
  return [blocks.length,rows,cells,patches,vertices];
}
function run() {
  const sums=[[0,0,0,0,0],[0,0,0,0,0]], byDegree=[];
  for (let d=4;d<=11;d++) {
    const discover=profiles(d,false), verify=profiles(d,true), groups=[0,0];
    for (let mode=0;mode<=1;mode++) {
      const norm=Boolean(mode), j0=ceilDiv(24,d);
      for (let p=norm?j0:3;p<d*j0;p++) {
        const blocks=makeCover(d,p,norm,discover);
        const counts=replay(d,p,norm,blocks,verify);
        groups[mode]+=counts[0];
        for (let i=0;i<counts.length;i++) sums[mode][i]+=counts[i];
      }
    }
    byDegree.push([d,...groups]);
  }
  const expected=[[1185,64308,2097278,140,1680],[1000,68149,1570051,0,0]];
  insist(JSON.stringify(sums)===JSON.stringify(expected),"wrong counts "+JSON.stringify(sums));
  return {columns:["intervals","rows","cells","exceptional_pairs","box_checks"],low:sums[0],normalized:sums[1],byDegree};
}

console.log(JSON.stringify(run(),null,2));
