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

function verifyDegree(d) {
  const F=profiles(d,true);
  const pEnd=d*ceilDiv(24,d);
  let pairs=0, residueChecks=0, zeroSlack=0;
  for(let p=3;p<pEnd;p++) {
    const f=n=>F(p,n), g=n=>F(p+1,n);
    for(let s=p;s<24*p;s++) {
      const fs=f(s), gs=g(s), fs1=f(s+1), gs1=g(s+1);
      const top=floorDiv((d-1)*(p+1)*(s+p)-1,(d-1)*p-1);
      for(let x=s+2;x<=top;x++) {
        const fx=f(x),gx=g(x),fx1=f(x-1),gx1=g(x-1);
        const D=[fs1*fx1-fs*fx, fs1*gx1+gs1*fx1-fs*gx-gs*fx, gs1*gx1-gs*gx];
        insist(D.every(n=>n>=0n),"negative endpoint coefficient "+[d,p,s,x]);
        let gain=D;
        for(let j=0;j<d-2;j++) {
          const next=Array(gain.length+1).fill(0n);
          for(let i=0;i<gain.length;i++) {
            next[i]+=gain[i]*fs;
            next[i+1]+=gain[i]*gs;
          }
          gain=next;
        }
        pairs++;
        for(let b=0;b<d;b++) {
          const k=d*p+b;
          const cost=F(k,x)-F(k,x-1)-F(k,s+1)+F(k,s);
          insist(gain[b]>=cost,"unpaid within-child cost "+[d,p,s,x,b]);
          zeroSlack+=Number(gain[b]===cost);
          residueChecks++;
        }
      }
    }
  }
  return {d,pairs,residueChecks,zeroSlack};
}
function runLowestTransfer() {
  const result=[];
  for(let d=4;d<=11;d++)result.push(verifyDegree(d));
  const total=field=>result.reduce((s,row)=>s+row[field],0);
  insist(total("pairs")===2097278,"pair count");
  insist(total("residueChecks")===16819486,"residue count");
  insist(total("zeroSlack")===37301,"equality count");
  return result;
}
console.log(JSON.stringify(runLowestTransfer(),null,2));
