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

function checkBinary(maxN) {
 const width=maxN+2, F=profiles(2,true);
 const csw=Array.from({length:maxN+1},()=>Array(width+1).fill(0n));
 for(let n=1;n<=maxN;n++){
  csw[n][1]=BigInt(n);
  if(n===1)continue;
  const l=floorDiv(n,2),r=n-l;
  for(let k=2;k<=width;k++){
   const p=floorDiv(k,2);
   const crossing=k%2===0?csw[l][p]*csw[r][p]:
    csw[l][p]*csw[r][p+1]+csw[l][p+1]*csw[r][p];
   csw[n][k]=csw[l][k]+csw[r][k]+crossing;
  }
 }
 let positive=0,past=0,zeros=0;
 for(let n=0;n<=maxN;n++){
  insist(F(0,n)===1n&&csw[n][0]===0n,"zero-width conventions");
  zeros++;
  for(let k=1;k<=width;k++){
   insist(F(k,n)===csw[n][k],"positive-width binary bridge "+[k,n]);
   positive++;if(k>n)past++;
  }
 }
 return {maxHost:maxN,maxPositiveWidth:width,positiveWidthComparisons:positive,beyondHost:past,distinctZeroWidthConventions:zeros};
}
console.log(JSON.stringify(checkBinary(256),null,2));
