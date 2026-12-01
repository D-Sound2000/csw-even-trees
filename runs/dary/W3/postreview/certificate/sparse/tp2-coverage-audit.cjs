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

function auditCoverFiles(files,F) {
 const rows=new Map(), columns=new Map(), degrees=new Map(), totals={points:0,columns:0,degrees:0,roots:0};
 function verifyExpression(expr, refs, expectFamily, lo, hi) {
  const t=expr.match(/[A-Za-z0-9_]+|[()]/g)||[]; let i=0;
  function tree() {
   const w=t[i++];
   if(w==="one") {
    const name=t[i++],r=refs.get(name);if(!r||r[0]!==expectFamily)throw Error("wrong range leaf "+name);return [r[1],r[1]+1];
   }
   if(w!=="combine"||t[i++]!=="(")throw Error("unrecognized range node");
   const l=tree();if(t[i++]!==")"||t[i++]!=="(")throw Error("range delimiters");
   const r=tree();if(t[i++]!==")"||l[1]!==r[0])throw Error("range gap or overlap");
   return [l[0],r[1]];
  }
  const r=tree();if(i!==t.length||r[0]!==lo||r[1]!==hi)throw Error("bad range bounds "+[expectFamily,lo,hi,r]);
 }
 for(let d=3;d<=10;d++){
  const body=files["Dary/SparseTPDegree"+d+".lean"];
  const pointRE=/^theorem (point_(\d+)_(\d+)_(\d+)) : predicate (\d+) (\d+) (\d+) := by\n  simp only \[predicate, dif_pos \(by decide : 2 ≤ (\d+)\), ([^\]]+)\] <;> decide$/gm;
  for(const m of body.matchAll(pointRE)) {
   const [D,j,n]=[m[2],m[3],m[4]].map(Number);if(D!==d||m[5]!==m[2]||m[6]!==m[3]||m[7]!==m[4]||m[8]!==m[2])throw Error("mislabelled TP2 source row");
   const expect=[[D,j,n],[D,j,n+1],[D,j+1,n],[D,j+1,n+1]].map(k=>"v_"+k.join("_")).join(", ");
   if(m[9]!==expect||rows.has(m[1]))throw Error("wrong profile arguments "+m[1]);
   const value=F(d), a=value(j,n),b=value(j+1,n),ap=value(j,n+1),bp=value(j+1,n+1),delta=a*bp-b*ap;
   if(delta<0n || (n>=d*j-1 && 2n**BigInt(j)*BigInt(n)*delta<a*b))throw Error("wrong signed integer TP2 row");
   rows.set(m[1],[D+"_"+j,n]);totals.points++;
  }
  for(const m of body.matchAll(/^theorem (col_(\d+)_(\d+)) : column (\d+) (\d+) := by\n  exact ([^\n]+)$/gm)){
   const j=+m[3];if(+m[2]!==d||m[2]!==m[4]||m[3]!==m[5])throw Error("column labels");
   verifyExpression(m[6],rows,d+"_"+j,Math.max(j+1,d*(j-1)),j*j);
   columns.set(m[1],[d,j]);totals.columns++;
  }
  const dm=body.match(/^theorem (deg_(\d+)) : degree (\d+) := by\n  exact ([^\n]+)$/m);
  if(!dm||+dm[2]!==d||dm[2]!==dm[3])throw Error("degree label");
  verifyExpression(dm[4],columns,d,d,21);degrees.set(dm[1],["all",d]);totals.degrees++;
 }
 const tip=files["Dary/SparseTP.lean"].match(/^theorem residualDegrees : On degree 3 11 := by\n  exact ([^\n]+)$/m);
 if(!tip)throw Error("aggregate");verifyExpression(tip[1],degrees,"all",3,11);totals.roots++;
 if(totals.points!==13246||totals.columns!==116||totals.degrees!==8||totals.roots!==1)throw Error("counts");
 return totals;
}

module.exports={auditCoverFiles};
if(require.main===module) {
 const fs=require("node:fs");
 const {addTp2}=require("./tp2-sparse.cjs");
 const sparse=require("./sparse-profile.cjs");
 const fixtures=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 const {files}=addTp2(sparse,fixtures);
 const profilesByDegree=new Map();
 const F=(d)=>{if(!profilesByDegree.has(d))profilesByDegree.set(d,profiles(d,true));return profilesByDegree.get(d);};
 const audit=auditCoverFiles(files,F);
 const name="Dary/SparseTPDegree3.lean", original=files[name];
 const rejected=[];
 for(const [label,a,b] of [
  ["misdirected profile","v_3_3_6, v_3_3_7","v_3_3_6, v_3_3_8"],
  ["row omission","one point_3_3_6","one point_3_3_7"],
  ["column omission","one col_3_3","one col_3_4"]]){
  if(!original.includes(a))throw Error("mutation failed to match");
  files[name]=original.replace(a,b);
  let rejection=null;
  try{auditCoverFiles(files,F);}catch(e){rejection=e.message;}
  if(!rejection)throw Error("accepted a damaged proof tree");
  rejected.push({label,rejection});
 }
 console.log(JSON.stringify({audit,rejected},null,2));
}
