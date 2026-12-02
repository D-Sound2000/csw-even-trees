"use strict";
const BASE="import Dary.SparseBase\n\nnamespace Dary.SparseTP\nopen Dary.Profile\n\ndef On (P : Nat → Prop) (lo hi : Nat) : Prop :=\n  ∀ n, lo ≤ n → n < hi → P n\n\ntheorem one {P : Nat → Prop} {a : Nat} (h : P a) : On P a (a+1) := by\n  intro n hl hh\n  have hn : n = a := by omega\n  exact hn.symm ▸ h\n\ntheorem combine {P : Nat → Prop} {a m b : Nat} (l : On P a m) (r : On P m b) :\n    On P a b := by\n  intro n hl hh\n  by_cases hm : n < m\n  · exact l n hl hm\n  · exact r n (by omega) hh\n\n/-- Natural-number additive form of the signed determinant.\nThe weak branch keeps both cross-products and the strong branch clears its threshold. -/\ndef predicate (d j n : Nat) : Prop :=\n  if hd : 2 ≤ d then\n    let f := evenCount d hd j n\n    let f' := evenCount d hd j (n+1)\n    let g := evenCount d hd (j+1) n\n    let g' := evenCount d hd (j+1) (n+1)\n    if n < d*j-1 then g*f' ≤ f*g'\n    else f*g + 2^j*n*(g*f') ≤ 2^j*n*(f*g')\n  else False\n\ndef column (d j : Nat) : Prop :=\n  On (predicate d j) (max (j+1) (d*(j-1))) (j*j)\n\ndef degree (d : Nat) : Prop := On (column d) d 21\n\nend Dary.SparseTP\n";

function eligible(d,j,n) {
 return 3<=d && d<=10 && d<=j && j<=20 && Math.max(j+1,d*(j-1))<=n && n<j*j;
}
function balancedCover(names) {
 if(!names.length)throw Error("empty range in certificate");
 if(names.length===1)return "one "+names[0];
 const mid=Math.floor(names.length/2);
 return "combine ("+balancedCover(names.slice(0,mid))+") ("+balancedCover(names.slice(mid))+")";
}
function addTp2(sparse,fixtures) {
 const normalized=sparse.run(fixtures), requested=new Map(normalized.roots.map(c=>[c.join("."),c]));
 const triples=[];
 for(let d=3;d<=10;d++)for(let j=d;j<=20;j++)
  for(let n=Math.max(j+1,d*(j-1));n<j*j;n++){
   if(!eligible(d,j,n))throw Error("range");
   triples.push([d,j,n]);
   for(const a of [j,j+1])for(const b of [n,n+1])requested.set([d,a,b].join("."),[d,a,b]);
  }
 const roots=[...requested.values()], witness=sparse.trace(roots);
 sparse.replay(witness,roots);
 sparse.certifyEndpoints(fixtures,witness);
 const files=sparse.produce(witness,fixtures), val=new Map(witness.rows.map(([d,j,n,v])=>[[d,j,n].join("."),BigInt(v)]));
 const normalizedArithmetic=sparse.auditLeanEndpoints(files,witness.rows);
 const key=(d,j,n)=>"v_"+[d,j,n].join("_");
 const degrees=[],receipt={cells:0,weak:0,strong:0,columns:0,combinedRoots:roots.length,combinedValues:witness.rows.length,normalizedArithmetic};
 files["Dary/SparseTPBase.lean"]=BASE;
 for(let d=3;d<=10;d++){
  const columns=[], head=["import Dary.SparseValues"+d,"import Dary.SparseTPBase","","namespace Dary.SparseTP","open Dary.Sparse"];
  for(let j=d;j<=20;j++){
   const points=[], lo=Math.max(j+1,d*(j-1)), hi=j*j;
   for(let n=lo;n<hi;n++) {
    const get=(a,b)=>val.get([d,a,b].join("."));
    const f=get(j,n),g=get(j+1,n),fp=get(j,n+1),gp=get(j+1,n+1), factor=2n**BigInt(j)*BigInt(n);
    const weak=n<d*j-1;
    if(!(weak?g*fp<=f*gp:f*g+factor*(g*fp)<=factor*(f*gp)))throw Error("false predicate "+[d,j,n]);
    const name="point_"+[d,j,n].join("_"), terms=[key(d,j,n),key(d,j,n+1),key(d,j+1,n),key(d,j+1,n+1)];
    head.push("theorem "+name+" : predicate "+d+" "+j+" "+n+" := by",
      "  simp only [predicate, dif_pos (by decide : 2 ≤ "+d+"), "+terms.join(", ")+"] <;> decide","");
    points.push(name);receipt[weak?"weak":"strong"]++;receipt.cells++;
   }
   const name="col_"+d+"_"+j;
   head.push("theorem "+name+" : column "+d+" "+j+" := by","  exact "+balancedCover(points),"");
   columns.push(name);receipt.columns++;
  }
  const name="deg_"+d;
  head.push("theorem "+name+" : degree "+d+" := by","  exact "+balancedCover(columns),"","end Dary.SparseTP","");
  files["Dary/SparseTPDegree"+d+".lean"]=head.join("\n");degrees.push(name);
 }
 let aggregate=degrees.map((v,i)=>"import Dary.SparseTPDegree"+(i+3));
 aggregate.push("","namespace Dary.SparseTP","theorem residualDegrees : On degree 3 11 := by",
   "  exact "+balancedCover(degrees),"",
   "theorem residual {d j n : Nat} (hd : 3 ≤ d) (hd' : d ≤ 10) (hj : d ≤ j) (hj' : j ≤ 20)",
   "    (hn : max (j+1) (d*(j-1)) ≤ n) (hn' : n < j*j) : predicate d j n :=",
   "  residualDegrees d hd (by omega) j hj (by omega) n hn hn'","","end Dary.SparseTP","");
 files["Dary/SparseTP.lean"]=aggregate.join("\n");
 if(receipt.cells!==13246 || receipt.weak!==596 || receipt.strong!==12650)throw Error("residual counts");
 receipt.modules=Object.keys(files).length;
 receipt.traceBytes=JSON.stringify(witness).length;
 return {witness,files,receipt};
}
module.exports={addTp2,eligible};
if(require.main===module) {
 const fs=require("node:fs"),path=require("node:path"),sparse=require("./sparse-profile.cjs");
 const fixtures=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 const {witness,files,receipt}=addTp2(sparse,fixtures);
 if(process.argv[3]) {
  const dir=process.argv[3];fs.mkdirSync(dir);fs.mkdirSync(path.join(dir,"Dary"));
  for(const [name,content] of Object.entries(files))fs.writeFileSync(path.join(dir,name),content,{flag:"wx"});
  fs.writeFileSync(path.join(dir,"combined-trace.json"),JSON.stringify(witness),{flag:"wx"});
 }
 console.log(JSON.stringify(receipt,null,2));
}
