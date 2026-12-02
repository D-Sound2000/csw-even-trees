"use strict";
function choose(n,k) {
  if (n<k) return 0n;
  let x=1n;
  for(let j=1;j<=k;j++) x=x*BigInt(n-j+1)/BigInt(j);
  return x;
}
function top(d,j,s) {
  const [D,J,S]=[d,j,s].map(BigInt);
  return Number(((D-1n)*(D*J+1n)*(S+J+2n)-1n)/((D-1n)*D*J-1n));
}
function endpoints(fixtures) {
  let seen=new Map();
  for(let record of fixtures) {
    for(let [d,j,l,h,a,method] of record.certificates) {
      if(method==="dense") continue;
      const add=(k,n)=>seen.set([d,k,n].join("."),[d,k,n]);
      if(a<=top(d,j,h)) {add(j,h);add(j,h+1);add(j+1,a);add(j+1,a+1);}
      if(method!=="outer") {add(j+1,a);add(j,l);add(j,a);add(j+1,l);}
    }
  }
  return [...seen.values()];
}
function allDeps(d,k,n) {
  if(k<=1||k>n||n<=d) return [];
  const q=Math.floor(n/d),p=Math.floor(k/d);
  return [[k,q],[k,q+1],[p,q],[p,q+1],[p+1,q],[p+1,q+1]].map(([a,b])=>[d,a,b]);
}
function groupedStep(d,k,n,values) {
  if(k===0) return 1n;
  if(k===1) return BigInt(n);
  if(k>n) return 0n;
  if(n<=d) return choose(n,k);
  const [k0,k1,l0,l1,h0,h1]=values, b=k%d, r=n%d, u=d-r;
  let total=BigInt(u)*k0+BigInt(r)*k1;
  for(let j=Math.max(0,b-r);j<=Math.min(b,u);j++) {
    total+=choose(u,j)*choose(r,b-j)*l0**BigInt(u-j)*h0**BigInt(j)*l1**BigInt(r-b+j)*h1**BigInt(b-j);
  }
  return total;
}
function trace(roots) {
  let pending=roots.slice(),closure=new Map();
  while(pending.length) {
    let c=pending.pop(), key=c.join(".");
    if(closure.has(key)) continue;
    closure.set(key,c);
    pending.push(...allDeps(...c));
  }
  let seq=[...closure.values()].sort((a,b)=>a[0]-b[0]||a[2]-b[2]||a[1]-b[1]);
  let index=new Map(), rows=[];
  for(let [d,k,n] of seq) {
    let child=allDeps(d,k,n).map(c=>{
      const id=index.get(c.join("."));
      if(id===undefined) throw Error("forward reference");
      return id;
    });
    const value=groupedStep(d,k,n,child.map(id=>BigInt(rows[id][3])));
    index.set([d,k,n].join("."),rows.length);
    rows.push([d,k,n,value.toString(),child]);
  }
  return {rows,rootIDs:roots.map(c=>index.get(c.join(".")))};
}
// Independent replay compares positional two-state polynomial coefficients and sums
// against every supplied decimal claim. It rejects missing or misdirected references.
function replay(data,roots) {
  let used=new Uint8Array(data.rows.length);
  let keys=new Set();
  function verify(i) {
    if(!Number.isSafeInteger(i)||i<0||i>=data.rows.length) throw Error("invalid row id");
    if(used[i])return;
    let [d,k,n,value,ids]=data.rows[i];const ds=allDeps(d,k,n);
    if(d<3||d>11||!Number.isSafeInteger(k)||!Number.isSafeInteger(n)||k<0||n<0||n>2000||k>100)
      throw Error("row bounds");
    if(keys.has([d,k,n].join("."))) throw Error("duplicate row");
    if(ds.length!==ids.length) throw Error("arity mismatch");
    for(let q=0;q<ds.length;q++){
      if(ids[q]>=i) throw Error("non-topological reference");
      verify(ids[q]);
      if(data.rows[ids[q]].slice(0,3).join(".")!==ds[q].join(".")) throw Error("incorrect dependency");
    }
    let trueValue;
    if(k===0) trueValue=1n;
    else if(k===1) trueValue=BigInt(n);
    else if(n<k) trueValue=0n;
    else if(n<=d) {let a=Array(k+1).fill(0n);a[0]=1n;for(let m=0;m<n;m++)for(let j=k;j>0;j--)a[j]+=a[j-1];trueValue=a[k];}
    else {
      let coeff=Array(k%d+1).fill(0n);coeff[0]=1n;
      let contained=0n;
      for(let slot=0;slot<d;slot++){
        let t=slot<(n%d)?1:0;
        let lo=BigInt(data.rows[ids[2+t]][3]), hi=BigInt(data.rows[ids[4+t]][3]);
        contained+=BigInt(data.rows[ids[t]][3]);
        for(let b=coeff.length-1;b>0;b--)coeff[b]=coeff[b]*lo+coeff[b-1]*hi;
        coeff[0]*=lo;
      }
      trueValue=contained+coeff[coeff.length-1];
    }
    if(trueValue.toString()!==value) throw Error("bad arithmetic at "+[d,k,n]);
    keys.add([d,k,n].join("."));
    used[i]=1;
  }
  if(roots.length!==data.rootIDs.length) throw Error("root count");
  for(let j=0;j<roots.length;j++) {
    const i=data.rootIDs[j];verify(i);
    if(data.rows[i].slice(0,3).join(".")!==roots[j].join("."))throw Error("root mismatch");
  }
  if(used.some(x=>!x))throw Error("junk/unreachable row");
  return true;
}


function certifyEndpoints(fixtures,trace) {
  const vals=new Map(trace.rows.map(([d,k,n,s])=>[[d,k,n].join("."),BigInt(s)]));
  const cols=Array.from({length:9},()=>new Map());
  for(const [dix,record] of fixtures.entries()){
    const d=3+dix, jmin=Math.ceil(24/d);
    let expectedJ=jmin, expectedL=jmin;
    for(const [d0,j,L,H,a,method] of record.certificates) {
      const end=d===3?13*(j+1):24*(j+1)-1;
      if(d!==d0||j!==expectedJ||L!==expectedL||H<L||H>end)throw Error("gap or overlap");
      const D=BigInt(d),J=BigInt(j),l=BigInt(L),h=BigInt(H),cut=BigInt(a);
      const xMin=Math.max(L,Math.floor((d===3?5:Math.max(d,6))*j/2));
      const xMax=Number(((D-1n)*(D*J+1n)*(h+J+2n)-1n)/((D-1n)*D*J-1n));
      if(method==="dense") {if(xMin<=xMax)throw Error("false dense block");}
      else {
        if(L<=j||xMin>xMax||a<xMin||a>xMax+1)throw Error("bad cutoff");
        const F=(k,n)=>{let v=vals.get([d,k,n].join("."));if(v===undefined)throw Error("missing score");return v;};
        if(a<=xMax){
          const left=1000000n*(D-1n)*D*l*F(j,H+1)*F(j+1,a);
          const right=1000001n*((D-1n)*D*l+1n)*F(j,H)*F(j+1,a+1);
          if(left<right)throw Error("bad growth");
        }
        if(method==="outer") {if(a!==xMin)throw Error("outer hole");}
        else {
          if(a===xMin)throw Error("redundant residual branch");
          let den=1000000n*F(j,a)*F(j+1,L),num=1000001n*F(j+1,a)*F(j,L);
          if(den<=0n)throw Error("zero residual denominator");
          if(method==="nonloss") {if(num>2n*den||a>d*j)throw Error("bad within corner");}
          else if(method==="credit") {
            const t=BigInt(d===3?2:1)+(D-1n)*(D*l-2n*cut),q=h+1n;
            if(D*l<2n*cut||2n*den<=num)throw Error("bad amplification premises");
            const poly6=6n*q**3n+6n*t*J*q**2n+3n*t*(t-1n)*J**2n*q+t*(t-1n)*(t-2n)*J**3n;
            if(poly6*(2n*den-num)<24n*den*q**3n)throw Error("bad amplification");
          }else throw Error("invalid tag");
        }
      }
      if(H===end){expectedJ++;expectedL=expectedJ;}else expectedL=H+1;
    }
    if(expectedJ!==d*jmin||expectedL!==expectedJ)throw Error("incomplete block set");
  }
  return true;
}


const base=`import Dary.Profile

namespace Dary.Sparse
open Profile

/-- Every recursive profile row needs only the two contained values and the
four adjacent-width values on the two smaller children. -/
theorem step (d k n : Nat) (hd : 2 ≤ d) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : d < n)
    {k0 k1 l0 l1 h0 h1 v : Nat}
    (ck0 : evenCount d hd k (n/d) = k0)
    (ck1 : evenCount d hd k (n/d+1) = k1)
    (cl0 : evenCount d hd (k/d) (n/d) = l0)
    (cl1 : evenCount d hd (k/d) (n/d+1) = l1)
    (ch0 : evenCount d hd (k/d+1) (n/d) = h0)
    (ch1 : evenCount d hd (k/d+1) (n/d+1) = h1)
    (arithmetic : (d-n%d)*k0 + (n%d)*k1 +
      marks (List.replicate (d-n%d) (l0,h0) ++ List.replicate (n%d) (l1,h1)) (k%d) = v) :
    evenCount d hd k n = v := by
  calc
    _ = _ := evenCount_rec d hd hk hkn hn
    _ = v := by simpa only [balancedStep, ck0, ck1, cl0, cl1, ch0, ch1] using arithmetic

theorem small (d k n : Nat) (hd : 2 ≤ d) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ d) :
    evenCount d hd k n = n.choose k := by
  rw [evenCount]
  simp [show k ≠ 0 by omega, show k ≠ 1 by omega, Nat.not_lt.mpr hkn, hn]

end Dary.Sparse
`;
function produce(trace,fixtures) {
  const files={"Dary/SparseBase.lean":base};
  const valName=(d,k,n)=>"v_"+[d,k,n].join("_");
  const valTerm=(d,k,n)=>"(evenCount "+d+" (by decide) "+k+" "+n+")";
  const rowName=r=>valName(r[0],r[1],r[2]);
  for(const record of fixtures){
    const d=record.d,pre="import Dary.SparseBase\n\nnamespace Dary.Sparse\nopen Profile\n\n";
    let rows=pre,checks="import Dary.SparseValues"+d+"\n\nnamespace Dary.Sparse\nopen Profile\n\n";
    for(const r of trace.rows){
      if(r[0]!==d)continue;
      let [_,k,n,S,ids]=r;
      let proof;
      if(k===0)proof="evenCount_empty "+d+" (by decide) "+n;
      else if(k===1)proof="evenCount_one "+d+" (by decide) "+n;
      else if(n<k)proof="evenCount_past "+d+" (by decide) (by decide)";
      else if(n<=d)proof="(small "+d+" "+k+" "+n+" (by decide) (by decide) (by decide) (by decide)).trans (by decide)";
      else proof="step "+d+" "+k+" "+n+" (by decide) (by decide) (by decide) (by decide)\n    "+
        ids.map(i=>rowName(trace.rows[i])).join(" ")+" (by decide)";
      rows+="theorem "+rowName(r)+" : "+valTerm(d,k,n)+" = "+S+" :=\n  "+proof+"\n\n";
    }
    for(const [_,j,L,H,a,method] of record.certificates){
      if(method==="dense")continue;
      const D=BigInt(d),J=BigInt(j),h=BigInt(H),l=BigInt(L),c=BigInt(a), y=(D-1n)*D*l;
      const xMax=Number(((D-1n)*(D*J+1n)*(h+J+2n)-1n)/((D-1n)*D*J-1n));
      const name="e_"+[d,j,L,H].join("_");
      const terms=new Set();
      function v(k,n){terms.add(valName(d,k,n));return valTerm(d,k,n);}
      function fact(suffix,goal){checks+="theorem "+name+suffix+" :\n    "+goal+" := by\n  simp only ["+
        [...terms].join(", ")+"] <;> decide\n\n";terms.clear();}
      if(a<=xMax)fact("_growth","1000001 * "+(y+1n)+" * "+v(j,H)+" * "+v(j+1,a+1)+" ≤\n      1000000 * "+y+" * "+v(j,H+1)+" * "+v(j+1,a));
      if(method==="outer")continue;
      const den="(1000000 * "+v(j,a)+" * "+v(j+1,L)+")";
      const num="(1000001 * "+v(j+1,a)+" * "+v(j,L)+")";
      if(method==="nonloss")fact("_residual","0 < "+den+" ∧ "+num+" ≤ 2 * "+den);
      else {
        const T=(d===3?2n:1n)+(D-1n)*(D*l-2n*c), q=h+1n;
        const poly="(6 * "+q+"^3 + 6 * "+T+" * "+j+" * "+q+"^2 + 3 * "+T+" * "+(T-1n)+" * "+j+"^2 * "+q+" + "+T+" * "+(T-1n)+" * "+(T>1n?T-2n:0n)+" * "+j+"^3)";
        fact("_residual",num+" < 2 * "+den+" ∧\n      24 * "+den+" * "+q+"^3 ≤\n      "+poly+" * (2 * "+den+" - "+num+")");
      }
    }
    files["Dary/SparseValues"+d+".lean"]=rows+"end Dary.Sparse\n";
    files["Dary/SparseEndpoints"+d+".lean"]=checks+"end Dary.Sparse\n";
  }
  return files;
}

function auditLeanEndpoints(files,rows) {
  let vals=new Map(rows.map(([d,k,n,v])=>[[d,k,n].join("."),v]));
  let tests=0;
  for(const [file,body] of Object.entries(files)) {
    if(!file.includes("Endpoints"))continue;
    const claims=body.matchAll(/^theorem (e_\S+) :\n([\s\S]*?) := by\n/gm);
    for(const [,name,raw] of claims) {
      const goal=raw.replace(/\(evenCount (\d+) \(by decide\) (\d+) (\d+)\)/g,(_,d,k,n)=>{
        let x=vals.get([d,k,n].join("."));if(x===undefined)throw Error("unknown value in "+name);return x;
      });
      let tokens=goal.match(/[0-9]+|[()^*+\-<≤∧]/g)||[],i=0;
      if(tokens.join("")!==goal.replace(/\s/g,""))throw Error("unrecognized Lean arithmetic at "+name);
      function atom(){let a=tokens[i++];if(a==="("){let x=add();if(tokens[i++]!==")")throw Error("unclosed paren");return x;}if(!/^\d+$/.test(a))throw Error("bad atom");return BigInt(a);}
      function pow(){let x=atom();if(tokens[i]==="^"){i++;let y=pow();return x**y;}return x;}
      function prod(){let x=pow();while(tokens[i]==="*"){i++;x*=pow();}return x;}
      function add(){let x=prod();while(tokens[i]==="+"||tokens[i]==="-"){let op=tokens[i++],y=prod();x=op==="+"?x+y:(x>=y?x-y:0n);}return x;}
      function cmp(){let x=add(),op=tokens[i++],y=add();if(op==="≤")return x<=y;if(op==="<")return x<y;throw Error("not a comparison");}
      let ok=cmp();while(tokens[i]==="∧"){i++;let c=cmp();ok=ok&&c;}
      if(!ok||i!==tokens.length)throw Error("unproved generated endpoint arithmetic at "+name);
      tests++;
    }
  }
  return tests;
}
function run(fixtures) {
  const roots=endpoints(fixtures), proof=trace(roots);
  replay(proof,roots);
  certifyEndpoints(fixtures,proof);
  const files=produce(proof,fixtures);
  const signs=auditLeanEndpoints(files,proof.rows);
  return {roots,proof,files,stats:{
    endpointValues:roots.length,closureRows:proof.rows.length,
    recursiveRows:proof.rows.filter(r=>r[4].length>0).length,
    traceBytes:JSON.stringify(proof).length,modules:Object.keys(files).length,
    valueTheorems:proof.rows.length,endpointTheorems:signs,
    maxHost:Math.max(...proof.rows.map(r=>r[2])),maxDigits:Math.max(...proof.rows.map(r=>r[3].length))
  }};
}
module.exports={run,trace,replay,certifyEndpoints,produce,auditLeanEndpoints};
if(require.main===module) {
  const fs=require("node:fs"), path=require("node:path");
  if(process.argv.length<3)throw Error("Run: node sparse-profile.cjs fixtures.json [new-output-directory]");
  const fixtures=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  const {proof,files,stats}=run(fixtures);
  if(process.argv[3]) {
    const dir=process.argv[3];
    fs.mkdirSync(dir);
    fs.mkdirSync(path.join(dir,"Dary"));
    fs.writeFileSync(path.join(dir,"sparse-profile-trace.json"),JSON.stringify(proof),{flag:"wx"});
    for(const [name,body] of Object.entries(files))fs.writeFileSync(path.join(dir,name),body,{flag:"wx"});
  }
  console.log(JSON.stringify(stats));
}
