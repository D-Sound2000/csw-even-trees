
function leaf() { return null; }
function even(d,n) {
 if(n===1)return leaf();
 const degree=Math.min(d,n), q=Math.floor(n/degree), r=n%degree;
 return Array.from({length:degree},(_,i)=>even(d,q+Number(i>=degree-r)));
}
function tagged(tree, next={v:0}) {
 return tree===null?next.v++:tree.map(t=>tagged(t,next));
}
function shape(t) {
 return t===null?"*":"("+t.map(shape).sort().join("")+")";
}
function induce(t,selected) {
 if(typeof t==="number")return selected.has(t)?"*":null;
 const children=t.map(c=>induce(c,selected)).filter(x=>x!==null);
 return children.length===0?null:children.length===1?children[0]:"("+children.sort().join("")+")";
}
function literal(d,k,sizes) {
 const t=tagged(sizes.map(n=>even(d,n))), target=shape(even(d,k));
 let total=0,cross=0;const n=sizes.reduce((a,b)=>a+b,0);
 function walk(start,selected) {
  if(selected.size===k) {
   if(induce(t,selected)!==target)return;
   total++;
   if(t.filter(c=>induce(c,selected)!==null).length>=2)cross++;
   return;
  }
  for(let i=start;i<=n-(k-selected.size);i++){selected.add(i);walk(i+1,selected);selected.delete(i);}
 }
 walk(0,new Set());return {d,k,sizes,within:total-cross,cross,total};
}

const tests=[[3,4,[2,2,4]],[3,4,[2,3,3]],[3,4,[4,4]],[3,3,[1,1,8]],[3,3,[1,2,7]],[3,3,[3,3,4]]];
const expected=[[1,40,41],[0,45,45],[2,0,2],[20,8,28],[13,14,27],[4,36,40]];
for(const [i,row] of tests.entries()){const r=literal(...row);if(JSON.stringify([r.within,r.cross,r.total])!==JSON.stringify(expected[i]))throw Error("unexpected count");console.log(r);}
