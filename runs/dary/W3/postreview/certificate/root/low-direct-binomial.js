function profileFactory(d,method="binomial"){
  const memo=new Map, cmemo=new Map;
  function choose(n,k){
    if(k<0||n<k)return 0n; k=Math.min(k,n-k); const ix=n*1000+k;
    if(cmemo.has(ix))return cmemo.get(ix);
    let z=1n; for(let j=1;j<=k;j++)z=z*BigInt(n+1-j)/BigInt(j);
    cmemo.set(ix,z);return z;
  }
  function F(k,n){
    if(k===0)return 1n;if(k===1)return BigInt(n);if(k>n)return 0n;
    if(n<=d)return choose(n,k);
    const key=n*1024+k;
    if(memo.has(key))return memo.get(key);
    const q=Math.floor(n/d),r=n%d,p=Math.floor(k/d),b=k%d,low=d-r;
    const f=F(p,q),g=F(p+1,q),h=F(p,q+1),i=F(p+1,q+1);
    let cross=0n;
    if(method==="binomial"){
      for(let j=Math.max(0,b-r);j<=Math.min(b,low);j++){
        cross+=choose(low,j)*choose(r,b-j)*f**BigInt(low-j)*g**BigInt(j)*h**BigInt(r-b+j)*i**BigInt(b-j);
      }
    } else {
      const dp=Array(b+1).fill(0n);dp[0]=1n;
      for(let s=0;s<d;s++){
        const [f0,g0]=s<low?[f,g]:[h,i];
        for(let j=b;j>=1;j--)dp[j]=f0*dp[j]+g0*dp[j-1];dp[0]*=f0;
      }
      cross=dp[b];
    }
    const value=BigInt(low)*F(k,q)+BigInt(r)*F(k,q+1)+cross;
    memo.set(key,value);return value;
  }
  return F;
}
function directLowArity(d){
  const F=profileFactory(d,"binomial"), rows=[], tails=Array(d).fill(0), 
    totals={pairs:0,residues:0,zeroD:[0,0,0],someZeroD:0,allZeroD:0,zeroWeight:0,zeroWithin:0,negativeWithin:0,equal:0,equalPositive:0};
  const make=(len,fn)=>Array.from({length:len},(_,i)=>fn(i));
  const choose=(n,k)=>{let c=1n;for(let i=1;i<=k;i++)c=c*BigInt(n+1-i)/BigInt(i);return c;};
  const C=make(d-1,i=>choose(d-2,i)),zero=0n;
  let maxX=0,maxS=0;
  for(let p=3;p<d*Math.ceil(24/d);p++){
    const far=s=>Number(((BigInt(d-1)*BigInt(p+1)*BigInt(s+p))-1n)/(BigInt(d-1)*BigInt(p)-1n));
    const last=24*p-1,mx=far(last);
    const f=make(mx+2,n=>F(p,n)),g=make(mx+2,n=>F(p+1,n));
    const W=make(d,b=>{const k=d*p+b, V=make(mx+2,n=>F(k,n));return make(mx+1,n=>V[n+1]-V[n])});
    const col={p,pairs:0,equalities:0,zeroWithin:0,zeroCross:0};
    for(let s=p;s<=last;s++){
      const f0=f[s],g0=g[s],f1=f[s+1],g1=g[s+1],max=far(s);
      const c=make(d+2,i=>(i<2||i>d)?0n:C[i-2]*f0**BigInt(d-i)*g0**BigInt(i-2));
      const Ws=make(d,b=>W[b][s]);
      for(let x=s+2;x<=max;x++){
        const a=f1*f[x-1]-f0*f[x],
          b=f1*g[x-1]+g1*f[x-1]-f0*g[x]-g0*f[x],
          h=g1*g[x-1]-g0*g[x];
        if(a<zero||b<zero||h<zero)return {d,p,s,x,issue:'negative determinant',D:[a,b,h].map(String),totals};
        if(a===zero)totals.zeroD[0]++;if(b===zero)totals.zeroD[1]++;if(h===zero)totals.zeroD[2]++;
        if(!a||!b||!h)totals.someZeroD++;if(!a&&!b&&!h)totals.allZeroD++;
        totals.pairs++;col.pairs++;
        for(let r=0;r<d;r++){
          const lhs=a*c[r+2]+b*c[r+1]+h*c[r],rhs=W[r][x-1]-Ws[r];
          if(lhs<rhs)return {d,p,s,x,r,issue:'unpaid',lhs:String(lhs),rhs:String(rhs),totals};
          totals.residues++;
          if(!lhs){totals.zeroWeight++;col.zeroCross++;}
          if(!rhs){totals.zeroWithin++;col.zeroWithin++;}
          if(rhs<0n)totals.negativeWithin++;
          if(lhs===rhs){totals.equal++;col.equalities++;if(lhs>0n)totals.equalPositive++;tails[r]++;}
        }
      }
    }
    rows.push(col);maxX=Math.max(maxX,mx);maxS=Math.max(maxS,last);
  }
  return {d,maxS,maxX,rows,totals,equalByResidue:tails};
}
function runDirectLow(){
  const results=[], total={};
  for(let d=4;d<=11;d++){
    const r=directLowArity(d);if(r.issue)throw Error(JSON.stringify(r));results.push(r);
    for(const [field,value] of Object.entries(r.totals)){
      if(Array.isArray(value)){total[field]??=Array(value.length).fill(0);value.forEach((v,i)=>total[field][i]+=v);}
      else total[field]=(total[field]??0)+value;
    }
  }
  const expected={"pairs":2097278,"residues":16819486,"zeroD":[5879,16653,11842],"someZeroD":17721,"allZeroD":0,"zeroWeight":37301,"zeroWithin":3828963,"negativeWithin":0,"equal":37301,"equalPositive":0};
  if(JSON.stringify(total)!==JSON.stringify(expected))throw Error("Coverage or equality tally changed");
  return {total,results};
}
