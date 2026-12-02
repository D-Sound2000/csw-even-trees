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
function tpRanges(){
  const ranges=[];
  for(let d=3;d<=17;d++)for(let j=2;j<=Math.min(7,d-1);j++)ranges.push([d,j,"A"]);
  for(let d=3;d<=10;d++)for(let j=d;j<=20;j++)ranges.push([d,j,"B"]);
  return ranges;
}
function runTp(mode="binomial", replay=null, analyticSkip=false){
  const equalities=[],out=[],rows=[],by={A:{triples:0,rows:0},B:{triples:0,rows:0}},
    total={triples:0,rows:0,weakCells:0,strongCells:0,weakRows:0,strongRows:0,
      weakEqual:0,strongEqual:0,endpointEqual:0,logConeChecks:0,endpointOnlyLC:0,analyticallyPaid:0};
  const cache=new Map, check=(h,msg)=>{if(!h)throw Error(msg)};
  for(const [d,j,group] of tpRanges()){
    if(!cache.has(d))cache.set(d,profileFactory(d,mode));const F=cache.get(d);
    const low=Math.max(j+1,d*(j-1)), end=2*j*j-1, cut=d*j-1;
    if(end<low)continue;
    const f=Array.from({length:end+2},(_,n)=>F(j,n)),
          g=Array.from({length:end+2},(_,n)=>F(j+1,n)), pow=2n**BigInt(j);
    for(let n=low;n<=end;n++){
      check(f[n]>0n&&g[n]>0n,"support "+[d,j,n]);
      if(n>low){
        check(f[n]*f[n]>=f[n+1]*f[n-1],"f curvature "+[d,j,n]);
        check(g[n]*g[n]>=g[n+1]*g[n-1],"g curvature "+[d,j,n]);
        total.logConeChecks+=2;
      }
    }
    const stat={d,j,group,weakCells:0,strongCells:0,weakRows:0,strongRows:0};
    function interval(L,H,strong){
      const D=f[L]*g[H+1]-f[L+1]*g[H];
      return strong?pow*BigInt(L)*D-f[L]*g[H]:D;
    }
    for(const [lo,originalHi,strong] of [[low,Math.min(end,cut-1),false],[Math.max(low,cut),end,true]]){
      const hi=analyticSkip?Math.min(originalHi,j*j-(strong?1:2)):originalHi;
      if(analyticSkip)total.analyticallyPaid+=Math.max(0,originalHi-lo+1)-Math.max(0,hi-lo+1);
      if(hi<lo)continue;
      for(let L=lo;L<=hi;){
        let H=L;
        if(replay){
          let row=replay[rows.length];check(row&&row[0]===d&&row[1]===j&&row[2]===L&&
            row[4]===Number(strong)&&row[3]>=L&&row[3]<=hi,"row mismatch");
          H=row[3];
        } else while(H<hi&&interval(L,H+1,strong)>=0n)H++;
        const m=interval(L,H,strong);
        check(m>=0n,"endpoint "+[d,j,L,H,strong,m]);if(!m)total.endpointEqual++;
        for(let n=L;n<=H;n++){
          const D=f[n]*g[n+1]-g[n]*f[n+1],actual=strong?pow*BigInt(n)*D-f[n]*g[n]:D;
          check(actual>=0n,"point "+[d,j,n,strong,actual]);
          if(n>L){check(f[n]**2n>=f[n-1]*f[n+1]&&g[n]**2n>=g[n-1]*g[n+1],"local scalar LC");total.endpointOnlyLC+=2;}
          if(!actual){total[strong?"strongEqual":"weakEqual"]++;equalities.push([d,j,n,Number(strong)]);}
          stat[strong?"strongCells":"weakCells"]++;total[strong?"strongCells":"weakCells"]++;
          total.triples++;by[group].triples++;
        }
        rows.push([d,j,L,H,Number(strong)]);stat[strong?"strongRows":"weakRows"]++;
        total[strong?"strongRows":"weakRows"]++;total.rows++;by[group].rows++;L=H+1;
      }
    }
    out.push(stat);
  }
  check(total.triples+total.analyticallyPaid===35972,"coverage "+total.triples);
  if(replay)check(replay.length===rows.length,"replay extra rows");
  return {rows,by,total,equalities,columns:out};
}
function verifyMarkedTP(){
  const all=runTp("binomial"),reduced=runTp("binomial",null,true);
  if(JSON.stringify(all)!==JSON.stringify(runTp("row",all.rows)))throw Error("full independent replay");
  if(JSON.stringify(reduced)!==JSON.stringify(runTp("row",reduced.rows,true)))throw Error("residual independent replay");
  if(all.rows.length!==2125||reduced.rows.length!==1130||reduced.total.analyticallyPaid!==22726)throw Error("coverage");
  return {all,reduced};
}
