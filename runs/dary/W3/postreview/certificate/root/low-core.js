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
function setup(d,p,F){
  const f=n=>F(p,n),g=n=>F(p+1,n),u=Math.floor(d/2),v=d-1-u,
        far=s=>Math.floor(((d-1)*(p+1)*(s+p)-1)/((d-1)*p-1)),
        dense=Math.min(d*p-1,Math.ceil(Math.max(d,6)*(p+1)/2));
  function growth(L,H,x){
    const y=BigInt((d-1)*L);
    return y*f(H+1)*g(x-1)>=(y+1n)*f(H)*g(x);
  }
  function signed(L,B){
    if(B<L+2)return "vacuous";
    if(g(L)===0n)return null;
    const den=BigInt(v)*g(L)*f(B);
    const num=den-BigInt(u)*(g(B)*f(L)-g(L)*f(B));
    if(num<0n)return null;
    const ceil=Math.ceil(B/d);
    if(B<d*p ||f(ceil)===0n)return "free";
    return num*f(L)**BigInt(d-2)*g(L)>=den*f(ceil)**BigInt(d-2)*g(B-2)?"paid":null;
  }
  return {f,g,far,dense,growth,signed};
}
function scanSingletons(){
  const durations=[], patches=[];
  let cases=0,denseCases=0,phys=0,signCases=0,growCases=0;
  for(let d=4;d<=11;d++){
    const F=profileFactory(d);const start=Date.now();
    for(let p=3;p<d*Math.ceil(24/d);p++){
      const {far,dense,growth,signed}=setup(d,p,F);
      for(let s=p;s<24*p;s++){
        for(let x=s+2;x<=far(s);x++){
          cases++;if(x<=dense){denseCases++;continue;}
          if(growth(s,s,x)){growCases++; continue;}
          if(signed(s,x)){signCases++; continue;}
          patches.push([d,p,s,x]);
        }
      }
    }
    durations.push([d,Date.now()-start]);
  }
  return {cases,denseCases,signCases,growCases,patches,durations};
}
