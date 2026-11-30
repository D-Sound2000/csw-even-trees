"use strict";
const I = BigInt;
const E_num = 1000001n, E_den = 1000000n;
function choose(n,k) {
  if(n<k) return 0n;
  let c=1n;
  for(let i=1;i<=k;i++) c=c*I(n-i+1)/I(i);
  return c;
}
function rootTable(d,kmax,nmax) {
  let a=Array.from({length:nmax+1},()=>Array(kmax+1));
  for(let n=0;n<=nmax;n++) {
    for(let k=0;k<=kmax;k++) {
      if(k===0) {a[n][k]=1n;continue;}
      if(k===1) {a[n][k]=I(n);continue;}
      if(n<k) {a[n][k]=0n;continue;}
      if(n<=d) {a[n][k]=choose(n,k);continue;}
      let h=Math.floor(n/d), rem=n%d, p=Math.floor(k/d), b=k%d;
      let poly=Array(b+1).fill(0n); poly[0]=1n;
      let inside=0n;
      for(let i=0;i<d;i++) {
        let m=h+(i<rem?1:0);
        inside+=a[m][k];
        for(let j=b;j>0;j--) poly[j]=poly[j]*a[m][p]+poly[j-1]*a[m][p+1];
        poly[0]*=a[m][p];
      }
      a[n][k]=inside+poly[b];
    }
  }
  return a;
}
function top(d,J,S) {
  return Number((I(d-1)*I(d*J+1)*I(S+J+2)-1n)/(I(d-1)*I(d)*I(J)-1n));
}
function checkDegree(d) {
  const jr=Math.ceil(24/d), jm=d*jr-1, Hmax=24*(jm+1)-1;
  const A=rootTable(d,jm+1,top(d,jm,Hmax)+3);
  let intervals=0,allCells=0,rows=0,totalTrials=0, reasons={dense:0,outer:0,nonloss:0,credit:0};
  let certificates=[], countsByJ=[], perCell={dense:0,outer:0,nonloss:0,credit:0};
  for(let J=jr;J<=jm;J++) {
    const dense=Math.floor(Math.max(d,6)*J/2);
    const end=24*(J+1)-1;
    const f=n=>A[n][J], g=n=>A[n][J+1];
    const stop=top(d,J,end)+1;
    // Establish exact monotonicity of all quantities used to endorse an interval.
    for(let n=J+1;n+2<=stop+1;n++) {
      if(g(n+1)*g(n+1)<g(n)*g(n+2)) throw Error("g-ratio increased at "+[d,J,n]);
      if(f(n+1)*f(n+1)<f(n)*f(n+2)) throw Error("f-ratio increased at "+[d,J,n]);
      if(g(n+1)*f(n)<g(n)*f(n+1)) throw Error("w decreased at "+[d,J,n]);
    }
    const credit=(gap,den,t,S)=>{
      if(gap<=0n||t<1) return false;
      const q=I(S+1), z=I(J), q2=q*q, q3=q2*q;
      const poly=q3+I(t)*z*q2+choose(t,2)*z*z*q+choose(t,3)*z*z*z;
      return poly*gap >= 4n*den*q3;
    };
    function trial(L,H) {
      totalTrials++;
      let first=Math.max(L,dense), last=top(d,J,H);
      if(first>last) return {H, a:first,type:"dense"};
      if(L<=J) return null;
      let y=I((d-1)*d*L);
      const l=E_den*y*f(H+1), r=E_num*(y+1n)*f(H);
      // The audited log concavity of g makes this lower bound monotone in x.
      let lo=first,hi=last+1;
      while(lo<hi) {
        const mid=Math.floor((lo+hi)/2);
        if(l*g(mid)>=r*g(mid+1)) hi=mid; else lo=mid+1;
      }
      const a=lo;
      if(a===first) return {H,a,type:"outer"};
      const den=E_den*f(a)*g(L), num=E_num*g(a)*f(L), gap=2n*den-num;
      if(gap>=0n&&a<=d*J) return {H,a,type:"nonloss"};
      if(d*L>=2*a&&credit(gap,den,1+(d-1)*(d*L-2*a),H)) return {H,a,type:"credit"};
      return null;
    }
    let before=intervals;
    for(let L=J; L<=end;) {
      // Iterate from the endpoint backwards to the maximal passing interval.
      // This permits nonmonotonicity in H without assuming a prefix of valid H.
      let cert=null;
      for(let H=end;H>=L;H--) {cert=trial(L,H);if(cert)break;}
      if(!cert) throw Error("uncovered row "+[d,J,L]);
      intervals++;reasons[cert.type]++;
      certificates.push([d,J,L,cert.H,cert.a,cert.type]);
      for(let S=L;S<=cert.H;S++) {
        rows++;
        const Y=I((d-1)*d*S);
        for(let X=S;X<=top(d,J,S);X++) {
          allCells++;
          if(X<dense){perCell.dense++;continue;}
          if(X>=cert.a){
            if(E_den*Y*f(S+1)*g(X)<E_num*(Y+1n)*f(S)*g(X+1)) throw Error("false outer at "+[d,J,L,cert.H,S,X]);
            perCell.outer++;continue;
          }
          const den=E_den*f(X+1)*g(S),num=E_num*g(X+1)*f(S),gap=2n*den-num;
          if(cert.type==="nonloss"){
            if(gap<0n||X+1>d*J) throw Error("false nonloss at "+[d,J,L,cert.H,S,X]);
            perCell.nonloss++;continue;
          }
          if(cert.type!=="credit"||d*S<2*(X+1)||!credit(gap,den,1+(d-1)*(d*S-2*(X+1)),S))
            throw Error("false credit at "+[d,J,L,cert.H,S,X]);
          perCell.credit++;
        }
      }
      L=cert.H+1;
    }
    countsByJ.push([J,intervals-before]);
  }
  return {d,intervals,allCells,rows,totalTrials,reasons,perCell,countsByJ,certificates};
}
return checkDegree;