function verifyCompressed(certificates,referencePatches){
  const allPatch=[],byArity={},tot={cells:0,dense:0,signed:0,growth:0,patch:0,groups:0,endpointRows:0};
  let ci=0;
  for(let d=4;d<=11;d++){
    const F=profileFactory(d,"row");const rec={groups:0,rows:0,patch:0,cells:0};byArity[d]=rec;
    for(let p=3;p<d*Math.ceil(24/d);p++){
      const {f,g,far,dense,growth,signed}=setup(d,p,F),end=24*p-1;
      for(let i=p;i<=far(end);i++){
        if(f(i)*f(i)<f(i-1)*f(i+1)||g(i)*g(i)<g(i-1)*g(i+1)||
           f(i+1)<f(i)||g(i+1)<g(i)||g(i+1)*f(i)<g(i)*f(i+1))throw Error("envelope monotonicity "+[d,p,i]);
      }
      for(let low=p;low<=end;){
        const [dd,pp,L,H,A,M,T,tag,parts]=certificates[ci++];
        if(dd!==d||pp!==p||L!==low||H>end||L>H||A!==Math.max(L+2,dense+1)||M!==far(H)||
           T> M+1 || (A<=M&&T<A))throw Error("row shape "+[dd,pp,L,H,A,M,T]);
        const segments=parts??(A<T&&A<=M?[[tag,A,T-1]]:[]);
        let next=A;
        for(const [kind,X,Y] of segments){
          if(X!==next||Y<X)throw Error("segment hole");next=Y+1;
          if(kind==="patch"){if(L!==H)throw Error("non-singleton patch");}
          else if(signed(L,Y)!==kind)throw Error("failed segment endpoint "+[d,p,L,H,X,Y,kind]);
        }
        if(A<=M&&next!==T)throw Error("segment coverage");
        if(T<=M&&!growth(L,H,T))throw Error("growth endpoint");
        rec.groups++;tot.groups++;const count=segments.length+(T<=M?1:0);rec.rows+=count;tot.endpointRows+=count;
        for(let s=L;s<=H;s++)for(let x=s+2;x<=far(s);x++){
          rec.cells++;tot.cells++;
          if(x<=dense){tot.dense++;continue;}
          if(x>=T){if(!growth(s,s,x))throw Error("bad growth "+[d,p,s,x]);tot.growth++;continue;}
          const seg=segments.find(z=>z[1]<=x&&x<=z[2]);if(!seg)throw Error("uncovered");
          if(seg[0]==="patch"){
            if(signed(s,x)||growth(s,s,x))throw Error("spurious patch");allPatch.push([d,p,s,x]);rec.patch++;tot.patch++;
          }else{if(!signed(s,x))throw Error("bad signed "+[d,p,s,x,L,H]);tot.signed++;}
        }
        low=H+1;
      }
    }
  }
  if(ci!==certificates.length||JSON.stringify(allPatch)!==JSON.stringify(referencePatches))throw Error("patch mismatch");
  return {tot,byArity};
}
