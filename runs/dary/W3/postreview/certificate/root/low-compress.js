function compressed(){
  const patches=[], certs=[], stats={}, wfail=[];
  for(let d=4;d<=11;d++){
    const F=profileFactory(d);
    for(let p=3;p<d*Math.ceil(24/d);p++){
      const {f,g,far,dense,growth,signed}=setup(d,p,F);
      let end=24*p-1, parent={groups:0,rows:0,patches:0,sumS:end-p+1,maxWidth:0,byTag:{}};
      stats[[d,p]]=parent;
      for(let z=p;z<=far(end);z++){
        if(f(z)*f(z)<f(z-1)*f(z+1)||g(z)*g(z)<g(z-1)*g(z+1))wfail.push([d,p,z]);
      }
      function growthStart(L,H,A,M){
        let a=A,b=M+1;
        while(a<b){const t=(a+b)>>1;if(growth(L,H,t))b=t;else a=t+1;}
        return a;
      }
      function inspect(L,H){
        const A=Math.max(L+2,dense+1),M=far(H);
        if(A>M)return {L,H,A,M,T:M+1,tag:'dense'};
        const T=growthStart(L,H,A,M);
        if(T===A)return {L,H,A,M,T,tag:'growth'};
        const tag=signed(L,T-1);
        return tag?{L,H,A,M,T,tag}:null;
      }
      function emit(item,parts){
        let {L,H,A,M,T,tag}=item;
        certs.push([d,p,L,H,A,M,T,tag,parts??null]);
        parent.groups++;parent.maxWidth=Math.max(parent.maxWidth,H-L+1);
        if(tag==='patched'){parent.rows+=parts.length+(T<=M?1:0);parent.patches+=parts.filter(x=>x[0]==='patch').reduce((a,r)=>a+r[2]-r[1]+1,0);}
        else parent.rows+=(A<=M&&T>A?1:0)+(T<=M?1:0);
        parent.byTag[tag]=(parent.byTag[tag]||0)+1;
      }
      for(let L=p;L<=end;){
        let top=inspect(L,L);
        if(!top){
          const H=L,A=Math.max(L+2,dense+1),M=far(H),T=growthStart(L,H,A,M);
          const parts=[];
          for(let x=A;x<T;x++){
            const tag=signed(L,x)||'patch';
            if(tag==='patch')patches.push([d,p,L,x]);
            let last=parts.at(-1);
            if(last&&last[0]===tag)last[2]=x;else parts.push([tag,x,x]);
          }
          emit({L,H,A,M,T,tag:'patched'},parts);L++;continue;
        }
        let a=L,b=end+1;
        while(b-a>1){const t=(a+b)>>1,res=inspect(L,t);if(res){a=t;top=res;}else b=t;}
        emit(top);L=top.H+1;
      }
    }
  }
  return {patches,certs,stats,wfail};
}
