"use strict";
function moduleName(file) { return file.slice(0,-5).split("/").join("."); }
function splitModules(files,maximum=256) {
  if(!Number.isSafeInteger(maximum)||maximum<1)throw Error("invalid chunk size");
  const out={}, originals=new Map(),shards=[];
  for(const [file,source] of Object.entries(files)){
    const mod=moduleName(file);
    if(!/Dary\.Sparse(?:Values|Endpoints|TPDegree)\d+$/.test(mod)){out[file]=source;continue;}
    const matches=[...source.matchAll(/^theorem (\w+)\b/gm)];
    if(matches.length<=maximum){out[file]=source;continue;}
    const last=source.lastIndexOf("\nend "),pre=source.slice(0,matches[0].index),ending=source.slice(last);
    if(last<=matches[matches.length-1].index)throw Error("bad namespace closure");
    const importLines=pre.match(/^import [^\n]+\n/gm)||[];
    const namespace=pre.replace(/^import [^\n]+\n/gm,"").trimStart();
    let previous="";
    for(let i=0;i<matches.length;i+=maximum){
      const next=Math.min(i+maximum,matches.length);
      const stem=mod+"Part"+String(i/maximum+1).padStart(3,"0"),path=stem.split(".").join("/")+".lean";
      const declarations=source.slice(matches[i].index,next<matches.length?matches[next].index:last);
      const imports=previous?"import "+previous+"\n\n":importLines.join("")+"\n";
      out[path]=imports+namespace+declarations+ending;
      originals.set(path,[file,matches[i][1],matches[next-1][1]]);
      shards.push([path,next-i]);previous=stem;
    }
    out[file]="import "+previous+"\n";
  }
  const graph=new Map(Object.entries(out).map(([k,s])=>[moduleName(k),[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1])]));
  const order=[],seen=new Set(),active=new Set();
  function visit(name){
    if(seen.has(name)||!graph.has(name))return;
    if(active.has(name))throw Error("cyclic imports "+name);active.add(name);
    for(const dep of graph.get(name))visit(dep);
    active.delete(name);seen.add(name);order.push(name);
  }
  for(const name of graph.keys())visit(name);
  function collect(fs) {
    const declarations=new Map();
    for(const [path,s] of Object.entries(fs)){
      const ns=(s.match(/^namespace ([\w.]+)$/m)||[])[1]||"";
      const end=s.lastIndexOf("\nend ");
      const starts=[...s.matchAll(/^theorem ([\w]+)\b/gm)];
      for(let i=0;i<starts.length;i++){
        const m=starts[i],key=ns+"."+m[1];if(declarations.has(key))throw Error("duplicate "+key);
        declarations.set(key,s.slice(m.index,i+1<starts.length?starts[i+1].index:end).trimEnd());
      }
    }
    return declarations;
  }
  const old=collect(files), fresh=collect(out);
  if(old.size!==fresh.size || [...old].some(([k,s])=>fresh.get(k)!==s))throw Error("theorem changed in partition");
  return {files:out, order, stats:{originalModules:Object.keys(files).length,shardedModules:Object.keys(out).length,
    declarations:old.size, splitBlocks:shards.length,maxDeclarationsInNewBlock:Math.max(0,...shards.map(r=>r[1])),
    maxSourceCharacters:Math.max(...Object.values(out).map(x=>x.length))}};
}
module.exports={splitModules};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),{addTp2}=require("./tp2-sparse.cjs");
  const fixtures=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  if(!process.argv[3])throw Error("pass a new output directory");
  const source=addTp2(require("./sparse-profile.cjs"),fixtures);
  const chunks=splitModules(source.files,256),dir=process.argv[3];
  fs.mkdirSync(dir);fs.mkdirSync(path.join(dir,"Dary"));
  for(const [file,body] of Object.entries(chunks.files))fs.writeFileSync(path.join(dir,file),body,{flag:"wx"});
  fs.writeFileSync(path.join(dir,"module-order.txt"),chunks.order.join("\n")+"\n",{flag:"wx"});
  console.log(JSON.stringify(chunks.stats));
}
