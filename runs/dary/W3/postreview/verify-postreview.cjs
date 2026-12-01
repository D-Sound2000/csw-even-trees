"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {spawnSync}=require("node:child_process");
function read(relative){return fs.readFileSync(path.join(__dirname,relative),"utf8");}
function data(relative){return JSON.parse(read(relative));}
function jsonProgram(relative,args=[]) {
 const run=spawnSync(process.execPath,[path.join(__dirname,relative),...args],{cwd:__dirname,encoding:"utf8",maxBuffer:16*1024*1024});
 if(run.error)throw run.error;
 if(run.status!==0)throw Error(relative+" failed\n"+run.stderr);
 return JSON.parse(run.stdout);
}
function main(){
 assert.deepEqual(jsonProgram("compact-dary.cjs"),data("compact-result.json"));
 assert.deepEqual(jsonProgram("certificate/direct/low-direct.cjs"),data("certificate/direct/low-direct-result.json"));
 const bin=new Function(read("certificate/root/low-direct-binomial.js")+"\nreturn runDirectLow();")();
 assert.deepEqual(bin,data("certificate/root/low-direct-results.json"));
 const tp=new Function(read("certificate/root/tp2-original-and-reduced.js")+"\nreturn verifyMarkedTP();")();
 assert.deepEqual(tp.all.rows,data("certificate/root/tp2-original-intervals.json"));
 assert.deepEqual(tp.reduced.rows,data("certificate/root/tp2-residual-intervals.json"));
 const summaries=data("certificate/root/tp2-summary.json");
 assert.deepEqual(tp.all.total,summaries.all);
 assert.deepEqual(tp.reduced.total,summaries.reduced);
 const fixtures=path.join(__dirname,"certificate/sparse/fixtures.json");
 assert.deepEqual(jsonProgram("certificate/sparse/tp2-sparse.cjs",[fixtures]),data("certificate/sparse/tp2-result.json"));
 const audit=jsonProgram("certificate/sparse/tp2-coverage-audit.cjs",[fixtures]);
 assert.deepEqual(audit.audit,{points:13246,columns:116,degrees:8,roots:1});
 assert.equal(audit.rejected.length,3);
 assert.deepEqual(jsonProgram("recovery/binary/binary-interface-check.cjs"),data("recovery/binary/binary-interface-result.json"));
 const sparse=require("./certificate/sparse/sparse-profile.cjs");
 const tpSparse=require("./certificate/sparse/tp2-sparse.cjs");
 const split=require("./certificate/sparse/split-modules.cjs");
 const source=tpSparse.addTp2(sparse,data("certificate/sparse/fixtures.json"));
 assert.deepEqual(split.splitModules(source.files).stats,data("certificate/sparse/chunk-result.json"));
 console.log("Postreview arithmetic and generated-source coverage passed. Lean compilation is a separate check.");
}
main();
