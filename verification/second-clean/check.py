"""Verify the portable second-checkout evidence package without compiling Lean."""
import hashlib
import json
from pathlib import Path
import re
import zipfile

ROOT=Path(__file__).resolve().parent
FREEZE='c9d1bc8a6623fd62427d174da7f64527605b89ef'
BINARY='8734ea5f952845dd9e5f48aa14e6ea2bdeb9933e'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    for row in (ROOT/'SHA256SUMS').read_text().splitlines():
        digest, path=row.split('  ',1)
        require(sha((ROOT/path).read_bytes())==digest,path)
    rc=json.loads((ROOT/'receipt.json').read_bytes())
    joint=json.loads((ROOT/'final-verification.json').read_bytes())
    logs=(ROOT/'verification.log').read_bytes()
    require(rc['exit']==0 and rc['source_clean'] and rc['dary_revision']==FREEZE and rc['csw_revision']==BINARY,'exit and commits')
    require(sha(logs)==rc['log_sha256']==joint['second']['log_sha256'],'complete recorded log')
    manifestbytes=(ROOT/'module-manifest.json').read_bytes()
    require(sha(manifestbytes)==rc['module_receipt_manifest_sha256'],'module manifest')
    manifest=json.loads(manifestbytes)
    text=logs.decode()
    names=re.findall(r'^Checking ([\w.]+)$',text,re.M)
    require(len(names)==len(set(names))==len(manifest)==1900 and set(names)==set(manifest),'build closure')
    require(text.count('Reused checked same-checkout object ')==rc['reused_from_this_checkout'] and
            rc['compiled_this_attempt']+rc['reused_from_this_checkout']==1900,'attempt tallies')
    require(text.rstrip().endswith('Checked 1900 project modules from source.'),'driver terminal message')
    a,b=joint['first'],joint['second']
    require(joint['dary_revision']==FREEZE and joint['csw_revision']==BINARY and
            joint['generated_sources']==1695 and joint['toolchain']=='Lean 4.19.0','joint setup')
    require(a['successful_modules']==b['successful_modules']==1900 and a['dependency_cache']!=b['dependency_cache'],
            'separate project builds and cache directories')
    require(a['axioms']==b['axioms'] and len(b['axioms'])==11 and len(b['dependencies'])==9 and
            a['dependencies']==b['dependencies'] and a['reach']==247262 and b['reach']==247251 and
            b['theorem_records']==a['theorem_records'], 'matching audited results')
    require(all(set(x.split(', '))=={'propext','Classical.choice','Quot.sound'} for x in b['axioms'].values()),'axiom whitelist')
    require((ROOT/'final-audit.log').read_bytes() in logs,'audit excerpt')
    with zipfile.ZipFile(ROOT/'module-receipts.zip') as archive:
        members=[f'modules/{n}.json' for n in names]
        require(sorted(archive.namelist())==sorted(members) and archive.testzip() is None,'receipt archive')
        byname={}
        for n in names:
            raw=archive.read(f'modules/{n}.json')
            require(sha(raw)==manifest[n],n+' receipt hash')
            r=json.loads(raw); p=r['inputs']['profile']
            require(r['compiler_exit']==0 and p['dary_revision']==FREEZE and p['csw_revision']==BINARY and
                    p['label']=='second' and p['environment_id']==rc['environment_id'],n+' source checkout and exit')
            byname[n]=r
        edges=0
        for n,r in byname.items():
            for dep, data in r['inputs']['imports'].items():
                if dep in byname:
                    require(data['sha256']==byname[dep]['object_sha256'],n+' import '+dep)
                    edges+=1
        require(edges==2470 and byname['Dary']['object_sha256']==rc['final_object_sha256']==b['final_object_sha256'],
                'project edges and final object')
    with zipfile.ZipFile(ROOT/'reachable-names.zip') as archive:
        rows={}
        for k in ('first','second'):
            raw=archive.read(k+'.tsv')
            receipt=json.loads(archive.read(k+'-receipt.json'))
            require(receipt['exit']==0 and receipt['tsv_sha256']==sha(raw) and
                    receipt['log_sha256']==sha(archive.read(k+'.log')),k+' kernel inventory')
            rows[k]=set(raw.decode().splitlines())
            require(len(rows[k])==joint[k]['reach'],k+' recorded reach')
        require(len(rows['first']&rows['second'])==246843,'shared transitive names')
        for k,other in [('first','second'),('second','first')]:
            listed=set()
            for row in archive.read(k+'-only.tsv').decode().splitlines()[1:]:
                pkg,mod,name=row.split('\t')
                require(mod.split('.')[0]==pkg and pkg in ('Mathlib','Batteries'),'external origin')
                listed.add(mod+'\t'+name)
            require(listed==rows[k]-rows[other],k+' full name difference')
    print('Matched 1,900 zero-exit module receipts, their manifest, 2,470 project import edges, '
          'the successful log and final object hash, 11 axiom reports and the joint verification record.')


if __name__=='__main__':
    main()
