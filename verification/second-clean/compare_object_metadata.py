from pathlib import Path
from collections import Counter
from functools import lru_cache
import struct,sys,hashlib,re,json
base=Path(__file__).resolve().parent
af=base/'first/build';bf=base/'second/build'
tag2=struct.pack('<Q',0x0202002000000000)
def names(buf):
    h=lambda i:struct.unpack_from('<Q',buf,i)[0]
    vbase=h(80)
    @lru_cache(None)
    def name(ptr):
        if ptr==1:return ()
        off=ptr-vbase
        if off<88 or off+24>len(buf):raise ValueError()
        tag=h(off)>>56
        if tag==1:
            st=h(off+16)-vbase
            if st<88 or st+32>=len(buf) or h(st)>>56!=249:raise ValueError()
            return name(h(off+8))+(buf[st+32:st+32+h(st+8)].rstrip(b'\0').decode(),)
        if tag==2 and h(off+16)&1:return name(h(off+8))+(h(off+16)>>1,)
        raise ValueError()
    found={}
    for m in re.finditer(re.escape(tag2),buf):
        off=m.start()
        if off%8:continue
        try: n=name(vbase+off)
        except (ValueError,UnicodeError,struct.error):continue
        if len(n)>2 and n[-2]=='_hyg':found[n]=off
    return found
def sig(b):return hashlib.sha256(b).hexdigest()
out={}
for s in ['first','second']:
    path=Path(json.loads((base/'first/receipt.json').read_text())['dependency_path']) if s=='first' else Path('/Users/dhruvsoundarapandian/Documents/Codex/2026-11-28/new-chat/work/lean-deps/release/lib')
    r=(path/'Mathlib/Data/Finset/Filter.olean').read_bytes();na=names(r)
    print(s,'Filter module hash',sig(r),'names',sorted(str(k) for k in na if k[0] in ['a','inst'] and k[-1] in [1132,1135,1138,1141]))
for pp in sorted(af.rglob('*.olean')):
    rel=pp.relative_to(af)
    x,y=pp.read_bytes(), (bf/rel).read_bytes()
    if x==y:continue
    nx,ny=names(x),names(y)
    l,r=set(nx)-set(ny), set(ny)-set(nx)
    diff={'first_size':len(x),'second_size':len(y),'source':rel.with_suffix('.lean').as_posix(),'first_only_hygienic_names':len(l),'second_only_hygienic_names':len(r)}
    if l or r:
        diff['first_only_example']=sorted(map(str,l))[:1]
        diff['second_only_example']=sorted(map(str,r))[:1]
    if len(x)==len(y):
        wx={i for i in range(0,len(x),8) if x[i:i+8]!=y[i:i+8]}
        known=set()
        for n in l:
            o=nx[n]
            if n[:-1] in {v[:-1] for v in r if ny[v]==o}: known.update((o+16,o+24))
        diff['different_words']=len(wx)
        diff['fully_explained_by_macro_scope_numbers_and_hash']=bool(wx) and not (wx-known)
    out[str(rel)]=diff
print('different',len(out),'changed literal hygienic names',sum(bool(d['first_only_hygienic_names'] or d['second_only_hygienic_names']) for d in out.values()))
print('fully explained', [n for n,d in out.items() if d.get('fully_explained_by_macro_scope_numbers_and_hash')])
print('leafPair',out['Dary/LeafPair.olean'])
(base/'public-evidence-validation'/'olean-byte-comparison.json').write_text(json.dumps(out,indent=2)+'\n')
