from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess,json
here=Path('runs/dary/reviews/F3')
outputs=here/'terminal-first-v1'
outputs.mkdir(exist_ok=True)
inputs=[]
for j in range(8,24):
    expected=j
    for start,path in sorted((int(f.stem.split('-')[-1]),f) for f in Path('runs/dary/S2/terminal-rigorous').glob(f'3-{j}-*.in')):
        v=json.loads(path.read_bytes())
        assert v[0]==j and v[1]==start==expected and v[2]>=v[1] and v[3]==3
        expected=v[2]+1; inputs.append(path)
    assert expected==13*(j+1)+1

def verify(path):
    key=outputs/path.stem
    result=subprocess.run(['python3','execute.py',here/'terminal-v1.py','--seconds','25','--run-dir','runs/dary','--steps','2000000'],input=path.read_bytes(),capture_output=True)
    key.with_suffix('.out').write_bytes(result.stdout)
    key.with_suffix('.err').write_bytes(result.stderr)
    key.with_suffix('.exit').write_text(str(result.returncode)+'\n')
    assert result.returncode==0,(path,result.stderr)
    out=json.loads(result.stdout)
    assert out==json.loads(path.with_suffix('.json').read_bytes()),(path,out)
    return out[4]
with ThreadPoolExecutor(max_workers=3) as pool:
    rows=list(pool.map(verify,inputs))
print(json.dumps({'batches':len(rows),'alternatives':list(map(sum,zip(*rows)))},sort_keys=True))
