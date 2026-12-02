"""Export the entire repository history and a short readable entry point."""
from pathlib import Path
import subprocess
import zipfile
root=Path(__file__).resolve().parents[3]
bundle=root.parent/'dary-history.bundle'
out=root.parent/'ternary-research-record.zip'
subprocess.run(['git','bundle','create',str(bundle),'--all'],cwd=root,check=True)
subprocess.run(['git','bundle','verify',str(bundle)],cwd=root,check=True,stdout=subprocess.DEVNULL)
here=root/'runs/dary'
with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED,compresslevel=4) as z:
    z.write(bundle,bundle.name)
    z.write(root/'ATTRIBUTION.md','ATTRIBUTION.md')
    z.write(here/'ternary/proof.md','ternary-proof.md')
    z.write(here/'S2/cofinite-arities.md','large-arity-argument.md')
    if (here/'checkpoint-120.md').exists(): z.write(here/'checkpoint-120.md','checkpoint-120.md')
    z.writestr('README.txt','Run git clone dary-history.bundle dary-research to recover the separate research repository and its full commit history. Start with runs/dary/checkpoint-120.md and runs/dary/ternary/proof.md. The source paper, exact certificate inputs and outputs, independent reviews, recorded failures, and Git ledger are in the clone. Use python3 runs/dary/baseblock/direct_replay.py to repeat the bounded ternary test. Run python3 runs/dary/recovery/replay-final.py to replay the compact, tail and perfect-tower certificates.\n')
print(out)
