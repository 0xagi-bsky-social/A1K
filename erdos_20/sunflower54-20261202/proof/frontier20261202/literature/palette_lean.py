"""Kernel-check the arbitrary-color blocker lemma in the retained mathematical environment."""
import hashlib,json,os,re,subprocess
from pathlib import Path
p=Path(__file__).resolve().parent
old=json.loads((p.parents[1]/'frontier20261127/structure/lean_receipt.json').read_text())
t=Path(old['tool']);project=next(x for x in t.parents if x.name=='erdos20')/'upstream/sunflower-lean'
libs=sorted((project/'.lake/packages').glob('*/.lake/build/lib/lean'))
src=p/'PaletteBlock.lean'
out=subprocess.run([t,src.name],cwd=p,env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs))),capture_output=True,text=True)
log=out.stdout+out.stderr;(p/'palette_lean.log').write_text(log);print(log,end='');assert out.returncode==0
m=re.search(r"'SunflowerPalette.fixed_color_blocker' depends on axioms: \[([^\]]*)\]",log);assert m
deps=sorted(x.strip() for x in m[1].split(','));assert set(deps)<=set(old['allow'])
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
(p/'palette_lean.json').write_text(json.dumps(dict(version=subprocess.check_output([t,'--version'],text=True).strip(),source_sha256=sha(src),lock_sha256=sha(project/'lake-manifest.json'),axioms=deps),indent=2)+'\n')
