"""Rebuild the eleven-row catalogue and replay all covers from integer data."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys,json
from i11_orbit_children import explore
from i11_nonsplit import run
here=Path(__file__).resolve().parent
root=here.parents[1]
def runpy(args):subprocess.run([sys.executable,*args],cwd=here,check=True)
def compile(src,b):
    subprocess.run(['g++','-O3','-std=c++20',src,'-o',b],check=True)
with TemporaryDirectory() as temp:
    t=Path(temp)
    compile(root/'degree57advance/cap2_intersect.cpp',t/'models')
    compile(here/'cap11iso.cpp',t/'iso')
    compile(here/'i11_neighborhoods.cpp',t/'neigh')
    with (root/'low_moments/independent_models.txt').open('rb') as inp, (t/'marked').open('wb') as out:
        a=subprocess.run([t/'models','11','26','1'],stdin=inp,stdout=out,stderr=subprocess.PIPE,check=True)
    assert a.stderr.decode().splitlines()[-1]=='total 309431'
    with (t/'marked').open('rb') as inp:
        records=subprocess.check_output([t/'iso','11'],stdin=inp)
    assert records==(here/'i11-types.txt').read_bytes()
    assert sum(int(l.split()[0]) for l in records.splitlines())==309431 and len(records.splitlines())==453
    out=subprocess.check_output([t/'neigh','15','13','11'],input=records)
    assert out==(here/'I11-intersect-13.txt').read_bytes()
    assert all(int(l.split()[2])==1 for l in out.splitlines())
print('catalogue: 453 types / 309431 marked embeddings',flush=True)
runpy(['i11_caps.py','13','check'])
runpy(['i11_unroot.py','check'])
def retained(file):
    r=[json.loads(l) for l in (here/file).read_text().splitlines()]
    assert len(r)==453
    return [i for i,c,s,y in r if c>=57*s]
for i in retained('i11caps13.jsonl'):assert not explore(i,13,'check')
for i in retained('i11unroot.jsonl'):assert not run(i,'check')
print('all 453 types excluded: unrestricted ambient 57 cannot contain a marked intersecting cap-two eleven',flush=True)
