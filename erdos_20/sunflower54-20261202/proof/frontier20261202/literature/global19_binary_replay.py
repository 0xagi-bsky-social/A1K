"""Rebuild the four exact programs into alternate outputs while their original workers run."""
from pathlib import Path
import hashlib,json,subprocess,tempfile
p=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
variants={
    'd2gen19-fast': ('nineteen_fast.cpp',['-DSHORE_SATELLITES=12','-DSHORE_AUTOS','-DSHORE_P10']),
    'd2gen14-fast': ('nineteen_fast13.cpp',['-DSHORE_SATELLITES=13','-DSHORE_AUTOS']),
    'd2gen14-global19': ('global19_exact14.cpp',['-DSHORE_SATELLITES=13','-DSHORE_AUTOS','-DSHORE_P10']),
    'd2-price-global19': ('global19_price.cpp',[])}
record={}
with tempfile.TemporaryDirectory(prefix='sunflower19-rebuild-') as tmp:
    for binary,(name,flags) in variants.items():
        src=Path('/tmp')/name;real=Path('/tmp')/binary;repro=Path(tmp)/binary
        subprocess.run(['g++','-std=c++20','-O3',*flags,str(src),'-o',str(repro)],check=True)
        assert sha(real)==sha(repro)
        record[binary]=dict(source=sha(src),binary=sha(real),flags=flags)
    assert record['d2gen14-fast']['source']==record['d2gen14-global19']['source']
out=dict(compiler=subprocess.check_output(['g++','--version'],text=True).splitlines()[0],replays=record)
(p/'global19_binaries.json').write_text(json.dumps(out,indent=2)+'\n')
print('four byte-for-byte binary rebuilds',record,flush=True)
