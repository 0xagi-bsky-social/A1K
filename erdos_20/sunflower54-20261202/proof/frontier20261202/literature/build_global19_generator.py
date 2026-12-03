"""Compile the verified fourteen-site, full-support generator with the global pentagon theorem."""
from pathlib import Path
import hashlib,subprocess,sys
p=Path(__file__).resolve().parent
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
builder=p/'build_nineteen_fast.py'
assert digest(builder)=='91e4fb9b2353f3dc16e28f38b826261203c4c9e75a47e42209fb84714aecc8cf'
subprocess.run([sys.executable,str(builder),'13'],check=True)
raw=Path('/tmp/nineteen_fast13.cpp')
assert digest(raw)=='da016631615e145cfb2d4d51e176e04ab81b8de4f1108cb8a253f13bc7482403'
src=Path('/tmp/global19_exact14.cpp');src.write_bytes(raw.read_bytes())
exe=Path('/tmp/d2gen14-global19')
subprocess.run(['g++','-std=c++20','-O3','-DSHORE_SATELLITES=13','-DSHORE_AUTOS','-DSHORE_P10',str(src),'-o',str(exe)],check=True)
assert digest(exe)=='9eaeb07658272b8784f7cb0cec14de3be3457be8b8736215b556ba5400aa0270'
print('source',digest(src),'binary',digest(exe))
