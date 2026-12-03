"""Compile a unique-high-site traversal with symmetry and no cross-degree weight comparison."""
from pathlib import Path
import subprocess,hashlib
p=Path(__file__).resolve().parent
raw=(p/'shore20_independent.cpp').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='33cbca662054c0b5ed82a4f54af1e7e5024379a2da7085e0274b0e8c46e42e7a'
s=raw.decode();expr='if(weight(star)>maximumWeight)'
assert s.count(expr)==1
s=s.replace(expr,'if(otherCap==d&&weight(star)>maximumWeight)')
src=Path('/tmp/second_nine.cpp');src.write_text(s);out=Path('/tmp/d2second9')
subprocess.run(['g++','-O3','-std=c++20','-DSHORE_AUTOS',str(src),'-o',str(out)],check=True)
print('constructed',hashlib.sha256(src.read_bytes()).hexdigest(),'binary',hashlib.sha256(out.read_bytes()).hexdigest())
