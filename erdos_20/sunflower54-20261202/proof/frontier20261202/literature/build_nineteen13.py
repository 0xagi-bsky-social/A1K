"""Build the nineteen-row pentagonal reduction from the frozen twenty-row source."""
from pathlib import Path
import subprocess,hashlib
p=Path(__file__).resolve().parent
raw=(p/'shore20_independent.cpp').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='33cbca662054c0b5ed82a4f54af1e7e5024379a2da7085e0274b0e8c46e42e7a'
src=raw.decode()
before='if(d==10&&target==20&&otherCap==10&&canonical)'
after='if(d==10&&target==19&&otherCap==10&&canonical)'
assert src.count(before)==1
src=src.replace(before,after)
output=Path('/tmp/d2gen13n19.cpp');output.write_text(src)
binary=Path('/tmp/d2gen13n19')
subprocess.run(['g++','-std=c++20','-O3','-DSHORE_SATELLITES=12','-DSHORE_AUTOS','-DSHORE_P10',str(output),'-o',str(binary)],check=True)
print('constructed source',hashlib.sha256(output.read_bytes()).hexdigest(),'binary',hashlib.sha256(binary.read_bytes()).hexdigest())
