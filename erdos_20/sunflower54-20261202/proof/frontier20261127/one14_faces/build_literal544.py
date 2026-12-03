"""Specialize the previously finished 17-point dual-star search to the stronger global floor."""
from pathlib import Path
import subprocess
p=Path(__file__).resolve().parent;b=p.parents[1]/'frontier20261120_push/next';src=(p/'literal.cpp').read_text()
a='if(n==55)edges=min(edges,546);';assert src.count(a)==1
src=src.replace(a,'if(n==55)edges=min(edges,544);');out=p/'literal544.cpp';out.write_text(src)
flags=(p/'build_literal.py').read_text().split("flags='")[1].split("'.split()")[0].split();assert 'NEW_EDGE_CEILINGS' in flags
subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(b),*['-D'+k for k in flags],out,'-o','/tmp/sun_unique14_17_literal544'],check=True)
