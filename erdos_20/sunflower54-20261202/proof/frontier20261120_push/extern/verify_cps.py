"""Regenerate all exact domain instances and recompile the native exhaustive search."""
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import json,sys,io
from narrow_price import system,P
from pair_counts import search
s,v,k=map(int,sys.argv[1:4]);goal={20:37,19:36,18:34}[s]-k
folder=P/f'cps_{s}_{v}_{k}';cases=json.loads((folder/'cases.json').read_text());eligible=[]
for vv,tt,H,(d,w,b) in map(json.loads,(P/f'narrow{s}_prices.jsonl').read_text().splitlines()):
 if (vv,tt)==(v,k) and b>=goal*d:eligible.append(H)
assert cases==eligible
for i,H in enumerate(cases):
 out=io.StringIO();ts,cs=system(v,H,k,k<=(5 if s==20 else 6));res=search(v,H,ts,cs,goal,with_fibers=True,export=out)
 if res is not None:out.write('0 1 0 0\n')
 assert out.getvalue()==(folder/f'{i}.in').read_text()
lines=[l.split() for l in (folder/'out.txt').read_text().splitlines()]
assert sorted(int(Path(l[0]).stem) for l in lines)==list(range(len(cases)))
assert all(l[2:]==['0'] for l in lines)
if '--run' in sys.argv:
 with TemporaryDirectory() as cache:
  binary=Path(cache)/'solver';run(['g++','-std=c++20','-O2',str(P/'domains.cpp'),'-o',str(binary)],check=True)
  p=run([str(binary),*[l[0] for l in lines]],cwd=P,text=True,capture_output=True,check=True)
  assert p.stdout==(folder/'out.txt').read_text()
print('shore',s,'exterior',v,'empty',k,'censused',len(cases),'algebraic leaves remaining',0,'nodes',sum(int(l[1]) for l in lines),flush=True)
