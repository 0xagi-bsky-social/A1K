"""Rebuild 58 domain instances, replay classifications, and check the colored LP prices."""
from pathlib import Path
import json,io,sys
from tempfile import TemporaryDirectory
from subprocess import run
from narrow_price import P,system as single,replay
from seven_mixed import system
from pair_counts import search
folder=P/'cps_18_7_7';cases=json.loads((folder/'cases.json').read_text())
eligible=[H for v,k,H,(d,w,b) in map(json.loads,(P/'narrow18_prices.jsonl').read_text().splitlines()) if (v,k)==(7,7) and b>=27*d]
assert eligible==cases
decisions=(folder/'out.txt').read_text();ls=[l.split() for l in decisions.splitlines()]
assert sorted(int(Path(l[0]).stem) for l in ls)==list(range(len(cases)))
for i,H in enumerate(cases):
 ts,cs=single(7,H,7,False);src=io.StringIO();res=search(7,H,ts,cs,27,with_fibers=True,export=src)
 if res is not None:src.write('0 1 0 0\n')
 assert src.getvalue()==(folder/f'{i}.in').read_text()
surv=sorted(int(Path(l[0]).stem) for l in ls if l[2]=='1')
assert surv==[0,1,5]
if '--run' in sys.argv:
 with TemporaryDirectory() as d:
  exe=Path(d)/'domain';run(['g++','-std=c++20','-O2',str(P/'domains.cpp'),'-o',str(exe)],check=True)
  assert run([str(exe),*[l[0] for l in ls]],cwd=P,capture_output=True,text=True,check=True).stdout==decisions
print('seven-site canonical T inputs',len(cases),'three remaining',surv,'nodes',sum(int(l[1]) for l in ls),flush=True)
root=P/'cps_seven_mixed'
records=json.loads((root/'prices.json').read_text());assert [r[0] for r in records]==surv and len(records)==3
for i,d,w,b in records:
 ts,cs=system(7,cases[i]);assert b==replay(len(ts),cs,d,w)
 if i!=1:assert b<32*d
 else:
  src=io.StringIO();assert search(7,cases[i],ts,cs,32,with_fibers=True,export=src) is None
  assert src.getvalue()==(root/'1.in').read_text()
 print('mixed orbit',i,'bound',b,'over',d,'target',32,flush=True)
