import json,sys
from pathlib import Path
from narrow_price import system,P
from pair_counts import search
s,v,k=map(int,sys.argv[1:4]);goal={20:37,19:36,18:34}[s]-k
base=P/f'cps_{s}_{v}_{k}';base.mkdir(exist_ok=True)
hs=[]
for v0,k0,H,(d,w,b) in map(json.loads,(P/f'narrow{s}_prices.jsonl').read_text().splitlines()):
 if (v0,k0)!=(v,k) or b<goal*d:continue
 ts,cs=system(v,H,k,k<=(5 if s==20 else 6))
 with (base/f'{len(hs)}.in').open('w') as f:
  out=search(v,H,ts,cs,goal,with_fibers=True,export=f)
  if out is not None:f.write('0 1 0 0\n')
 hs.append(H)
(base/'cases.json').write_text(json.dumps(hs)+'\n')
