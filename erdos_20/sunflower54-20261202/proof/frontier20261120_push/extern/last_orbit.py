"""Exact final rank-four trace split for the no-empty ten-site instance."""
from itertools import combinations
import json,sys
from many_price import system,P
from trace_budget import find,replay,sf

records=[(H,r) for k,H,r in map(json.loads,(P/'many_prices.jsonl').read_text().splitlines()) if k=='zero' and r[2]>=38*r[0]]
assert len(records)==1
H,_=records[0]
t0=275
ts,base=system(H,'zero'); col=ts.index(t0)
old=json.loads((P/'last_orbit_weights.json').read_text()) if 'check' in sys.argv else None
results=[]
for present in (0,1):
    cs=[(J,b-present*(col in J)) for J,b in base]+[([col],0)]
    if present:
        for j,t in enumerate(ts):
            if j!=col and any(sf(t,t0,h) for h in H):cs.append(([j],0))
        for mask in sorted({t&t0 for t in ts}):
            ix=[i for i,t in enumerate(ts) if t&t0==mask]
            cs.append((ix,[20,8,3,1,0][mask.bit_count()]-sum(h&t0==mask for h in H)))
    if old:d,w=old[present][:2]
    else:d,w=find(len(ts),cs)
    val=replay(len(ts),cs,d,w)
    results.append([d,w,val])
    print('presence',present,'additional outsiders maximum',val/d,'required',38-present)
if old:assert old==results
else:(P/'last_orbit_weights.json').write_text(json.dumps(results)+'\n')
