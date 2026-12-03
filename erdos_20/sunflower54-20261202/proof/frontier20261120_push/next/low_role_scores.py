"""Convert the low-degree neighbor table to integer component-size keys for the C++ root check."""
from catalogue import P
import json
def key(comp):
    v=0
    for n,e in sorted(comp):v=v*64+8*n+e
    return v
keys={k:key(g) for k,g in json.loads((P/'neighbor_types.json').read_text())}
with (P/'role_score_low.txt').open('w') as out:
    for line in (P/'neighbor_values.txt').open():
        d,n,k,w,b=map(int,line.split())
        if d<13:print(d,n,keys[k],w,b,file=out)
