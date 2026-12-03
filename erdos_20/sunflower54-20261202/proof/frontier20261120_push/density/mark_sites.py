"""Package full high-star mark options with reciprocal low pair-flags."""
from pair_shapes import types,signature,fits,ROOT,file
from collections import defaultdict
from functools import cache
import json,os
from pathlib import Path
OUT=Path(os.environ.get("SUNFLOWER_REPLAY_DIR",str(ROOT)))
low={}
for m in range(6,10):
    z=defaultdict(set)
    for f,W in types(m):
        for t in f:z[signature(t)].add(t)
    for q,options in z.items():
        best=[]
        for t in sorted(options,reverse=True):
            if any(all(a[1]<=b[1] for a,b in zip(t,w)) for w in best):continue
            best.append(t)
        z[q]=best
    low[m]=z
@cache
def allowed(m,d,t,bonus):
    return len(t)<=m+d-18 and any(fits(a,t,bonus) for a in low[m][signature(t)])
with (OUT/'marked_sites.txt').open('w') as out:
    for d in range(10,17):
        for line in file(d).read_text().splitlines():
            f=list(map(int,line.split()))
            s=[sum(not a&b for a in f) for b in f]
            t=[sum((a&b).bit_count()==2 for a in f) for b in f]
            W=3*d*d+3*sum(s)-sum(t)
            group=17 if d==16 and W==1008 else d
            n=max(f).bit_length()
            data=[group,W,n]
            for j in range(n):
                rows=[i for i in range(d) if f[i]>>j&1]
                q=len(rows);port=[]
                for i in rows:
                    b=sum((f[i]&f[k]).bit_count()==2 for k in rows)
                    port.append((b,d+s[i]-t[i]))
                port=tuple(sorted(port))
                masks=[sum(1<<(m-6) for m in range(6,10) if allowed(m,d,port,bonus and group!=16)) for bonus in (0,1)]
                charge=sum(3*(23-d-s[i])+t[i] for i in rows)
                data.extend([sum(1<<i for i in rows),q,charge,*masks])
            print(*data,file=out)
bank=json.loads((ROOT/'pricebank_13224.json').read_text())
ws=[tuple([0]*28+[100000])]
ws.extend(tuple(w) for k,s,vals in bank for w,_ in vals)
(OUT/'candidate_rays.txt').write_text(''.join(' '.join(map(str,w))+'\n' for w in dict.fromkeys(ws)))
