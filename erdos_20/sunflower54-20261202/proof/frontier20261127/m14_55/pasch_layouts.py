"""One representative of every allowable degree pattern on the six edges of a Pasch."""
from itertools import permutations,product
from pathlib import Path
import json
p=Path(__file__).resolve().parent;rows=[(0,1,3),(0,2,4),(1,2,5),(3,4,5)]
ends={i:tuple(j for j,R in enumerate(rows) if i in R) for i in range(6)};idx={tuple(sorted(v)):k for k,v in ends.items()}
group=[[idx[tuple(sorted(perm[v] for v in ends[i]))] for i in range(6)] for perm in permutations(range(4))]
pool={}
for x in product((12,13,14),repeat=6):
 if any(sum(x[t] for t in R)<40 for R in rows):continue
 orbit=min(tuple(x[i] for i in perm) for perm in group);pool[orbit]=pool.get(orbit,0)+1
print('orbits',len(pool),'vectors',sum(pool.values()))
for x,c in sorted(pool.items(),key=lambda m:(m[0].count(14),m[0])):print(''.join(str(v-10) for v in x),c,x.count(14))
(p/'pasch_layouts.json').write_text(json.dumps([[x,c] for x,c in sorted(pool.items())])+'\n')
