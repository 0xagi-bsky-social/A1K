from pathlib import Path
import json
import sys
from flags import automorphisms
P=Path(__file__).resolve().parent
v=int(sys.argv[1]);h=json.loads((P/'orbits8.json').read_text())[240]['rows']
assert all(r&1 for r in h)
k=13
inside=[p for p in automorphisms(h) if p[1]==1]
def comp(a,b):return tuple(a[i] for i in b)
reached={tuple(range(k))};gens=[]
for p in inside:
 if p not in reached:
    gens.append(p);new=list(reached)
    while new:
        a=new.pop()
        for b in gens:
            c=comp(a,b)
            if c not in reached:reached.add(c);new.append(c)
assert len(reached)==len(inside)==96
group=[p+tuple(range(k,v)) for p in gens]
for t in range(k,v-1):
    p=list(range(v));p[t],p[t+1]=p[t+1],p[t];group.append(p)
print(*h);print(len(group))
for p in group:print(*p)
