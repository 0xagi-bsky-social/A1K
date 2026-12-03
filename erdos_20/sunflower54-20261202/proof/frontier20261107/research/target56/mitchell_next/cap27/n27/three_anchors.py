from pathlib import Path
from itertools import combinations
from collections import deque
import sys
P=Path(__file__).resolve().parent;sys.path.insert(0,str(P.parent))
from flags import automorphisms
h=tuple(map(int,(P.parent/'star8.txt').read_text().split()))
def comp(a,b):return tuple(a[i] for i in b)
grp=automorphisms(h);reach={tuple(range(13))};gen=[]
for p in grp:
    if p in reach:continue
    gen.append(p);q=list(reach)
    while q:
        a=q.pop()
        for b in gen:
            c=comp(a,b)
            if c not in reach:reach.add(c);q.append(c)
assert len(reach)==1152
p0=(1<<15)|(1<<16)
def pairs(points):
    return [1<<a|1<<b for a,b in combinations(points,2)]
def matching(bits):
    if not bits:
        yield ();return
    u=bits&-bits
    todo=bits^u
    while todo:
        v=todo&-todo;todo^=v
        for rest in matching(bits^u^v):
            yield tuple(sorted((u|v,*rest)))
sets=pairs(range(1,13))
raw={(x,y,*mt) for x in sets for y in sets if not x&y for mt in matching(x|y|p0)}
assert len(raw)==44550
gens=[p+(13,14,15,16) for p in gen]+[tuple(range(15))+(16,15)]
def project(r,g): return sum(1<<g[i] for i in range(17) if r>>i&1)
emb=[{t:project(t,g) for t in pairs([*range(1,13),15,16])} for g in gens]
remaining=set(raw);reps=[]
while remaining:
    lead=min(remaining);remaining.remove(lead);queue=[lead];cnt=0
    while queue:
        x,y,*a=queue.pop();cnt+=1
        candidates=[(y,x,*a)]+[(m[x],m[y],*sorted(m[t] for t in a)) for m in emb]
        for c in candidates:
            if c in remaining:remaining.remove(c);queue.append(c)
    reps.append((*lead,cnt))
assert sum(c[-1] for c in reps)==44550
(P/'three_anchors.txt').write_text('\n'.join(' '.join(map(str,r)) for r in reps)+'\n')
print('raw',len(raw),'orbits',len(reps))
