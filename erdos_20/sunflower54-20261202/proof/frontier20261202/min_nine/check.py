"""Derive each eight-link mark demand and independently enumerate physical joint capacities."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict, Counter
from itertools import combinations
here=Path(__file__).resolve().parent
prev=here.parents[1]/'frontier20261127'
links=prev.parent/'frontier20261120_push/next/all_links.txt'
colors={tuple(map(int,l.split())) for l in (here/'colorings.txt').open()}
old={tuple(map(int,l.split())) for l in (prev/'single16/eight_pair_assignments.txt').open()}
assert colors==old and len(colors)==12082
shapes=[];capacities=defaultdict(int)
for line in links.open():
    deg,*es=map(int,line.split())
    if deg==8:shapes.append(es)
    if not 12<=deg<=16 or max(es).bit_length()>17:continue
    marks=[]
    for v in range(17):
        rows=[i for i,s in enumerate(es) if s>>v&1]
        if not 1<=len(rows)<=3:continue
        residuals=[es[i]^(1<<v) for i in rows]
        overlap=sum(bool(a&b) for a,b in combinations(residuals,2))
        if len(rows)==3 and overlap not in (1,2):continue
        # A three-edge star with a common vertex is already forbidden in a link.
        if len(rows)==3 and residuals[0]&residuals[1]&residuals[2]:continue
        mask=sum(1<<i for i in rows)
        marks.append((mask,int(len(rows)==2 and not overlap)))
    # Record achievable disjoint mark subsets by their literal used row mask.
    states={(0,0):0}
    for mask,score in marks:
        for (used,n),v in list(states.items()):
            if n<6 and not used&mask:
                k=(used|mask,n+1);states[k]=max(states.get(k,0),v+score)
    for (mask,n),v in states.items():capacities[deg,n]=max(capacities[deg,n],v)
@lru_cache(None)
def split(i,v):
    res=[e^(1<<v) for e in shapes[i] if e>>v&1]
    return len(res)==2 and res[0]&res[1]==0
patterns=defaultdict(set)
for i,p,*grade in colors:
    assert sum(k>0 for k in grade)==12 and min(k for k in grade if k)>11
    high=tuple(sorted(d for d in grade if d))
    patterns[high].add(tuple(sum(d==v and split(i,k) for k,d in enumerate(grade)) for v in range(12,17)))
def histograms(d,n,s,parts):
    if d==16:
        if n==1 and s==16:yield (*parts,1)
        return
    for k in range(n+1):
        nleft=n-k;sleft=s-d*k
        if (d+1)*nleft<=sleft<=16*nleft:
            yield from histograms(d+1,nleft,sleft,(*parts,k))
rows=[]
for H in histograms(8,18,224,()):
    if not H[0] or H[7]>6:continue
    actual=tuple(d for d in range(12,17) for _ in range(H[d-8]))
    compatible=[h for h in patterns if all(h.count(i)<=actual.count(i) for i in set(h))]
    if not compatible:continue
    assert compatible==[actual] and len(actual)==12
    witnesses=[]
    for j in range(5):
        d=12+j
        demand=H[0]*min(a[j] for a in patterns[actual])
        cap=H[d-8]*capacities[d,H[0]]
        if demand>cap:witnesses.append((d,demand,cap))
    assert witnesses,H
    print('degrees',*H,'class demand capacity',*witnesses[0])
    rows.append((H,witnesses))
assert len(rows)==26
print('entire spectrum reconstructed',len(rows),'strict class contradictions',
      dict(sorted(Counter(H[7] for H,w in rows).items())))
