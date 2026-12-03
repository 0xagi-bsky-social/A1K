"""Double-count the four-mark patterns allowed on a peak when five peaks have codegree at most two."""
from pathlib import Path
from itertools import combinations
from collections import Counter
p=Path(__file__).resolve().parent
K=[list(map(int,l.split()[1:])) for l in (p.parents[1]/'frontier20261120_push/next/all_links.txt').open() if l.startswith('15 ')]
assert len(K)==67
best=Counter()
for k in K:
    groups=[frozenset(i for i,r in enumerate(k) if r>>j&1) for j in range(max(k).bit_length())]
    groups=[s for s in groups if len(s)==2]
    m=max((j for j in range(len(groups)+1) if any(len(set().union(*a))==2*j for a in combinations(groups,j))),default=0)
    best[m]+=1
print('shape count',len(K),'histogram of maximum number of disjoint two-occurrence coordinates',dict(sorted(best.items())),flush=True)
assert max(best)<4
