"""Check the equality structure of three singleton cells having at least nine triples."""
from itertools import permutations,combinations
from pathlib import Path
from collections import Counter
P=Path(__file__).resolve().parent
src=[tuple(map(int,l.split())) for l in (P/'independent_intersecting_bank.txt').open()]
base=next(v[1:] for v in src if v[0]==10)
forms={tuple(sorted(sum(1<<p[j] for j in range(6) if r>>j&1) for r in base)) for p in permutations(range(6))}
nines={q for f in forms for r in f for q in [tuple(x for x in f if x!=r)]}
assert len(forms)==12 and len(nines)==120
counts=Counter()
for a in nines:
    for b in nines:
        if all(x&y for x in a for y in b):
            matches=sum(set(a+b)<=set(f) for f in forms)
            counts[matches]+=1
assert dict(counts)=={1:1200}
print('isomorphic labeled ten-families',len(forms),'nine-families',len(nines),'ordered cross-intersecting pairs by number of common ten-completions',dict(counts))
print('Hamming distances between ten-orientations',dict(sorted(Counter(len(set(a)^set(b))//2 for a,b in combinations(forms,2)).items())))
