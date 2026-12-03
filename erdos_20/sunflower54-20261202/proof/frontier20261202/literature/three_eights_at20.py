"""Test the unique degree spectrum at maximum eight with just three peaks."""
from itertools import combinations
from pathlib import Path
from collections import Counter
from shore19_independent import placements

here=Path(__file__).resolve().parent
catalogue=here.parents[1]/'frontier20261120_push/next/all_links.txt'
domain={7:[],8:[]}
seq=Counter()
for line in catalogue.open():
    d,*K=map(int,line.split());index=seq[d];seq[d]+=1
    if d not in domain or max(K).bit_length()>10:continue
    w=3*d*d
    for e,f in combinations(K,2):
        w+=6*int(not(e&f))-2*int((e&f).bit_count()==2)
    domain[d].append((w,index,K))
ceiling={n:max(v[0] for v in domain[n]) for n in domain}
assert ceiling=={7:213,8:276}
# The total link weight of an intersecting family of 20 is 6*20*21.
floor=(6*20*21-3*ceiling[8]+7)//8
allcases=[x for x in domain[7] if x[0]>=floor]
assert len(allcases)==1
print('seven/eight ceilings',ceiling,'forced seven grade weight',floor,'eligible roots',
      [(w,ix) for w,ix,K in allcases])
for w,ix,K in allcases:
    targets=[tuple(7+int(j in eight) for j in range(10)) for eight in combinations(range(10),3)]
    found,nodes=placements(K,targets)
    print('root',ix,'placements of three peaks',len(targets),'systems',nodes,'extension',found)
    assert not found
