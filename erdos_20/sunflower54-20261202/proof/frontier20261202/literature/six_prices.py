"""Check the six numerical minima needed for the eighteen-site maximum-fourteen argument."""
from collections import Counter
from itertools import combinations
from math import comb,ceil
from pathlib import Path
p=Path(__file__).resolve().parent
catalogue=p.parents[1]/'frontier20261120_push/next/all_links.txt'
minima={};counts=Counter()
for line in catalogue.open():
    d,*link=map(int,line.split())
    if d not in range(9,15) or max(link).bit_length()>17:continue
    intersections=Counter((a&b).bit_count() for a,b in combinations(link,2))
    assert intersections[0]+intersections[1]+intersections[2]==comb(d,2)
    two=intersections[2];disjoint=intersections[0];w=3*d*d+6*disjoint-2*two
    eta=4*two-w;minima[d]=min(minima.get(d,eta),eta);counts[d]+=1
Q={d:3*d*d-d%2-minima[d]//3 for d in minima}
assert all(z%3==0 for z in minima.values())
assert all(Q[d+2]-Q[d+1]>=Q[d+1]-Q[d] for d in range(9,13))
for d in sorted(minima):print(d,counts[d],minima[d],Q[d])
extremal=[14]*9+[13]*3+[10]+[9]*5
assert len(extremal)==18 and sum(extremal)==220
for k in range(1,19):assert sum(extremal[:k])==min(14*k,126+13*max(0,k-9) if k>=9 else 14*k,220-9*(18-k))
q=sum(Q[d] for d in extremal)
print("maximum Q-sum",q,"minimum E",ceil((18480-q)/12))
assert (q,ceil((18480-q)/12))==(12182,525)
