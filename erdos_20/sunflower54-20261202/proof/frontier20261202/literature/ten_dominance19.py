"""Degree-ten minimum link weight and the small transversal facts for its unique minimizer."""
from collections import Counter
from itertools import combinations
from pathlib import Path
p=Path(__file__).resolve().parent
catalogue=p.parents[1]/'frontier20261120_push/next/all_links.txt'
weights=Counter();minimum=[]
for l in catalogue.open():
    d,*K=map(int,l.split())
    if d!=10:continue
    t=Counter((a&b).bit_count() for a,b in combinations(K,2))
    w=300+6*t[0]-2*t[2]
    weights[w]+=1
    if w<=270:minimum.append(K)
assert min(weights)==270 and len(minimum)==1
K=set(minimum[0]);all6=(1<<6)-1
assert all(len([k for k in K if k&(1<<q)])==5 for q in range(6))
assert all(a&b for a,b in combinations(K,2))
covers={a for a in range(64) if all(a&k for k in K)}
assert {a for a in covers if a.bit_count()<=3}==K
assert all(sum(k&a==k for k in K)==2 for a in range(64) if a.bit_count()==4)
for q in range(6):
    satellites=0
    for T in K:
        if T&(1<<q):satellites |= T^(1<<q)
    assert satellites==all6^(1<<q)
print('classes',sum(weights.values()),'weight minimum',min(weights),'unique minimizer',sorted(K))
print('minimum covers are its ten triples; pairs intersect; every four of six contains exactly two triples')
