"""Enumerate every two-occurrence point and both residual pair multiplicities in each complete degree-17 star."""
from pathlib import Path
from collections import Counter
from itertools import combinations
H=Path(__file__).resolve().parent
def name(m):return tuple(i for i in range(m.bit_length()) if m>>i&1)
def scan(F):
    rows=[set(name(r)) for r in F];ans=[]
    for x in set().union(*rows):
        residual=[sorted(s-{x}) for s in rows if x in s]
        if len(residual)!=2:continue
        overlaps=len(set.intersection(*(set(r) for r in residual)))
        counts=tuple(sorted(sum(set(r)<=t for t in rows) for r in residual))
        ans.append((x,overlaps,counts))
    return ans
def main():
    a=[tuple(map(int,(H.parent/f'first_{j}.txt').read_text().split())) for j in range(11)]
    p=H.parents[2]/'frontier20261120_push/next/nine/eligible_17.txt'
    rows=[tuple(map(int,l.split())) for l in p.read_text().splitlines()];assert len(rows)==len(a)==11
    summary=[]
    for j,(f,g) in enumerate(zip(a,rows,strict=True)):
        t=scan(f);u=scan(g);assert Counter((v,w) for _,v,w in t)==Counter((v,w) for _,v,w in u)
        print(j,'literal representative',t,'independently labeled physical catalogue',u);summary+=t
    c=Counter((i,p) for _,i,p in summary);assert c=={(0,(1,2)):1,(0,(2,2)):1,(1,(2,2)):1}
    print('Sites with two incident triples, disjoint residual pairs and both pair multiplicities one:',c[0,(1,1)])
if __name__=='__main__':main()
