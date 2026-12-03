"""Inherit universal noncooccurring trace caps from all row deletions 18 -> 17."""
from pathlib import Path
import sys
H=Path(__file__).resolve().parent;BASE=H.parent
sys.path.insert(0,str(BASE))
from catalogue_domains import components,orbit,old,fileints
def signature(f):
    blocks=components(f)
    return tuple(sorted((len(e),len(v),min(orbit(e)[0])) for v,e in blocks))
def run():
    types={signature(tuple(map(int,s.split()))):i for i,s in enumerate((old/'eligible_17.txt').read_text().splitlines())}
    assert len(types)==11
    induced=[]
    for j in range(4):
        ff=fileints(BASE/f'first_{j}.txt')
        subs={types[signature(ff[:i]+ff[i+1:])] for i in range(18)}
        induced.append(subs);print('eighteen type',j,'seventeen isomorphism types under one row deletion',sorted(subs))
    hard=[]
    for a in range(37):
        bounds=[fileints(BASE/'sixteen17'/f'multiverify_{a}_{b}.log')[6] for b in range(11)]
        row=[min(bounds[b] for b in choices) for choices in induced]
        print('sixteen',a,'outsider ceilings',row)
        hard.extend((a,j,row[j]) for j in range(4) if row[j]>=21)
    print('noncooccurring cells requiring additional proof',hard)
if __name__=='__main__':run()
