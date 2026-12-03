"""Represent every full large point link attached to the marked eight and its witness."""
from collections import Counter
from itertools import permutations,product
from functools import cache
from pathlib import Path
from star_patterns import models
ROOT=Path(__file__).resolve().parent
def indices(x):return [j for j in range(x.bit_length()) if x>>j&1]
def image(r,mp):return sum(1<<mp[j] for j in indices(r))
def send_to(src,dst):
    S=set(i for r in src for i in indices(r));D=set(i for r in dst for i in indices(r))
    a=Counter(i for r in src for i in indices(r));b=Counter(i for r in dst for i in indices(r))
    if sorted(a.values())!=sorted(b.values()):return None
    degrees=sorted(set(a.values()))
    domains=[tuple(sorted(i for i in S if a[i]==q)) for q in degrees]
    targets=[tuple(sorted(i for i in D if b[i]==q)) for q in degrees]
    for parts in product(*(permutations(t) for t in targets)):
        mp=dict(zip((i for p in domains for i in p),(i for p in parts for i in p)))
        if {image(r,mp) for r in src}==set(dst):return mp
    return None
@cache
def completions(index,n):
    A=models[8][index];na=max(A).bit_length();a=tuple(range(na,na+3));y=na+3
    anchor=sum(1<<i for i in a);ans=set();seeds=set()
    for d in [15,16]:
        for model,l in enumerate((ROOT.parent/'stars'/f'eligible_{d}.txt').read_text().splitlines()):
            f=list(map(int,l.split()))
            for wr in f:
                eig=[r for r in f if not r&wr]
                if len(eig)!=8:continue
                mp=send_to(eig,A)
                if mp is None:continue
                mp.update(zip(indices(wr),a))
                left=sorted({j for r in f for j in indices(r)}-mp.keys())
                if len(left)>n-y-1:continue
                mp.update(zip(left,range(y+1,y+1+len(left))))
                others=tuple(sorted((1<<y)|image(r,mp) for r in f if r!=wr and r not in eig))
                assert len(others)==d-9 and all(z&anchor for z in others)
                ans.add(others);seeds.add((d,model))
    return sorted(ans),sorted(seeds)
if __name__=='__main__':
    for i in range(3):
        cs,models_used=completions(i,18)
        print(i,'labelled representatives',len(cs),'unrooted degree/model',len(models_used),models_used)
