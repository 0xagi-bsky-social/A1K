"""Verify first-star shapes and every labeled support assignment by exact orbit weights."""
from pathlib import Path
from math import comb
from collections import Counter
from functools import cache
import sys
H=Path(__file__).resolve().parent
sys.path[:0]=[str(H.parent/'adjacent17'),str(H.parent)]
from catalogue_domains import orbit,components,fileints,old
def main():
    counts=Counter()
    for k,line in enumerate((old/'eligible_17.txt').read_text().splitlines()):
        p=components(map(int,line.split()));first=components(fileints(H/f'first_{k}.txt'))
        assert [orbit(e)[0] for _,e in p]==[orbit(e)[0] for _,e in first]
        names=(H.parent/'shapes17.txt').read_text().splitlines()[k].split()
        for name,(_,e) in zip(names,first):
            assert orbit(e)[0]==set(fileints(H/f'orient_{name}.txt'))
        groups=[orbit(e)[1] for _,e in first]
        def table(group):
            @cache
            def repr_weight(w):
                ws={tuple(w[j] for j in pi) for pi in group}
                return min(ws),len(ws)
            return repr_weight
        lookup=[table(g) for g in groups]
        n=sum(len(s) for s,_ in first)
        for b in (6,7):
            weight=Counter();seen=set()
            for line in (H/f'boards_{k}_{b}.txt').read_text().splitlines():
                v,*labs=map(int,line.split());a,c=labs[:6],labs[6:]
                assert len(c)==b and len(labs)==len(set(labs)) and set(range(n))|set(labs)==set(range(v))
                w=tuple(int(i in a)+2*int(i in c) for i in range(n))
                h,j=[f(tuple(w[x] for x in sites)) for f,(sites,_) in zip(lookup,first)]
                key=h[0],j[0];assert key not in seen;seen.add(key);weight[w.count(1),w.count(2)]+=h[1]*j[1]
            assert weight=={(x,y):comb(n,x)*comb(n-x,y) for x in range(7) for y in range(b+1) if x+y<=n}
            counts['domains']+=1;counts['orbit_boards']+=len(seen)
    print(dict(counts))
if __name__=='__main__':main()
