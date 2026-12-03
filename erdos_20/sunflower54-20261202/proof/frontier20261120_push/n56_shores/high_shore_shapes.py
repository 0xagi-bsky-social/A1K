"""Intrinsic intersecting nineteen/twenty completions of a point-link of size fifteen or sixteen."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
ROOT=Path(__file__).resolve().parent

def masks(n,k):
    for a in combinations(range(n),k):yield sum(1<<i for i in a)

def run():
    out=[]
    for d in (15,16):
        counts=Counter()
        for source in (ROOT.parent/'stars',ROOT/'with_nine'):
            for i,line in enumerate((source/f'eligible_{d}.txt').read_text().splitlines()):
                triples=list(map(int,line.split()));n=max(triples).bit_length()
                intersection=lambda a:all(a&t for t in triples)
                # A four-set containing a site outside this support leaves a
                # transversal of at most three inside it.
                if any(intersection(a) for a in masks(n,3)):
                    print('three point transversal',source.name,d,i);counts['small_transversal']+=1;continue
                pool=[a for a in masks(n,4) if intersection(a)]
                star=[x|(1<<n) for x in triples];counts['links']+=1
                for h in (19,20):
                    for Y in combinations(pool,h-d):
                        if any(not(a&b) for a,b in combinations(Y,2)):continue
                        if any(a&b==b&c==a&c for a,b,c in combinations(star+list(Y),3)):continue
                        counts[h]+=1;out.append([h,d,source.name,i,n+1,star+list(Y)])
        print('degree',d,dict(counts),flush=True)
    (ROOT/'high_shore_shapes.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run()
