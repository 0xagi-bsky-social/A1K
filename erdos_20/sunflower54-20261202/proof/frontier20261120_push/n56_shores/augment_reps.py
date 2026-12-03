"""Quotient named intersecting completions by verified permutations of the marked link."""
from pathlib import Path
from functools import cache
from collections import defaultdict,Counter
from itertools import groupby
import sys,json
from high_shore_prices import autos
ROOT=Path(__file__).resolve().parent

def canonical(Y,n,g):
    external=defaultdict(list);full=[]
    for y in Y:
        name=y>>n
        word=g[y&((1<<n)-1)]
        if name:external[name].append(word)
        else:full.append(word)
    blocks=sorted(tuple(sorted(words)) for words in external.values())
    for i,words in enumerate(blocks):full.extend(v|(1<<(n+1+i)) for v in words)
    return tuple(sorted(full))

def generate(k,h,prefix="augment"):
    links=[list(map(int,s.split())) for s in (ROOT.parent/'next'/'rank3'/f'eligible_{k}.txt').read_text().splitlines()]
    raw=ROOT/f'{prefix}_{k}_{h}.txt';path=ROOT/f'{prefix}_{k}_{h}_reps.jsonl';nraw=0;nr=0
    with raw.open() as src,path.open('w') as out:
        rows=(list(map(int,s.split())) for s in src)
        for idx,vals in groupby(rows,key=lambda x:x[0]):
            Y=[tuple(e[2:]) for e in vals];idx=int(idx);F=links[idx];n=max(F).bit_length();first=(1<<n)-1
            inner={v&first for y in Y for v in y};identity={a:a for a in inner}
            srcset={canonical(y,n,identity) for y in Y};nraw+=len(Y)
            seen=set();images=[{a:sum(1<<g[j] for j in range(n) if a>>j&1) for a in inner} for g in autos(F)]
            for y in sorted(srcset):
                if y in seen:continue
                orbit={canonical(y,n,g) for g in images};assert orbit<=srcset
                seen.update(orbit);nr+=1
                H=[x|(1<<n) for x in F]+list(y)
                out.write(json.dumps([idx,H],separators=(',',':'))+'\n')
            assert seen==srcset
    print(k,h,'raw',nraw,'orbits',nr,flush=True)
if __name__=='__main__':generate(int(sys.argv[1]),int(sys.argv[2]),*sys.argv[3:])
