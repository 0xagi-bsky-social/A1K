"""Give an explicit point isomorphism for each known p-slice of a twenty-shore."""
from pathlib import Path
from functools import cache
from itertools import permutations,product
import sys
from coverage import here,b18
from row_consistency import all_roots
from math import prod,factorial
from collections import defaultdict,Counter

@cache
def canonical(rows):
    sites=sorted({v for r in rows for v in range(17) if r>>v&1});col={v:0 for v in sites}
    for r in range(len(sites)):
        rowcol={e:tuple(sorted(col[v] for v in sites if e>>v&1)) for e in rows}
        rep={v:(col[v],tuple(sorted(rowcol[e] for e in rows if e>>v&1))) for v in sites}
        palette=sorted(set(rep.values()));nc={v:palette.index(rep[v]) for v in sites}
        if nc==col:break
        col=nc
    groups=[[v for v in sites if col[v]==c] for c in sorted(set(col.values()))]
    best=None
    for perms in product(*(permutations(g) for g in groups)):
        seq=tuple(v for group in perms for v in group);idx={v:1<<j for j,v in enumerate(seq)}
        canon=tuple(sorted(sum(idx[v] for v in sites if r>>v&1) for r in rows))
        if best is None or canon<best[0]:best=(canon,seq)
    return best

def run(k):
    roots=all_roots();types={};data=[]
    for i,K in enumerate(roots):
        for l in (here/f'mate_bound_{i}.txt').open():
            s,n,u=map(int,l.split())
            if n!=k or u<19:continue
            H=tuple(sorted(r for r in K if not r&s));core,path=canonical(H)
            if core not in types:types[core]=len(types)
            data.append((i,s,types[core],len(path),*path))
    p=here/f'pointslices19_{k}.txt';p.write_text(''.join(' '.join(map(str,r))+'\n' for r in data))
    p=here/f'shapes19_{k}.txt';p.write_text(''.join(' '.join(map(str,[k,*r]))+'\n' for r in types))
    print(k,'slices',len(data),'shape types',len(types),'by ID',Counter(r[2] for r in data),flush=True)
if __name__=='__main__':
    for v in sys.argv[1:]:run(int(v))
