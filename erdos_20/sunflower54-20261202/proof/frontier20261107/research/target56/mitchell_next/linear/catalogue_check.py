"""Independent eight-row graph census by fixing a maximum-degree vertex."""
from itertools import combinations,product
from functools import cache
import json
from eight import HERE,inds

def isomorphic(g,h):
    # Match rows sequentially. Every later assignment checks adjacency to all old rows.
    def visit(i,selected,left):
        if i==8:return True
        for j in left:
            if h[j].bit_count()!=g[i].bit_count():continue
            if all((h[j]>>k&1)==(g[i]>>a&1) for a,k in enumerate(selected)) and visit(i+1,selected+(j,),left-{j}):return True
        return False
    return visit(0,(),set(range(8)))

def independent():
    types=[];totals=[]
    for d in (3,4,5):
        D=list(range(1,d+1));rest=tuple(range(d+1,8))
        count=0
        for E in range(1<<(len(rest)*(len(rest)-1)//2)):
            base=[0]*8
            for j in D:base[0]|=1<<j;base[j]|=1
            for k,(a,b) in enumerate(combinations(rest,2)):
                if E>>k&1:base[a]|=1<<b;base[b]|=1<<a
            if any(base[a]&base[b] for a in rest for b in rest if base[a]>>b&1):continue
            # Each neighbor needs at least two additional edges after its edge to 0.
            opts=[s for z in range(2,min(d-1,len(rest))+1) for T in combinations(rest,z)
                  if not any(base[a]>>b&1 for a,b in combinations(T,2)) for s in [sum(1<<a for a in T)]]
            for nbrs in product(opts,repeat=d):
                rows=base[:]
                for j,x in zip(D,nbrs):
                    rows[j]|=x
                    for b in inds(x):rows[b]|=1<<j
                deg=[r.bit_count() for r in rows]
                if not all(3<=j<=d for j in deg) or sum(deg)>30:continue
                count+=1
                if not any(isomorphic(rows,g) for g in types):types.append(rows)
        totals.append(count)
    recorded=[g for g,*_ in json.loads((HERE/'eight.json').read_text())]
    assert len(types)==len(recorded)==7
    assert all(sum(isomorphic(g,t) for t in types)==1 for g in recorded)
    print('maximum-degree-marked labelled boards',totals,'isomorphism types',len(types))
if __name__=='__main__':independent()
