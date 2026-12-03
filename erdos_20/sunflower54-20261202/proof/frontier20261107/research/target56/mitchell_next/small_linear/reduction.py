"""Maximum linear subfamilies in the residual 57-row problem."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'linear'))
from eight import canonical,inds,masks,sunflower

def catalogue(k):
    # B has 4k incidences; one point is saved by each meeting pair.
    max_edges=19-4*k+k*(k-1)//2
    layer=[(0,)]
    for n in range(1,k):
        out=set()
        for g in layer:
            for m in range(1<<n):
                if any(g[j]&m for j in inds(m)):continue
                t=tuple(x+((1<<n) if m>>j&1 else 0) for j,x in enumerate(g))+(m,)
                if min(x.bit_count() for x in t)+k-1-n<k-5:continue
                if sum(x.bit_count() for x in t)>2*max_edges:continue
                out.add(canonical(t))
        layer=sorted(out)
    return layer

def decode(g):
    k=len(g);h=[0]*k;b=0
    for i,j in combinations(range(k),2):
        if g[i]>>j&1:continue
        h[i]|=1<<b;h[j]|=1<<b;b+=1
    for i in range(k):
        for _ in range(4-h[i].bit_count()):
            h[i]|=1<<b;b+=1
    assert b<=19 and all(x.bit_count()==4 for x in h)
    assert all((x&y).bit_count()<=1 for x,y in combinations(h,2))
    assert not any(sunflower(*u) for u in combinations(h,3))
    return h

def edges(h):
    tests=[(x|y,x&y) for x,y in combinations(h,2)]
    for r in masks(19,4):
        if r in h or any(r&u==t for u,t in tests):continue
        touch=sum(1<<j for j,x in enumerate(h) if (x&r).bit_count()>=2)
        if touch:yield r,touch

def run(check):
    archive={}
    for k in (5,6,7):
        stats=[]
        for g in catalogue(k):
            h=decode(g);E=list(edges(h));p=Counter(t for r,t in E)
            high=max(sum(bool(r&(1<<i)) for r,t in E) for i in range(19))
            stats.append(dict(graph=list(g),core=h,columns=len(E),max_point_columns=high,
                          support=max(h).bit_length(),private=[p[1<<i] for i in range(k)]))
        print('k',k,'classes',len(stats),'columns',min(r['columns'] for r in stats),max(r['columns'] for r in stats),
              'max point pool',max(r['max_point_columns'] for r in stats),flush=True)
        archive[str(k)]=stats
    name=HERE/'boards.json'
    if check:assert archive==json.loads(name.read_text())
    else:name.write_text(json.dumps(archive,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1:]==['check'])
