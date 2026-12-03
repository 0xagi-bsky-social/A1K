"""Match saturated class neighborhoods on a marked seventeen-star to actual four-set traces."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json,sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'frontier20261120_push'/'next'))
from catalogue import physical
DEGREE=int(sys.argv[1]) if len(sys.argv)>1 else 17
ALL=(1<<DEGREE)-1

@lru_cache(None)
def traces(t):
    link=physical(DEGREE)[t]
    n=max(link).bit_length()
    covers={k:set() for k in range(DEGREE+1)}
    for r in range(5):
        for support in combinations(range(n),r):
            sites=sum(1<<i for i in support)
            dis=sum(1<<i for i,row in enumerate(link) if not sites&row)
            if dis.bit_count()<=11:covers[dis.bit_count()].add(dis)
    return covers

@lru_cache(None)
def allowed(t,size,hole,rows):
    masks=set(traces(t)[size])
    if hole:
        for m in traces(t)[size-1]:
            cells=ALL^m
            while cells:
                bit=cells&-cells
                masks.add(m|bit);cells^=bit
    exact=traces(t)[size]
    one=traces(t)[size-1]
    return tuple(sorted(m for m in masks if m in exact or
                        sum((m^(1<<j)) in one for j in range(DEGREE) if m&(1<<j))>=rows))

def signature(adj,b,a):
    cols=[i for i,v in enumerate(a) for _ in range(v)]
    data={}
    for j,row in enumerate(adj):
        m=sum(row[i]<<z for z,i in enumerate(cols))
        if m.bit_count()<2:continue
        assert a[j]==0
        hole=sum(x*y for x,y in zip(row,b))-19
        old,count=data.get(m,(1,0))
        data[m]=(min(hole,old),count+b[j])
    return tuple(sorted((m,h,count) for m,(h,count) in data.items()))

def solve(t,rows,budget):
    todo=[]
    for m,hole,count in rows:
        vals=allowed(t,m.bit_count(),hole,count)
        if not vals:return False
        todo.append((m,vals))
    todo.sort(key=lambda x:len(x[1]))
    nodes=0
    def visit(current, partitions):
        nonlocal nodes
        if not current:return True
        nodes+=1
        if nodes>budget:raise TimeoutError
        m,vs=current[0]
        for v in vs:
            splits=[(a&m,b&v,a&~m,b&~v) for a,b in partitions]
            if any(x.bit_count()!=y.bit_count() for x,y,_,_ in splits):continue
            pieces=[part for x,y,z,w in splits for part in ((x,y),(z,w)) if part[0]]
            nextrows=[]
            for q,ws in current[1:]:
                need=(q&m).bit_count()
                keep=[u for u in ws if (u&v).bit_count()==need]
                if not keep:break
                nextrows.append((q,keep))
            else:
                nextrows.sort(key=lambda x:len(x[1]))
                if visit(nextrows,pieces):return True
        return False
    try:return visit(todo,[(ALL,ALL)])
    except TimeoutError:return None

def main():
    models=json.loads((here/'vega_models.json').read_text())
    profiles=json.loads((here/f'vega_profiles_{DEGREE}.json').read_text())
    types=len(physical(DEGREE))
    count=Counter();cache={}
    for (i,mu,nu,adj,bs),ps in zip(models,profiles):
        group=Counter()
        for j,a in ps:
            sig=signature(adj,bs[j],a)
            for t in range(types):
                key=t,sig
                if key not in cache:cache[key]=solve(t,sig,2000)
                group[str(cache[key])]+=1
        print(i,mu,nu,'total',sum(group.values()),'outcomes',dict(group),flush=True)
        count.update(group)
    print('all',dict(count),'distinct shape presentations',len(cache))
if __name__=='__main__':main()
