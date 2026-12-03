"""Independent exact mixed-trace test of the terminal two-deletion adjacent board."""
from pathlib import Path
from itertools import combinations,product
from collections import Counter
import json
H=Path(__file__).resolve().parent;OLD=H.parent.parent/'frontier20261107/research/target56/two_large_roots'
def mask(xs):return sum(1<<i for i in xs)
def sf(a,b,c):return a&b==a&c==b&c

def census(bid,orientation,ip,iq,lost,required):
    n,*b=map(int,(OLD/'adjacent_domains.txt').read_text().splitlines()[bid].split());design=int((OLD/'p10_shapes.txt').read_text().splitlines()[orientation]);faces=[tuple(map(int,s)) for s in '012 015 023 034 045 124 134 135 235 245'.split()]
    def image(labels):return [mask(labels[i] for i in f) for f in faces]
    near=image([20,*range(5)]);shared=[(t^(1<<20))|(3<<30) for t in near if t>>20];small=[t for t in near if not t>>20];A=small+image(list(range(5,11)));B=small+[mask(x) for j,x in enumerate(combinations(b,3)) if design>>j&1]
    A=[x|(1<<30) for j,x in enumerate(A) if j+1!=ip];B=[x|(1<<31) for j,x in enumerate(B) if not iq>>j&1];fixed=A+B+[x for j,x in enumerate(shared) if j!=lost];assert not any(sf(*u) for u in combinations(fixed,3))
    pool=[];bounds={}
    for k in range(5):
        for z in combinations(range(n),k):
            t=mask(z);ub=[100000,20,6,2,1][k]-sum((r&t)==t for r in fixed);bounds[t]=ub
            if any(sf(x,y,t) for x,y in combinations(fixed,2)) or ub<=0:continue
            assert t;pool.extend([t]*ub)
    # A trace with four sites is the complete row. One such trace fixes any pairwise intersection;
    # at least two such traces therefore fix all three intersections of a candidate triple.
    required-=len(fixed);nodes=0
    def can_add(t,selected):
        for u in selected:
            if max(u.bit_count(),t.bit_count())==4 and any(sf(u,t,r) for r in fixed):return False
        if any(sum(q.bit_count()==4 for q in (t,u,v))>=2 and sf(t,u,v) for u,v in combinations(selected,2)):return False
        for k in range(1,4):
            for ids in combinations([i for i in range(n) if t>>i&1],k):
                r=mask(ids)
                if sum((q&r)==r for q in selected)>=bounds[r]:return False
        return True
    def extend(chosen,rest):
        nonlocal nodes
        nodes+=1
        if len(chosen)>=required:return True
        if len(chosen)+len(rest)<required:return False
        t,*tail=rest
        if can_add(t,chosen):
            z=chosen+[t];permitted=[u for u in tail if can_add(u,z)]
            if extend(z,permitted):return True
        return extend(chosen,tail)
    exists=extend([],pool);return dict(marked=len(fixed),required=required,trace_slots=len(pool),nodes=nodes,completion=exists)
if __name__=='__main__':
    res=census(6,4,0,6,-1,55);print(json.dumps(res));assert res['completion'] is False
