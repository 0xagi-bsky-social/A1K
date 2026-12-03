"""Lift the B-singleton projections against a concrete maximal A-singleton pool."""

from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from eleven_ambient import admissible
from eleven_lp import HERE, WITNESS, bits, linear_inequalities

TRIADS=(11,52)
MODELS=[]
for line in (HERE.parent/'low_moments/independent_models.txt').read_text().splitlines():
    size,*rows=map(int,line.split())
    if size in (7,8):MODELS.append(rows)


@cache
def constraints(s):
    return linear_inequalities(s)


def placements(s,model):
    width=max(model).bit_length()
    for f in range(-1,width):
        for g in range(-1,width):
            if f==g and f>=0:continue
            mapping=[6 if i==f else 7 if i==g else 8+i for i in range(width)]
            tails=tuple(sum(1<<mapping[i] for i in bits(t)) for t in model)
            allrows=tuple(1|t for t in tails)
            if all(admissible(v,WITNESS+s+allrows[:i],0) for i,v in enumerate(allrows)):
                yield f,g,tails


def inequalities(s,a,b,tails=()):
    fixed=WITNESS+s
    ts,basegroups=constraints(s)
    cs=basegroups.copy()
    cs.append((1<<ts.index(0),0))
    for i in range(6):
        site=1<<i
        cs.append((sum(1<<j for j,t in enumerate(ts) if t&63==site),a if site&11 else b))
    for mask,k in [(11,b),(52,a)]:
        cs.append((sum(1<<j for j,t in enumerate(ts) if (t&63).bit_count()==1 and t&mask),
                  {6:24,7:19,8:16}[k]))
    # No R16 root in A when none of the hub-pair plus two leaf rows are present.
    cs.append((sum(1<<j for j,t in enumerate(ts) if t&11),22))
    if not tails:return ts,cs
    known=tuple(1|t for t in tails)
    marks=Counter(t&192 for t in tails)
    for i,t in enumerate(ts):
        if t&63==1:cs.append((1<<i,marks[t&192]))
    used=192
    for h in tails:used|=h
    sites=list(bits(used))
    subs=[sum(1<<i for i in z) for k in range(4) for z in combinations(sites,k)]
    # Each atom keeps the original trace index and the detailed B-tail trace.
    atoms=[]
    for i,t in enumerate(ts):
        v=t&63
        if v in (4,16,32):
            for u in subs:
                if u&192!=t&192 or not all(u&h for h in tails):continue
                # Add fresh placeholders only to give the test row its exact rank.
                row=v|u|sum(1<<(22+j) for j in range(3-u.bit_count()))
                if admissible(row,fixed+known,0):atoms.append((i,u,v))
        else:atoms.append((i,-1,0))
    out={}
    def put(m,c):
        if m:out[m]=min(out.get(m,100),c)
    for m,c in cs:put(sum(1<<j for j,(i,_,_) in enumerate(atoms) if m>>i&1),c)
    for u in subs:
        if u==0:continue
        k=u.bit_count()
        mask=sum(1<<j for j,(_,z,_) in enumerate(atoms) if z>=0 and z&u==u)
        put(mask,[0,16,6,2][k]-sum(h&u==u for h in fixed+known))
        if k==2:put(mask,4-sum(h&u==u for h in tails))
    return atoms,sorted(out.items())


def solve():
    from scipy.optimize import linprog
    import numpy as np
    for s in ((),(212,)):
        for a in (7,8):
            maxima=[]
            for idx,model in enumerate(MODELS):
                if len(model)!=a:continue
                best=0
                variants=0
                for f,g,tails in placements(s,model):
                    atoms,cs=inequalities(s,a,6,tails)
                    arr=np.array([[m>>i&1 for i in range(len(atoms))] for m,c in cs])
                    res=linprog(-np.ones(len(atoms)),A_ub=arr,b_ub=[c for m,c in cs])
                    assert res.success
                    best=max(best,-res.fun+len(WITNESS)+len(s))
                    variants+=1
                print(s,a,idx,variants,best,flush=True)
                maxima.append(best)
            print('max',s,a,max(maxima),flush=True)


if __name__=='__main__':solve()
