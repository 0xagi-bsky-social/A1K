"""Verify rational integral upper certificates for extensions of actual disjoint neighborhoods."""
import json,sys
from itertools import combinations
from pathlib import Path
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parents[1]/'frontier20261120_push/extern'))
from clp_price import find
def sf(x,y,z):return x&y==x&z==y&z
def compress(family):
    s=0
    for e in family:s|=e
    cols=[1<<i for i in range(s.bit_length()) if s>>i&1]
    return [sum(1<<j for j,c in enumerate(cols) if c&e) for e in family],len(cols)

def dual_bound(groups,m):
    keys=list(groups)+[(j,) for j in range(m)]
    right=[groups[t] for t in groups]+[1]*m
    if not m:return {'candidates':0,'cap':0}
    scale,weights=find(m,[(set(k),b) for k,b in zip(keys,right)])
    coverage=[0]*m;numerator=0
    for i,value in weights:
        assert value>=0
        numerator+=right[i]*value
        for j in keys[i]:coverage[j]+=value
    numerator+=sum(max(0,scale-v) for v in coverage)
    return {'candidates':m,'cap':numerator//scale,'numerator':numerator,'denominator':scale,
            'weights':[(keys[k],right[k],v)for k,v in weights],'cap_hits':sum(v<scale for v in coverage)}

def price(H,ambient,member,graph):
    H,s=compress(H);n=len(H);R=15<<s;fixed=H+[R]
    assert s<=ambient-4 and n in (18,19)
    every=[sum(1<<i for i in c) for c in combinations(range(ambient),4)]
    high=sum(1<<i for i in range(ambient) if sum(bool(a>>i&1) for a in fixed)==member)
    forbidden=set()
    for a,b in combinations(fixed,2):
        core=a&b;size=core.bit_count()
        extra=[i for i in range(ambient) if (a|b)>>i&1==0]
        for more in combinations(extra,4-size):forbidden.add(core|sum(1<<i for i in more))
    cand=[x for x in every if x&R and x!=R and not(x&high) and x not in forbidden]
    m=len(cand);groups={}
    def add(ix,b):
        if not ix or b>=len(ix):return
        key=tuple(sorted(ix));groups[key]=min(groups.get(key,b),b)
    for k,cap in [(1,member),(2,6),(3,2)]:
        for c in combinations(range(ambient),k):
            t=sum(1<<i for i in c);add([j for j,x in enumerate(cand) if (x&t)==t],cap-sum((a&t)==t for a in fixed))
    for a in fixed:add([j for j,x in enumerate(cand) if not(x&a)],graph-sum(not(a&b)for b in fixed))
    add([j for j,x in enumerate(cand) if all(x&a for a in H)],2 if n==19 else 5)
    for a in fixed:
        t=(a-1)&a
        while t:
            cap=(10,3,1)[t.bit_count()-1]-sum((b&a)==t for b in fixed)
            add([j for j,x in enumerate(cand) if (x&a)==t],cap)
            t=(t-1)&a
    initial=dual_bound(groups,m)
    if initial['cap']<54-n:return initial
    # A pair of candidates completing a fixed row to a sunflower cannot both occur.
    graphconf=[set()for _ in cand]
    in_all={}
    fixedcols=[sum(1<<k for k,a in enumerate(fixed) if a>>i&1) for i in range(ambient)]
    for k,h in enumerate(fixed):
        t=h
        while True:
            in_all[t]=in_all.get(t,0)|(1<<k)
            if not t:break
            t=(t-1)&h
    for j,x in enumerate(cand):
        for i in range(j):
            y=cand[i];shared=in_all.get(x&y,0);different=x^y
            while shared and different:
                low=different&-different;shared &= ~fixedcols[low.bit_length()-1];different^=low
            if shared:graphconf[j].add(i);graphconf[i].add(j)
    confmask=[sum(1<<j for j in neigh) for neigh in graphconf]
    for i,neighbors in enumerate(graphconf):
        for order in [sorted(neighbors,key=lambda j:(-len(graphconf[j]),j)),sorted(neighbors)]:
            keep=[i];eligible=confmask[i]
            for j in order:
                if (eligible>>j)&1:keep.append(j);eligible&=confmask[j]
            add(keep,1)
    first=dual_bound(groups,m)
    if first['cap']<54-n:return first
    if member==16:
        for sites in combinations(range(ambient),2):
            t=sum(1<<i for i in sites)
            cap=31-sum((b&t).bit_count() for b in fixed)
            add([j for j,x in enumerate(cand) if x&t],cap)
    miss=[sum(1<<i for i,h in enumerate(H) if not(x&h)) for x in cand]
    closeorder=sorted(range(m),key=lambda i:(miss[i].bit_count(),-len(graphconf[i]),i))
    candidate_columns=[sum(1<<j for j,a in enumerate(cand) if a>>i&1) for i in range(ambient)]
    forced=[]
    for j,x in enumerate(cand):
        bits=confmask[j]
        for k in range(ambient):
            if x>>k&1:bits |= candidate_columns[k]
        forced.append(bits)
    for i in range(m):
        chosen=[i];missed=miss[i];available=forced[i]
        for j in closeorder:
            if i!=j and available>>j&1:
                chosen.append(j);missed|=miss[j];available&=forced[j]
        add(chosen,min(19,20-n+missed.bit_count()))
    return dual_bound(groups,m)

if __name__=='__main__':
    ambient,member,graph=map(int,sys.argv[1:4])
    for line in sys.stdin:
        if not line.startswith('open '):continue
        w=line.split();H=list(map(int,w[3:]));r=price(H,ambient,member,graph)
        print(json.dumps({'root':int(w[2]),'H':H,'required':54-len(H),**r}),flush=True)
