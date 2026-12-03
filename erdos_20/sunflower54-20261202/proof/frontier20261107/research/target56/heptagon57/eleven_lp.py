"""Exact integer duals or an explicit remaining case for each eight-site board."""

import json, sys
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from eleven_ambient import WITNESS, admissible, all_cliques, bits, matching_permutations, permute

HERE=Path(__file__).resolve().parent


def models():
    internal=tuple(x for x in range(256) if x.bit_count()==4 and admissible(x,WITNESS,0))
    autos=list(matching_permutations(WITNESS,WITNESS))
    for k in range(len(internal)+1):
        seen=set()
        for s in combinations(internal,k):
            if s in seen: continue
            seen.update(tuple(sorted(permute(x,p) for x in s)) for p in autos)
            if all(admissible(x, WITNESS+s[:i], 0) for i,x in enumerate(s)):
                yield s


def linear_inequalities(s):
    fixed=WITNESS+s
    ts=[t for t in range(256) if t.bit_count()<=3 and admissible(t,fixed,0)]
    # The empty trace fails exactly when two fixed rows are disjoint.
    hit=[sum(1<<i for i,h in enumerate(fixed) if h&t) for t in ts]
    full=(1<<len(fixed))-1
    groups={}
    def put(sel, cap):
        if sel: groups[sel]=min(groups.get(sel,999),cap)
    def group(pred,cap):put(sum(1<<i for i,t in enumerate(ts) if pred(t)),cap)
    for u in range(1,256):
        if u.bit_count()<=3:
            group(lambda t:u&t==u,(0,16,6,2)[u.bit_count()]-sum(u&h==u for h in fixed))
    for h in fixed:
        group(lambda t:bool(t&h),44-sum(bool(g&h) for g in fixed))
        # Singleton caps are the standing bound after excluding P9. Exact pair
        # and triple caps use intersecting residues with the known row.
        for u in [0]+[z for z in range(1,256) if z&h==z and z!=h]:
            group(lambda t:t&h==u,[20,8,3,1][u.bit_count()]-
                  sum(g!=h and g&h==u for g in fixed))
    for i,t in enumerate(ts):
        if t and any(t&h==t for h in fixed):
            put(1<<i,[0,8,3,1][t.bit_count()])

    # An exterior clique and a mutually compatible subfamily of known rows
    # may be joined whenever the lower intersection size is guaranteed.
    def intersect_groups(required, capacity, point=0):
        eligible=[i for i,t in enumerate(ts) if (not point or t&point) and
                  ((required==1 and t==0) or t.bit_count()>=required)]
        def inter(i,j):
            return ((ts[i]&ts[j]).bit_count()>=required or
                    (required==1 and (full & ~(hit[i]|hit[j]))!=0))
        exterior_graph=[sum(1<<j for j,v in enumerate(eligible) if i!=j and inter(u,v))
                        for i,u in enumerate(eligible)]
        known=[h for h in fixed if not point or h&point]
        kg=[sum(1<<j for j,v in enumerate(known) if i!=j and (u&v).bit_count()>=required)
            for i,u in enumerate(known)]
        known_cliques=list(all_cliques(kg))
        known_hit=[sum(1<<j for j,h in enumerate(known) if (ts[v]&h).bit_count()>=required)
                   for v in eligible]
        opts=set(known_hit)
        opts.update(u&v for u,v in combinations(known_hit,2))
        opts.add(0)
        for X in all_cliques(exterior_graph):
            for knownset in opts:
                subt=[i for i in bits(X) if known_hit[i]&knownset==knownset]
                if not subt:continue
                p=sum(1<<eligible[i] for i in subt)
                charge=max((k&knownset).bit_count() for k in known_cliques)
                put(p,capacity-charge)
    intersect_groups(1,20)
    intersect_groups(2,11)
    for bit in range(8):intersect_groups(2,8,1<<bit)
    return ts,sorted(groups.items())


def run():
    import numpy as np
    from scipy.optimize import linprog
    certificates=[]
    for s in models():
        ts,groups=linear_inequalities(s)
        if not ts:
            certificates.append(dict(added=s,scale=1,terms=[],upper=len(WITNESS)+len(s)))
            continue
        a=np.array([[int(m>>i&1) for i in range(len(ts))] for m,b in groups])
        b=np.array([b for m,b in groups])
        res=linprog(-np.ones(len(ts)),A_ub=a,b_ub=b,bounds=(0,None),method='highs')
        assert res.success
        dual=[Fraction(max(0,-float(q))).limit_denominator(10000) for q in res.ineqlin.marginals]
        scale=lcm(*(q.denominator for q in dual))
        terms=[(m,int(y*scale)) for (m,b),y in zip(groups,dual) if y]
        weights=dict(terms)
        assert all(sum(w for m,w in terms if m>>i&1)>=scale for i in range(len(ts)))
        cost=sum(b*weights.get(m,0) for m,b in groups)
        value=len(WITNESS)+len(s)+cost//scale
        certificates.append(dict(added=s,scale=scale,terms=terms,upper=value))
        print(s,value,flush=True)
    (HERE/'eleven_certificates.json').write_text(json.dumps(certificates,indent=1)+'\n')


def verify():
    data=json.loads((HERE/'eleven_certificates.json').read_text())
    assert [tuple(row['added']) for row in data]==list(models())
    for row in data:
        s=tuple(row['added'])
        ts,groups=linear_inequalities(s)
        terms=row['terms'];scale=row['scale']
        cost=dict(groups)
        assert isinstance(scale,int) and scale>0
        assert all(m in cost and isinstance(y,int) and y>0 for m,y in terms)
        assert all(sum(y for m,y in terms if m>>i&1)>=scale for i in range(len(ts)))
        assert row['upper']==len(WITNESS)+len(s)+sum(cost[m]*y for m,y in terms)//scale
    print('verified',len(data),'bounds; max',max(r['upper'] for r in data))


if __name__=='__main__':
    if sys.argv[1:] == ['verify']:verify()
    else:run()
