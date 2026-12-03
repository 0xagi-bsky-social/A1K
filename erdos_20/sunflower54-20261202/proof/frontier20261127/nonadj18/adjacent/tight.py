"""Construct trace incidence and intersecting-subfamily constraints for each surviving forced pair."""
from pathlib import Path
from itertools import combinations
from functools import cache,lru_cache
from collections import Counter
from fractions import Fraction
import json,sys
H=Path(__file__).resolve().parent
TARGET=18
def arr(f):return list(map(int,f.read_text().split()))
def bt(x):return 1<<x
def un(it):return sum(bt(i) for i in it)
def faces(m,sites):return [un(t) for i,t in enumerate(combinations(sites,3)) if m>>i&1]
@cache
def by_n(n):return tuple(un(t) for k in range(5) for t in combinations(range(n),k))
@cache
def files(label,far):
    D=H/label
    return arr(D/'shared'),arr(D/'fixed'),[tuple(map(int,row.split())) for row in (D/'boards').read_text().splitlines()],arr(D/'near'),arr(H.parent/f'orient_{far}.txt')
@cache
def forced(label,far,near_n,b,j,l):
    shared,pp,boards,near,far_patterns=files(label,far)
    n,*board=boards[b]
    kk=faces(near[j],board[:near_n])+faces(far_patterns[l],board[near_n:])
    assert len(kk)+len(shared)==TARGET
    return n,tuple(pp),tuple(kk),tuple(shared)
@lru_cache(100000)
def admiss(n,first,b):
    traces=by_n(n)
    sub=tuple((a&b,a^b) for a in first)
    return {t for t in traces if all(t&c!=c or t&d for c,d in sub)}
def build(label,far,near_n,b,j,l):
    n,pp,qq,ss=forced(label,far,near_n,b,j,l)
    good=set(by_n(n))
    for edge in qq:good.intersection_update(admiss(n,pp,edge))
    assert 0 not in good
    all_=[x|bt(25) for x in pp]+[x|bt(26) for x in qq]+[x|bt(25)|bt(26) for x in ss]
    k=len(ss);goal=55-len(all_)
    def cap(t):
        return 1 if t.bit_count()==4 else {1:18,2:6,3:2}[t.bit_count()]-sum(x&t==t for x in all_)
    T=sorted(t for t in good if cap(t)>0)
    c=[cap(t) for t in T]
    N=len(T);pool={}
    def add(cols,rhs):
        if cols and rhs<sum(c[i] for i in cols):
            pool[cols]=min(rhs,pool.get(cols,rhs))
    for i,t in enumerate(T):pool[(i,)]=c[i]
    for t in set(v for t in T for k in range(1,min(t.bit_count(),3)+1) for v in (un(e) for e in combinations([i for i in range(n) if t>>i&1],k))):
        add(tuple(i for i,x in enumerate(T) if x&t==t),cap(t))
    for f in all_:
        cols=tuple(i for i,t in enumerate(T) if not t&f)
        add(cols,20-sum(not f&e for e in all_))
    # Any guaranteed clique of traces that meets all members of a forced clique can be charged to the same intersecting capacity.
    fo=tuple(all_)
    guaranteed=tuple(list(fo)+T)
    for ordered in (range(len(guaranteed)),reversed(range(len(guaranteed)))):
        order=tuple(ordered)
        for seed in range(len(guaranteed)):
            clique=[seed]
            for m in order:
                if m!=seed and all(guaranteed[m]&guaranteed[x] for x in clique):clique.append(m)
            cols=tuple(sorted(x-len(fo) for x in clique if x>=len(fo)))
            add(cols,20-sum(x<len(fo) for x in clique))
    return T,c,pool,goal
def cert(T,c,pool,goal):
    import numpy as np
    from scipy.optimize import linprog
    n=len(T)
    cols=sorted(pool);C=np.zeros((len(cols),n))
    for i,e in enumerate(cols):C[i,list(e)]=1
    rhs=[pool[e] for e in cols]
    res=linprog([-1]*n,A_ub=C,b_ub=rhs,bounds=(0,None),method='highs')
    assert res.success,res.message
    denominator=10000
    pr=[max(0,round(-float(v)*denominator)) for v in res.ineqlin.marginals]
    cover=[0]*n
    for e,v in zip(cols,pr):
        for j in e:cover[j]+=v
    where={e:j for j,e in enumerate(cols)}
    for j in range(n):
        if cover[j]<denominator:pr[where[(j,)]]+=denominator-cover[j]
    cost=sum(a*b for a,b in zip(rhs,pr))
    return cost,denominator,[[list(e),v] for e,v in zip(cols,pr) if v],len(cols)
def main():
    for item in (H/'tasks.txt').read_text().splitlines():
        label,far,near_n,far_n=item.split();D=H/label
        if len(sys.argv)>1 and label not in sys.argv[1:]:continue
        cases=[tuple(map(int,row.split()[1:])) for row in (D/'results.log').read_text().splitlines() if row.startswith('open ')]
        if not cases:continue
        closed=0;rem=0
        with (D/'tight.jsonl').open('w') as out:
            for b,j,l,ub in cases:
                T,c,pool,goal=build(label,far,int(near_n),b,j,l)
                cost,den,proof,count=cert(T,c,pool,goal)
                obj={'case':[b,j,l],'goal':goal,'cost':cost,'den':den}
                if cost<goal*den:obj['prices']=proof;closed+=1
                else:rem+=1
                print(json.dumps(obj,separators=(',',':')),file=out)
        print(label,len(cases),'closed',closed,'remain',rem,flush=True)
if __name__=='__main__':main()
