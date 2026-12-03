"""Try a greedy integer cover before asking the fractional solver, and cache valid receipts."""
import json
from domains17 import H
import tight
tight.H=H;tight.TARGET=17
from functools import lru_cache
from leaf_replay import by_n,condition
# Specialization preserves rank, completeness, and all of the solver's valid inequalities.
def cover(pool,c,goal):
    remaining=set(range(len(c)));chosen=[]
    while remaining:
        picks=[(sum(c[j] for j in ids if j in remaining)-rhs,ids,rhs) for ids,rhs in pool.items() if len(ids)>1]
        if not picks:break
        gain,ids,rhs=max(picks)
        if gain<=0:break
        chosen.append((ids,rhs));remaining.difference_update(ids)
    chosen.extend(((i,),pool[(i,)]) for i in sorted(remaining))
    cost=sum(v for _,v in chosen)
    return (cost,1,[[list(ids),1] for ids,_ in chosen],len(pool)) if cost<goal else None
@lru_cache(maxsize=100000)
def compatible(n,first,b):
    traces,whole,_=by_n(n)
    for a in first:whole&=~(condition(n,a&b,True)&condition(n,a^b,False))
    return whole
def solve(label,far,nn,b,j,l):
    n,pp,qq,ss=tight.forced(label,far,nn,b,j,l)
    tr,bitmap,_=by_n(n)
    for edge in qq:bitmap&=compatible(n,pp,edge)
    assert not bitmap&1
    good=[]
    while bitmap:
        bit=bitmap&-bitmap;bitmap-=bit;good.append(tr[bit.bit_length()-1])
    R=[x|1<<25 for x in pp]+[x|1<<26 for x in qq]+[x|3<<25 for x in ss]
    goal=55-len(R)
    def cap(t):
        return 1 if t.bit_count()==4 else {1:18,2:6,3:2}[t.bit_count()]-sum(x&t==t for x in R)
    T=sorted(t for t in good if cap(t)>0);c=[cap(t) for t in T]
    pool={(i,):c[i] for i in range(len(T))}
    def add(indices,rhs):
        ids=tuple(indices)
        if ids:pool[ids]=min(rhs,pool.get(ids,rhs))
    # Most price certificates use the family disjoint from a single fixed row.
    for row in R:add((i for i,t in enumerate(T) if not row&t),20-sum(not row&r for r in R))
    for bit in range(n):
        u=1<<bit;add((i for i,t in enumerate(T) if t&u),18-sum(bool(r&u) for r in R))
    quick=cover(pool,c,goal)
    if quick:return (*quick,goal)
    T,c,pool,goal=tight.build(label,far,nn,b,j,l)
    final=cover(pool,c,goal) or tight.cert(T,c,pool,goal)
    return (*final,goal)
def run(items=None):
    for item in (reversed((H/'tasks.txt').read_text().splitlines()) if items is None else items):
        label,far,nn,nf=item.split();d=H/label
        cases=[tuple(map(int,s.split()[1:])) for s in (d/'results.log').read_text().splitlines() if s.startswith('open')]
        if not cases:continue
        ready=d/'tight.jsonl'
        if ready.exists() and len(ready.read_text().splitlines())==len(cases):continue
        fast=d/'fast.jsonl'
        if fast.exists() and len(fast.read_text().splitlines())==len(cases):continue
        open_num=0
        with fast.open('w') as handle:
            for b,j,l,old_ub in cases:
                cost,den,proof,_,goal=solve(label,far,int(nn),b,j,l)
                obj={'case':[b,j,l],'cost':cost,'den':den,'goal':goal}
                if cost<den*goal:obj['prices']=proof
                else:open_num+=1
                print(json.dumps(obj,separators=(',',':')),file=handle)
        print(label,len(cases),'remaining',open_num,flush=True)
if __name__=='__main__':run()
