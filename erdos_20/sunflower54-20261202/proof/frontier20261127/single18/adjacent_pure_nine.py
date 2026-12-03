"""A secondary P9 avoiding p at q in the 18-star support. Its component is disjoint from the shared graph."""
from external_nine import H,BASE,vertices,bit,faces,fileints,expand
from independent import allowed,by_n,maskbits,verify_prices
from domains import autos
from price_external import EP
from itertools import combinations
from collections import Counter
from math import comb
import json,sys

def setups(first):
    n=len(vertices(first));G=autos(first);reps=sorted({min(g[v] for g in G) for v in range(n)})
    for q in reps:
        old=sorted(v for v in range(n) if v!=q);shared=tuple(bit(old.index(v) for v in vertices((r,)) if v!=q) for r in first if r>>q&1)
        exclusive=tuple(bit(old.index(v) for v in vertices((r,))) for r in first if not r>>q&1)
        free={v for v in range(n-1) if not any(s>>v&1 for s in shared)};c=Counter()
        group=[tuple(old.index(g[v]) for v in old) for g in G if g[q]==q];S={bit(vs) for k in range(min(6,len(free))+1) for vs in combinations(free,k)}
        orbs=[]
        while S:
            mask=min(S);o={expand(mask,g) for g in group};assert o<=S;S-=o;c[mask.bit_count()]+=len(o)
            v=vertices((mask,));end=n-1+6-len(v);orbs.append((end,tuple(v+list(range(n-1,end)))))
        assert all(c[k]==comb(len(free),k) for k in range(min(len(free),6)+1))
        yield q,shared,exclusive,orbs
def run(a,replay):
    first=fileints(BASE/f'first_{a}.txt');orient=fileints(BASE/'orient_9.txt');st=Counter();path=H/f'adjacent_pure9_{a}.jsonl';records={}
    if replay:records={tuple(o['key']):o for l in path.read_text().splitlines() for o in [json.loads(l)]};fp=None
    else:fp=path.open('w')
    for q,common,first,charts in setups(first):
        k=len(common);st['q-roles']+=1;st['boards']+=len(charts);req=22+k
        for b,(n,spots) in enumerate(charts):
            X,univ,_=by_n(n)
            for j,design in enumerate(orient):
                other=faces(design,spots);roots=tuple(r|1<<25 for r in first)+tuple(r|3<<25 for r in common)+tuple(r|1<<26 for r in other)
                st['layouts']+=1;key=q,b,j
                ok=univ
                for r in other:ok &= allowed(n,first,r)
                if ok&1:assert all(r&s for r in first for s in other);st['clique']+=1;continue
                def capacity(t):return 1 if t.bit_count()==4 else {1:15,2:6,3:2}[t.bit_count()]-sum((t&r)==t for r in roots)
                ts=sorted((t,capacity(t)) for i in maskbits(ok) for t in [X[i]] if capacity(t)>0);T=tuple(t for t,c in ts);c=tuple(c for t,c in ts)
                if sum(c)<req:continue
                bad=[v for v,r in enumerate(other) if any(not t&r for t in T)]
                if len(bad)<=1:st['eight']+=1;continue
                if replay:
                    z=records.pop(key);assert z['goal']==req
                    if 'prices' in z:verify_prices(roots,T,c,z,req,degree=15,disjoint_witness=True);st['price']+=1
                    else:assert z['cost']>=req*z['den'];st['open']+=1
                else:
                    pool=EP.constraints(T,c,roots,n)
                    for v in range(n):
                        ids=tuple(i for i,t in enumerate(T) if t>>v&1)
                        if ids:pool[ids]=min(pool.get(ids,15),15-sum(r>>v&1 for r in roots))
                    val,den,prices,_=EP.fast17.cover(pool,c,req) or EP.fast17.tight.cert(T,c,pool,req)
                    z=dict(key=key,goal=req,cost=val,den=den)
                    if val<req*den:z['prices']=prices;st['price']+=1
                    else:st['open']+=1
                    print(json.dumps(z,separators=(',',':')),file=fp)
    if fp:fp.close()
    assert not records;print(a,dict(st),flush=True)
if __name__=='__main__':
    for a in (int(i) for i in sys.argv[1:] if i!='--check'):run(a,'--check' in sys.argv)
