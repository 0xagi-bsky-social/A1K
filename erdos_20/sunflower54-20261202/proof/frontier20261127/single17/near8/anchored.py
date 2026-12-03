"""Extend a marked intersecting eight containing p at a second site q of type seven."""
from itertools import combinations
from collections import Counter
import json,sys
from run import H,geometry,vertices,bit,fileints,expand,verify_prices,EP
from adjacent_pure_nine import by_n,allowed,maskbits
from domains import autos
P,Q=1<<25,1<<26
def sf(a,b,c):return a&b==a&c==b&c
def charts(root,exhaustive=False):
    group=autos(root)
    for q in sorted({min(g[v] for g in group) for v in vertices(root)}):
        old=[v for v in vertices(root) if v!=q];base=len(old)
        def compact(t):return bit(old.index(v) for v in old if t>>v&1)
        one=tuple(compact(t) for t in root if not t>>q&1)
        common=tuple(compact(t) for t in root if t>>q&1)
        side=bit(i for i,v in enumerate(old) if (v<6)==(q<6))
        g0=[tuple(old.index(g[v]) for v in old) for g in group if g[q]==q]
        center_pairs=sorted(set(common));remaining=set(center_pairs)
        while remaining:
            centers=min(remaining);remaining-=set(expand(centers,g) for g in g0)
            sym=[g for g in g0 if expand(centers,g)==centers]
            pool=[v for v in range(base) if not centers>>v&1]
            available={bit(s) for k in range(5) for s in combinations(pool,k)}
            while available:
                original=min(available);orb={expand(original,g) for g in sym};assert orb<=available;available-=orb
                j=original.bit_count();n=base+4-j;aux=vertices((original,))+list(range(base,n))
                for leaf in aux:
                    triangle=[v for v in aux if v!=leaf]
                    extra=tuple(centers|(1<<leaf) for _ in (0,))+tuple((1<<v)|bit(s) for v in vertices((centers,)) for s in combinations(triangle,2))
                    assert len(extra)==7 and len(set(extra))==7
                    yield (q,centers,original,leaf),n,side,one,common,extra

def run(check):
    root=fileints(H.parent/'first_7.txt');path=H/'anchored_prices7.jsonl'
    old={tuple(z['key']):z for line in path.read_text().splitlines() for z in [json.loads(line)]} if path.exists() else {}
    fp=None if check else path.open('a');st=Counter();openrows=[]
    for key,n,side,one,common,extra in charts(root):
        q,centers,original,leaf=key;st['charts']+=1
        if any((r&side)==r for r in extra):st['internal fourset']+=1;continue
        qlink=tuple(P|t for t in common)+extra
        if any(sf(*c) for c in combinations(qlink,3)):st['forbidden fixed triple']+=1;continue
        fixed=tuple(P|r for r in one)+tuple(P|Q|r for r in common)+tuple(Q|r for r in extra)
        assert len(fixed)==24 and all(not sf(*c) for c in combinations(fixed,3))
        req=55-17-14+len(common);X,univ,_=by_n(n);ok=univ
        for r in extra:ok&=allowed(n,one,r)
        if ok&1:assert all(a&b for a in one for b in extra);st['intersecting 24']+=1;continue
        def cap(t):return 1 if t.bit_count()==4 else (14,6,2)[t.bit_count()-1]-sum(r&t==t for r in fixed)
        ts=sorted((t,cap(t)) for j in maskbits(ok) for t in [X[j]] if cap(t)>0 and not(t.bit_count()==4 and (t&side==t or (t&((1<<11)-1)&~side)==t)))
        T=tuple(t for t,c in ts);C=tuple(c for t,c in ts)
        if sum(C)<req:st['sum capacity']+=1;continue
        if all(t&r for t in T for r in (centers,)+extra):st['eight transversal']+=1;continue
        if key in old:z=old.pop(key)
        else:
            assert not check,key
            pool=EP.constraints(T,C,fixed,n)
            for v in range(n):
                ids=tuple(i for i,t in enumerate(T) if t>>v&1)
                if ids:pool[ids]=min(pool.get(ids,14),14-sum(t>>v&1 for t in fixed))
            val,den,pr,_=EP.fast17.cover(pool,C,req) or EP.fast17.tight.cert(T,C,pool,req)
            z=dict(key=key,goal=req,cost=val,den=den,prices=pr if val<req*den else [])
            print(json.dumps(z,separators=(',',':')),file=fp)
        assert z['goal']==req
        if z['cost']>=req*z['den']:openrows.append(key);st['open']+=1
        else:verify_prices(fixed,T,C,z,req,degree=14,disjoint_witness=True);st['exact prices']+=1
    assert not old
    if fp:fp.close()
    print(dict(st),'open positions',openrows,flush=True)
if __name__=='__main__':run('--check' in sys.argv)
