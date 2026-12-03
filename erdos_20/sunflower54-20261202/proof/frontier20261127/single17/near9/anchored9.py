"""Test an intersecting nine containing p on every complete seventeen-link."""
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import sys,json
H=Path(__file__).resolve().parent;sys.path.insert(0,str(H.parent/'near8'))
from run import BASE,faces,fileints,vertices,bit,expand,verify_prices,EP
from adjacent_pure_nine import by_n,allowed,maskbits
from domains import autos
P,Q=1<<25,1<<26
def sf(a,b,c):return a&b==a&c==b&c
def setups(a):
    root=fileints(H.parent/f'first_{a}.txt');g0=autos(root);design=fileints(BASE/'orient_9.txt')
    for q in sorted({min(g[v] for g in g0) for v in vertices(root)}):
        old=[v for v in vertices(root) if v!=q];n=len(old)
        def compact(t):return bit(old.index(v) for v in old if t>>v&1)
        one=tuple(compact(t) for t in root if not t>>q&1);both=tuple(compact(t) for t in root if t>>q&1)
        near=vertices(both)
        gs=[tuple(old.index(g[v]) for v in old) for g in g0 if g[q]==q]
        todo={bit(z) for z in combinations(near,5)}
        while todo:
            support=min(todo);todo-={expand(support,g) for g in gs};sites=vertices((support,))+[25]
            for j,m in enumerate(design):
                F=faces(m,sites)
                assert all(any(t&P and t>>v&1 for t in F) for v in sites[:-1])
                fixed=tuple(t^P for t in F if t&P);extra=tuple(t for t in F if not(t&P))
                if not set(fixed)<=set(both):continue
                yield (a,q,support,j),n,one,both,extra

def run(a,check):
    st=Counter();rf=H/f'centered_{a}.jsonl';old={tuple(z['key']):z for s in rf.read_text().splitlines() for z in [json.loads(s)]} if rf.exists() else {};fp=None if check else rf.open('a')
    for key,n,one,common,extra in setups(a):
        st['common graph matches']+=1
        qlink=tuple(P|t for t in common)+extra
        if any(sf(*z) for z in combinations(qlink,3)):st['fixed triple']+=1;continue
        fixed=tuple(P|r for r in one)+tuple(P|Q|r for r in common)+tuple(Q|r for r in extra)
        cap1=15 if a==2 else 14;goal=55-17-cap1+len(common);X,univ,_=by_n(n);ok=univ
        for t in extra:ok &= allowed(n,one,t)
        if ok&1:assert len(fixed)>20 and all(r&s for r in one for s in extra);st['fixed intersecting']+=1;continue
        def limit(t):return 1 if t.bit_count()==4 else (cap1,6,2)[t.bit_count()-1]-sum((r&t)==t for r in fixed)
        rows=sorted((t,limit(t)) for i in maskbits(ok) for t in [X[i]] if limit(t)>0);T=tuple(t for t,c in rows);C=tuple(c for t,c in rows)
        if sum(C)<goal:st['total capacity']+=1;continue
        if key in old:z=old.pop(key)
        else:
            assert not check,key
            pool=EP.constraints(T,C,fixed,n)
            for v in range(n):
                ids=tuple(i for i,t in enumerate(T) if t>>v&1)
                if ids:pool[ids]=min(pool.get(ids,cap1),cap1-sum(t>>v&1 for t in fixed))
            val,den,pr,_=EP.fast17.cover(pool,C,goal) or EP.fast17.tight.cert(T,C,pool,goal)
            z=dict(key=key,cost=val,den=den,goal=goal,prices=pr if val<goal*den else [])
            print(json.dumps(z,separators=(',',':')),file=fp)
        if z['cost']>=goal*z['den']:st['open']+=1;continue
        verify_prices(fixed,T,C,z,goal,degree=cap1,disjoint_witness=True);st['exact prices']+=1
    assert not old
    if fp:fp.close()
    print('centered nine',a,dict(st),flush=True)
if __name__=='__main__':
    for a in range(11):run(a,'--check' in sys.argv)
