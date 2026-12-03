"""Rebuild every candidate exterior trace in an independent bitset implementation."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,sys,ast
from run import H,geometry,faces,fileints,BASE,vertices,bit,verify_prices
from adjacent_pure_nine import allowed,by_n,maskbits
def run(a,m):
    cap1=14 if a==7 else 15
    w=7 if m=='q' else 6;design=fileints(BASE/f'orient_{m}.txt');root=fileints(H.parent/f'first_{a}.txt')
    old={tuple(z['key']):z for s in (H/f'prices_{a}_{m}.jsonl').read_text().splitlines() for z in [json.loads(s)]}
    st=Counter()
    for q,shared,one,boards in geometry(root,w,2 if m=='q' else 0):
        goal=55-17-cap1+len(shared)
        for b,(n,sites) in enumerate(boards):
            allT,univ,_=by_n(n)
            for j,o in enumerate(design):
                other=faces(o,sites);ok=univ
                for r in other:ok&=allowed(n,one,r)
                if ok&1:
                    if not all((r&t)!=(s&t) or (r&s)!=(r&t) for r,s in combinations(other,2) for t in shared):st['incompatible printed placement']+=1;continue
                    assert all(z&r for z in one for r in other);st['clique']+=1;continue
                fixed=tuple(r|1<<25 for r in one)+tuple(r|3<<25 for r in shared)+tuple(r|1<<26 for r in other)
                def upper(t):return 1 if t.bit_count()==4 else (cap1,6,2)[t.bit_count()-1]-sum(t&r==t for r in fixed)
                zlist=sorted((t,v) for i in maskbits(ok) for t in [allT[i]] for v in [upper(t)] if v>0)
                if sum(v for t,v in zlist)<goal:continue
                if not all((r&t)!=(s&t) or (r&s)!=(r&t) for r,s in combinations(other,2) for t in shared):st['incompatible printed placement']+=1;continue
                T=tuple(t for t,v in zlist);D=tuple(v for t,v in zlist)
                if all(t&r for t in T for r in other):st['eight transversal']+=1;continue
                z=old.pop((q,b,j))
                if z['cost']>=goal*z['den']:st['open']+=1;continue
                verify_prices(fixed,T,D,z,goal,degree=cap1,disjoint_witness=True);st['exact prices']+=1
        st.update(boards=len(boards),placements=len(boards)*len(design));print('independent point',a,m,q,dict(st),flush=True)
    assert not old
    raw=[ast.literal_eval(l.split(' ',3)[3]) for l in (H/f'root{a}.log').read_text().splitlines() if l.startswith(f'final {a} {m} ')]
    assert raw==[dict(st)] and not st['open']
    print('final',a,m,dict(st),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])
