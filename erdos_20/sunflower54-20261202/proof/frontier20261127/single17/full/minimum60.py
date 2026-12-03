"""Physical verification of degree six at 55 and degree seven/eight at 56 for a complete 17-link."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from low_roles import shape,common
H=Path(__file__).resolve().parent
catalogue=(H.parents[1]/'single18/complete_through15.txt').read_text().splitlines()
for N,d,outside in ((55,6,False),(55,6,True),(56,7,False),(56,7,True),(56,8,True)):
    tally=Counter();low=[]
    for line in catalogue:
        order,*F=map(int,line.split())
        if order!=d:continue
        weights={r:sum((r&t).bit_count() for t in F if r!=t) for r in F}
        for p in ([-1] if outside else range(max(F).bit_length())):
            if not outside and not any(t>>p&1 for t in F):continue
            if not all(w<=2*d+42+3*int(p>=0 and bool(t>>p&1))+60-2*N-3 for t,w in weights.items()):continue
            if N==55:
                assert p>=0
                old=[r for r in F if r>>p&1];free=[r for r in F if not r>>p&1]
                assert len(old)==4 and len(free)==2 and (free[0]&free[1]).bit_count()==1
                assert all(not(s&t) for s in free for t in old)
                assert all(weights[t]==(4 if t in old else 1) for t in F)
                assert len(set(i for t in F for i in range(t.bit_length()) if t>>i&1))==12
            else:
                assert d==8 and outside
                assert all(w==3 for w in weights.values())
                assert len(set(i for t in F for i in range(t.bit_length()) if t>>i&1))==12
            src=shape(common(F,p)) if p>=0 else ()
            tally[src]+=1;low.append(F)
    print('order',N,'degree',d,'exterior',outside,'template/point tests surviving',sum(tally.values()),'common types',dict(tally))
    if N==55 and not outside:
        assert len(tally)==1
        for i in range(11):
            K=list(map(int,(H.parent/f'first_{i}.txt').read_text().split()))
            roles=[v for v in range(max(K).bit_length()) if shape(common(K,v)) in tally]
            print('  seventeen type',i,'degree-six ordinary sites',roles)
