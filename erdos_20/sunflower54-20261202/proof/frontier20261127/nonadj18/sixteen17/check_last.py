"""Recreate the 547 surviving fractionally priced models from their literal boards."""
from pathlib import Path
import json
from independent import H,BASE,fileints,faces,by_n,allowed,maskbits,verify_prices
MOBILE_DEGREE=17
def check(a):
    D=H/f'point_{a}';solved=0
    for line in (D/'tasks.txt').read_text().splitlines():
        label,far,na,nb=line.split();d=D/label;na=int(na)
        raw=[tuple(map(int,s.split())) for s in (d/'strong_hard.txt').read_text().splitlines()]
        if not raw:continue
        certificates={tuple(p['case']):p for s in (d/'last_prices.jsonl').read_text().splitlines() for p in (json.loads(s),)}
        assert set(certificates)=={tuple(t[:3]) for t in raw}
        first=fileints(d/'fixed');shared=fileints(d/'shared');nf=fileints(d/'near');ff=fileints(BASE/f'orient_{far}.txt')
        charts=[tuple(map(int,s.split())) for s in (d/'boards').read_text().splitlines()]
        for board,j,l,first_upper in raw:
            obj=certificates[(board,j,l)];n,*sites=charts[board]
            other=faces(nf[j],sites[:na])+faces(ff[l],sites[na:])
            T0,M,_=by_n(n)
            for f in other:M&=allowed(n,first,f)
            assert not M&1
            R=[f|1<<25 for f in first]+[f|3<<25 for f in shared]+[f|1<<26 for f in other]
            assert len(R)==16+MOBILE_DEGREE-len(shared)
            def cap(t,D):
                k=t.bit_count()
                return 1 if k==4 else max(0,{1:D,2:6,3:2}[k]-sum(r&t==t for r in R))
            good=[T0[v] for v in maskbits(M)]
            assert sum(cap(t,20) for t in good)+len(R)==first_upper
            T=sorted(t for t in good if cap(t,16)>0);c=[cap(t,16) for t in T]
            assert obj['degree']==16
            verify_prices(R,T,c,obj,55-len(R),degree=16,disjoint_witness=True);solved+=1
    return solved
if __name__=='__main__':
    total=0
    for a in range(37):
        n=check(a);total+=n;print('fixed type',a,'rational price certificates',n,flush=True)
    assert total==547
    print('verified all',total)
