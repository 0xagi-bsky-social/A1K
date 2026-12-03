"""Smallest site degrees compatible with H61 given a secondary maximum degree."""
import sys
from pathlib import Path
from collections import Counter
D=Path(__file__).resolve().parent
for N in (55,56):
    for M in (12,13,14):
        good=[Counter(),Counter()];docs={}
        for l in (D.parents[1]/'single18/complete_through15.txt').open():
            d,*F=map(int,l.split())
            if d>M:continue
            V={i for r in F for i in range(r.bit_length()) if r>>i&1}
            weights={t:sum((r&t).bit_count() for r in F if r!=t) for t in F}
            for p in [-1,*V]:
                if all(w+2*N+3-(60 if "--c60" in sys.argv else 61)<=2*d+3*M+(17-M)*bool(p>=0 and (t>>p&1)) for t,w in weights.items()):
                    good[int(p>=0)][d]+=1
                    docs.setdefault((int(p>=0),d),F)
        print(N,'secondary maximum',M,'external and ordinary minima',[(min(x),x[min(x)]) if x else None for x in good],flush=True)
        if (N,M)==(55,13) and "--c60" not in sys.argv:
            F=docs[0,8];assert len(set(F))==8
            V={i for r in F for i in range(r.bit_length()) if r>>i&1};assert len(V)==12
            assert all(sum(bool(t>>i&1) for t in F)==2 for i in V)
