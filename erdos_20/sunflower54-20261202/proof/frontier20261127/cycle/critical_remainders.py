"""Cyclic remainder graphs after deleting adjacent vertices carrying all but one deficit."""
from itertools import combinations
from collections import Counter
import json
from pathlib import Path

here=Path(__file__).resolve().parent
def cyclic(e):
    return min(z[i:]+z[:i] for z in (e,e[::-1]) for i in range(len(e)))

def generate(n):
    t=60-n
    out=[]
    for k in range(1,7):
        h=3*k-1;total=t*k-20
        if total<0 or total>h+(n==53):continue
        seen=set()
        for exceptional in ([None,0] if n==53 else [None]):
            m=total-(2 if exceptional is not None else 0)
            slots=list(range(1 if exceptional is not None else 0,h))
            if m<0 or m>len(slots):continue
            for ones in combinations(slots,m):
                e=[int(i in ones) for i in range(h)]
                if exceptional is not None:e[0]=2
                x=cyclic(tuple(e))
                if x in seen:continue
                seen.add(x)
                b=[t-x[(i-k)%h]-x[i]-x[(i+k)%h] for i in range(h)]
                if min(b)<1 or (2 in x and b[x.index(2)]!=1):continue
                assert sum(b)==n and all(sum(b[(i+j)%h] for j in range(k,2*k))==20-x[i] for i in range(h))
                out.append((k,x,b))
    return out
if __name__=='__main__':
    for n in (53,54):
        models=generate(n)
        print(n,'cyclic remainder orbits',dict(Counter(k for k,e,b in models)),flush=True)
        with (here/f'remainders_{n}.txt').open('w') as out:
            for k,e,b in models:print(k,*e,*b,file=out)
