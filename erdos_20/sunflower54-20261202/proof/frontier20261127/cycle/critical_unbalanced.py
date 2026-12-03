"""Cost all point stars hosted by deficient cyclic neighborhoods at the next graph deficit."""
from itertools import combinations_with_replacement,product
from pathlib import Path
from critical_remainders import cyclic
here=Path(__file__).resolve().parent
def run(n,k,D):
    t=60-n;h=3*k-1
    excess={0:0}
    for line in (here.parents[1]/'frontier20261120_push'/'next'/'stars.txt').open():
        d,_,w,*_=map(int,line.split());excess[d]=max(excess.get(d,0),w-53*d)
    assert not any(excess[d] for d in range(1,13))
    seen=set();maxmoment=0
    for cols in combinations_with_replacement(range(h),t*k-20):
        e=tuple(cols.count(i) for i in range(h))
        b=[t-e[i]-e[(i+k)%h]-e[(i-k)%h] for i in range(h)]
        if min(b)<1 or sum(x*y for x,y in zip(b,e))!=D:continue
        key=cyclic(e)
        if key in seen:continue
        seen.add(key)
        neighbors=[[(i+j)%h for j in range(k,2*k)] for i in range(h)]
        extra=0;caps=[]
        for i in range(h):
            if e[i]<=1:continue
            U=neighbors[i];cap=0
            for sizes in product(*(range(b[j]+1) for j in U)):
                if sum(sizes)<13:continue
                counts=dict(zip(U,sizes))
                if all(e[j]>=2 or sum(counts.get(v,0) for v in neighbors[j])<=11 for j in range(h)):
                    cap=max(cap,sum(sizes))
            caps.append(cap)
            extra+=max(excess[d] for d in range(cap+1))
        upper=53*4*n+extra;maxmoment=max(maxmoment,upper)
        print('N',n,'class deficits',key,'high-site bounds',caps,'moment upper',upper)
    print('complete',n,'orbits',len(seen),'largest upper',maxmoment,'required',6*n*(n+1)-12*((20*n-D)//2),flush=True)

if __name__=='__main__':
    run(55,5,8);run(56,6,6)
