"""Color-free necessary conditions for nineteen- and eighteen-row nearly doubled projections."""
from functools import lru_cache
from itertools import combinations,product
from partial_p10_trace import P,covers,sf
def profile_data(total):
    for t in range(11-(total-10)):
        for pure in combinations([31^(1<<i) for i in range(5)],t):
            for u in product(range(3),repeat=5):
                if sum(u)+t!=total-10:continue
                if any(a+sum(v&k==k for v in pure)>2 for a,k in zip(u,covers)):continue
                yield (2,)*5+u,pure
def projections(mult,pure,member=14):
    fixed=[x for x,u in zip(P,mult)for _ in range(u)]+list(pure)
    sites=[1<<q for q in range(6)]
    residual={q:member-sum(bool(q&h)for h in fixed) for q in sites};price={}
    marked=[(t,u) for t,u in zip(P,mult)if u]+[(v,0) for v in pure]
    for L in range(1,64):
        k=L.bit_count()
        if k>3:continue
        cap=(member,6,2)[k-1]-sum(h&L==L for h in fixed)
        if cap<=0:continue
        if k==3 and L in P and mult[P.index(L)]==2:continue
        if k==1 and all(u==2 for t,u in zip(P,mult) if t&L):continue
        for (a,i),(b,j) in combinations(marked,2):
            if not sf(a,b,L):continue
            if i>j:i,j=j,i
            if i==0 and (j==0 or j>3-k):cap=0
            if i==j==2:cap=min(cap,4 if k==1 else 0)
            if k==3 and (i==0 or j==2):cap=0
        if cap:price[L]=cap
    def max_meet(T):
        # DP only needs coordinates in T: constraints at remaining W sites can be relaxed.
        dims=[q for q in sites if q&T]
        start=tuple(residual[q]for q in dims)
        items=[(tuple(1 if q&L else 0 for q in dims),v) for L,v in price.items()if L&T]
        @lru_cache(None)
        def rec(i,rem):
            if i==len(items):return 0
            a,v=items[i];h=min([v,*[r for u,r in zip(a,rem) if u]])
            return max(k+rec(i+1,tuple(r-k*u for r,u in zip(rem,a))) for k in range(h+1))
        return rec(0,start)
    return price,max_meet
@lru_cache(None)
def partitions(total,left,top):
    if total==0:return [()]
    if left==0:return []
    return [(n,)+suffix for n in range(min(total,top),0,-1) for suffix in partitions(total-n,left-1,n)]
def price_profile(mult,pure,delta):
    total=sum(mult)+len(pure);needed=55-total-delta;prices,maxmeet=projections(mult,pure)
    if any(maxmeet(v)<needed for v in pure):return 'pure'
    palette_caps=[14-needed+maxmeet(t)for t in P]
    capacity=sorted(a for a,u in zip(palette_caps,mult) for _ in range(u))
    for part in partitions(sum(mult),7,14):
        slots=sorted(x for x in part for _ in range(x))
        if any(x>y for x,y in zip(slots,capacity)):continue
        for size in range(1,len(part)+1):
            bad=False
            for J in combinations(part,size):
                if sum(J)>sum(min(u,sum(v<=c for v in J)) for c,u in zip(palette_caps,mult)):
                    bad=True;break
            if bad:break
        else:return 'open'
    return 'colors'
if __name__=='__main__':
    import collections
    for total,delta in [(19,19),(18,19),(18,18)]:
        tab=collections.Counter()
        for m,p in profile_data(total):tab[len(p),price_profile(m,p,delta)]+=1
        print(total,delta,tab,flush=True)
