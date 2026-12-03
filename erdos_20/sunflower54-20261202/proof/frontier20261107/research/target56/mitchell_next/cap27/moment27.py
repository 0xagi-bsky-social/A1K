from functools import lru_cache
from pathlib import Path
def maximum(v,k):
    @lru_cache(None)
    def visit(d,r,n,l):
        if d<2:return 0 if r==n==0 and l>=12 else -10000
        return max((d*d+2*(d*d//4))*j+visit(d-1,r-j*d,n-j,min(12,l+(j if d<=6 else 0))) for j in range(min(n,r//d)+1))
    return visit(7,108-8*k,v-k,0)+96*k
tab={v:max(maximum(v,k) for k in (1,2,3)) for v in range(13,20)}
assert max(tab.values())==1052
print({v:z for v,z in tab.items() if z>0})
