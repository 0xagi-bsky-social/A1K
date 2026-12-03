"""Supporting inequalities for the anonymous no-I9 point-link pair counters."""
from collections import Counter
from itertools import combinations
from functools import cache
from math import gcd
import sys,json
from fullstars56 import H,physical,P
@cache
def has_eight(f):
    n=len(f);graph=[sum(1<<j for j in range(n) if j!=i and x&f[j]) for i,x in enumerate(f)]
    def visit(pool,need):
        if need==0:return True
        while pool.bit_count()>=need:
            u=pool&-pool;pool-=u
            if visit(pool&graph[u.bit_length()-1],need-1):return True
        return False
    return visit((1<<n)-1,8)
@cache
def vectors(limit=False):
    allv=set()
    for d in range(1,15 if limit else 17):
        family=(physical(d) if d<=9 else (tuple(map(int,s.split())) for s in (P/'stars'/f'eligible_{d}.txt').open()))
        for f in family:
            if limit and d>=8 and has_eight(f):continue
            hits=Counter((u&v).bit_count() for u,v in combinations(f,2))
            if d==9 and hits[0]==0:continue
            allv.add((2*hits[0],2*hits[1],2*hits[2],d))
    return sorted(allv)
def determinant(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def new(limit=False):
    from scipy.spatial import ConvexHull
    v=vectors(limit);poly=ConvexHull([[r[i]/r[3] for i in range(3)] for r in v]);out=set()
    for a,b,c in poly.simplices:
        x=[v[a],v[b],v[c]];co=tuple((-1)**i*determinant(*(r[:i]+r[i+1:] for r in x)) for i in range(4));g=gcd(*co)
        if not g:continue
        co=tuple(q//g for q in co)
        if any(sum(p*t for p,t in zip(co,r))>0 for r in v):co=tuple(-i for i in co)
        assert all(sum(p*t for p,t in zip(co,r))<=0 for r in v);out.add(co)
    (H/('flag-facets8.json' if limit else 'flag-facets.json')).write_text(json.dumps(sorted(out),separators=(',',':'))+'\n')
@cache
def facets(limit=False):
    C=json.loads((H/('flag-facets8.json' if limit else 'flag-facets.json')).read_text());v=vectors(limit);assert all(sum(p*t for p,t in zip(co,r))<=0 for co in C for r in v);return C
if __name__=='__main__':
    limit='eight' in sys.argv[2:]
    if sys.argv[1]=='make':new(limit)
    print('integer star-count vectors',len(vectors(limit)),'valid half-spaces',len(facets(limit)))
