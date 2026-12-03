"""Nine pairwise two-intersecting rows, maximal with respect to a tenth.
Allow all compatible internal rows as binary columns on the initial board."""
from itertools import combinations
from functools import cache
from nine import family_types
import trace_descent as td
from pair_hull import HERE, bits, admissible
from eleven_ambient import all_cliques
import sys
from pathlib import Path

@cache
def initial(case,s):
    h=td.TYPES[case]
    assert not s
    n=max(h).bit_length()
    ts=[t for t in range(1<<n) if t.bit_count()<=4 and admissible(t,h,0)
        and not all((t&v).bit_count()>=2 for v in h)]
    groups={}
    def put(mask,c):
        if mask:groups[mask]=min(c,groups.get(mask,100))
    def group(pred,c):put(sum(1<<i for i,t in enumerate(ts) if pred(t)),c)
    for j,t in enumerate(ts):
        if t.bit_count()==4:put(1<<j,1)
    for u in range(1,1<<n):
        k=u.bit_count()
        if k<=3:group(lambda t:t&u==u,(0,16,6,2)[k]-sum(v&u==u for v in h))
    for row in h:
        group(lambda t:bool(t&row),44-len(h))
        for k in range(4):
            for z in combinations(bits(row),k):
                u=sum(1<<j for j in z)
                group(lambda t:t&row==u,(20,8,3,1)[k]-sum(v!=row and v&row==u for v in h))
    missed=[sum(1<<j for j,row in enumerate(h) if not row&t) for t in ts]
    for cut,site,cap in [(1,0,20),(2,0,9)]+[(2,1<<i,8) for i in range(n)]:
        inds=[i for i,t in enumerate(ts) if (not site or t&site) and
              (t.bit_count()>=cut or (cut==1 and t==0))]
        known=[t for t in h if not site or t&site]
        def joins(i,j):
            return ((ts[i]&ts[j]).bit_count()>=cut or (cut==1 and missed[i]&missed[j]))
        adj=[sum(1<<j for j,v in enumerate(inds) if j!=i and joins(u,v)) for i,u in enumerate(inds)]
        # Restrict clique cuts to the proper traces, plus at most one given full trace.
        # Valid for any subset and prevents exponential full-trace clique output.
        strata=[[j for j,i in enumerate(inds) if ts[i].bit_count()<4]]
        hit=[sum(1<<j for j,v in enumerate(known) if (ts[u]&v).bit_count()>=cut) for u in inds]
        zset={0,*hit};zset.update(a&b for a,b in combinations(hit,2))
        for vertices in strata:
            a=[sum(1<<k for k,z in enumerate(vertices) if adj[x]>>z&1) for x in vertices]
            for chosen in all_cliques(a):
                ids=[vertices[j] for j in bits(chosen)]
                for z in zset:
                    put(sum(1<<inds[i] for i in ids if hit[i]&z==z),cap-z.bit_count())
    return tuple(ts),tuple(sorted(groups.items()))

def install():
    td.TYPES=family_types(9);td.initial=initial;td.OUT=HERE/'nine_cases'
    td.OUT.mkdir(exist_ok=True)
if __name__=='__main__':
    install()
    if sys.argv[1]=='replay':
        for f in sorted(td.OUT.glob('cut_*.json')):td.replay(f)
    else:
        for q in sys.argv[1:]:
            td.propagate(int(q),(),False)
