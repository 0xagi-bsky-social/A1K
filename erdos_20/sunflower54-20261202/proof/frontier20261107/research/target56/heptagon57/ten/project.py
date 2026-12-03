"""Partition the remaining ten-core shapes by the exact rows on their support."""

from itertools import combinations, permutations, product
from math import lcm
from fractions import Fraction
import json, sys
from ten import HERE, admissible, catalogue
from eleven_ambient import all_cliques, bits


def relabel(t,p):
    return sum(1<<p[i] for i in bits(t))


def automorphisms(h):
    n=max(h).bit_length()
    degrees=[sum(v>>i&1 for v in h) for i in range(n)]
    blocks=[[i for i,k in enumerate(degrees) if k==d] for d in sorted(set(degrees))]
    for images in product(*(permutations(block) for block in blocks)):
        p=list(range(n))
        for old,new in zip(blocks,images):
            for i,j in zip(old,new):p[i]=j
        if set(h)=={relabel(x,p) for x in h}:yield p


def branches(h):
    n=max(h).bit_length()
    pool=[t for t in range(1<<n) if t.bit_count()==4 and admissible(t,h,0)
          and not all((t&v).bit_count()>=2 for v in h)]
    group=list(automorphisms(h))
    for k in range(len(pool)+1):
        seen=set()
        for s in combinations(pool,k):
            if s in seen:continue
            seen.update(tuple(sorted(relabel(t,p) for t in s)) for p in group)
            fixed=h+s
            if all(admissible(t,h+s[:i],0) for i,t in enumerate(s)):
                yield s


def domain(h,s):
    fixed=h+s
    n=max(h).bit_length()
    ts=[t for t in range(1<<n) if t.bit_count()<=3 and admissible(t,fixed,0)
        and not all((t&v).bit_count()>=2 for v in h)]
    groups={}
    def put(m,c):
        if m:groups[m]=min(groups.get(m,100),c)
    def add(pred,c):put(sum(1<<i for i,t in enumerate(ts) if pred(t)),c)
    for u in range(1,1<<n):
        k=u.bit_count()
        if k<=3:add(lambda t:t&u==u,(0,16,6,2)[k]-sum(v&u==u for v in fixed))
    for row in fixed:
        add(lambda t:bool(t&row),44-sum(bool(row&h) for h in fixed))
        for k in range(4):
            for x in combinations(bits(row),k):
                u=sum(1<<a for a in x)
                add(lambda t:t&row==u,(20,8,3,1)[k]-sum(v!=row and v&row==u for v in fixed))
    missed=[sum(1<<j for j,row in enumerate(fixed) if not row&t) for t in ts]
    for cut,site,cap in [(1,0,20),(2,0,10)]+[(2,1<<i,8) for i in range(n)]:
        inds=[i for i,t in enumerate(ts) if (not site or t&site) and
              (t.bit_count()>=cut or (cut==1 and t==0))]
        known=[t for t in fixed if not site or t&site]
        def joins(i,j):
            return ((ts[i]&ts[j]).bit_count()>=cut or (cut==1 and missed[i]&missed[j]))
        adj=[sum(1<<j for j,v in enumerate(inds) if j!=i and joins(u,v))
             for i,u in enumerate(inds)]
        kg=[sum(1<<j for j,v in enumerate(known) if j!=i and (u&v).bit_count()>=cut)
            for i,u in enumerate(known)]
        known_cliques=list(all_cliques(kg))
        hit=[sum(1<<j for j,v in enumerate(known) if (ts[u]&v).bit_count()>=cut)
             for u in inds]
        zset={0,*hit}
        zset.update(a&b for a,b in combinations(hit,2))
        for c in all_cliques(adj):
            for z in zset:
                sel=sum(1<<inds[i] for i in bits(c) if hit[i]&z==z)
                put(sel,cap-max((z&cl).bit_count() for cl in known_cliques))
    return ts,sorted(groups.items())


def verify(generate=False):
    coredata=catalogue()[1]
    target=HERE/'cert.jsonl'
    out=open(target,'w') if generate else open(target)
    if generate:
        from scipy.optimize import linprog
    for i,h in enumerate(coredata[1:],1):
        total=open_=0
        for s in branches(h):
            ts,gs=domain(h,s)
            if generate:
                dual=[]
                if ts:
                    result=linprog([-1]*len(ts),A_ub=[[m>>i&1 for i in range(len(ts))] for m,c in gs],
                                   b_ub=[c for m,c in gs],bounds=(0,None))
                    assert result.success
                    dual=[Fraction(max(0.,-float(v))).limit_denominator(10000)
                          for v in result.ineqlin.marginals]
                scale=lcm(*(x.denominator for x in dual))
                terms=[(j,int(scale*x)) for j,x in enumerate(dual) if x]
                out.write(json.dumps([i,s,scale,terms],separators=(',',':'))+'\n')
            else:
                j,z,scale,terms=json.loads(next(out))
                assert i==j and tuple(z)==s
            assert type(scale)==int and scale>0
            assert all(type(j)==int and 0<=j<len(gs) and type(y)==int and y>0 for j,y in terms)
            assert all(sum(y for j,y in terms if gs[j][0]>>k&1)>=scale for k in range(len(ts)))
            bound=len(h)+len(s)+sum(gs[j][1]*y for j,y in terms)//scale
            open_+=bound>=57
            total+=1
            if bound>=57:print('open',i,s,bound)
        print('core',i,'boards',total,'remain',open_,flush=True)
    if not generate:assert next(out,None) is None
    out.close()


if __name__=='__main__':verify(sys.argv[1:]==['--generate'])
