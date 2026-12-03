"""Test equality patterns among the eight doubled palettes of a twice-deficient P system."""
from functools import lru_cache
from itertools import combinations,product
from partial_p10_trace import P,covers,sf
from eighteen_pentagon import partitions,projections
def patterns(n):
    w=[0]*n
    def visit(i,top):
        if i==n:yield tuple(w);return
        for v in range(top+2):
            w[i]=v;yield from visit(i+1,max(top,v))
    yield from visit(1,0)
def test(A,B,delta):
    D=[t for t in P if t not in (A,B)]
    multiplicity=tuple(1 if t in (A,B) else 2 for t in P)
    allowed,_=projections(multiplicity,())
    assert {L:cap for L,cap in allowed.items()if L.bit_count()>=2}=={A:1,B:1}
    edges=[[(i,j)for i,j in combinations(range(8),2)if sf(D[i],D[j],1<<q)]for q in range(6)]
    @lru_cache(None)
    def row_caps(cap0):
        maxima={t:0 for t in P}
        for a,b in product(range(2),repeat=2):
            budget=[14-(10-int(bool(A>>q&1))-int(bool(B>>q&1)))-a*(A>>q&1)-b*(B>>q&1)for q in range(6)]
            sq=[min(cap0[q],budget[q])for q in range(6)]
            for t in P:maxima[t]=max(maxima[t],a+b+sum(sq[q]for q in range(6)if t>>q&1))
        return {t:14-(37-delta)+maxima[t] for t in P}
    counts=[0]*3;survivors=[]
    for v in patterns(len(D)):
        counts[0]+=1;sing=[]
        for q in range(6):
            if not ((A|B)>>q&1):sing.append(0);continue
            types={tuple(sorted((v[i],v[j])))for i,j in edges[q]}
            assert types
            if any(i==j for i,j in types):sing.append(0)
            else:sing.append(4 if len(types)==1 else 2)
        caps=row_caps(tuple(sing));groups=[]
        for k in range(max(v)+1):
            T=[D[i] for i,x in enumerate(v) if x==k]
            groups.append((len(T),2,min(caps[t] for t in T)))
        groups.extend([(1,1,caps[A]),(1,1,caps[B])])
        if any(cap<weight for weight,size,cap in groups):continue
        counts[1]+=1
        groups.sort(key=lambda g:(g[2],-g[0],-g[1]))
        def pack(part):
            initial=tuple(sorted((d,d)for d in part))
            @lru_cache(None)
            def rec(n,space):
                if n==len(groups):return True
                w,num,b=groups[n];allowed=[i for i,(d,r)in enumerate(space)if d<=b and r>=w]
                tried=set()
                for J in combinations(allowed,num):
                    state=list(space)
                    for j in J:
                        d,r=state[j];state[j]=(d,r-w)
                    new=tuple(sorted(state))
                    if new not in tried and rec(n+1,new):return True
                    tried.add(new)
                return False
            return rec(0,initial)
        for part in partitions(18,7,14):
            if pack(part):counts[2]+=1;survivors.append((v,sing,groups,part));break
    return counts,survivors
if __name__=='__main__':
    for a,b in [(covers[0],covers[1]),(covers[0],covers[2])]:
        for delta in (18,):
            C,open_=test(a,b,delta);print(a,b,delta,C,'first',open_[:1],flush=True)
