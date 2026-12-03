"""Check the one-defect balanced triple projection with eight colors and a unique possible sixteen-site."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from partial_p10_trace import P,covers,sf
from eighteen_pentagon import projections
from paired_palette18 import patterns

single=covers[0]
double=[t for t in P if t!=single]
ordinary,_=projections(tuple(1 if t==single else 2 for t in P),(),15)
assert ordinary=={**{1<<q:4 for q in range(6) if single>>q&1},single:1}
edges={q:[(i,j) for i,j in combinations(range(9),2) if sf(double[i],double[j],1<<q)] for q in range(6) if single>>q&1}
assert all(len(a)==3 for a in edges.values())

def budgets(v):
    sing={}
    for q,ee in edges.items():
        pairs={tuple(sorted((v[i],v[j])))for i,j in ee}
        if any(i==j for i,j in pairs):sing[q]=0
        else:sing[q]=4 if len(pairs)==1 else 2
    cap={t:15-17+1+sum(sing[q]for q in sing if t>>q&1) for t in P}
    groups=[(len(t),2,min(cap[u]for u in t)) for k in range(1+max(v)) if (t:=[u for u,i in zip(double,v) if i==k])]
    groups.append((1,1,cap[single]))
    return sing,groups

def place(groups,colors=8):
    groups=tuple(sorted(groups,key=lambda x:(x[2],-x[0],-x[1])))
    @lru_cache(None)
    def rec(n,slots):
        if n==len(groups):return ()
        weight,size,cap=groups[n];seen=set()
        eligible=[i for i,(used,lim,boost) in enumerate(slots)if used+weight<=min(lim,cap+boost)]
        for comb in combinations(eligible,size):
            new=list(slots)
            for i in comb:
                used,lim,boost=new[i];new[i]=(used+weight,min(lim,cap+boost),boost)
            state=tuple(sorted(new))
            if state in seen:continue
            seen.add(state);sol=rec(n+1,state)
            if sol is not None:return (state,)+sol
        return None
    return rec(0,((0,15,0),)*(colors-1)+((0,8,1),))

if __name__=='__main__':
    counts=Counter();signatures=Counter();witness=None
    for v in patterns(9):
        counts['partitions']+=1;sing,gr=budgets(v)
        if any(cap+(size==1)<weight for weight,size,cap in gr):continue
        counts['individual']+=1;sig=tuple(sorted(gr));signatures[sig]+=1
    for sig,n in signatures.items():
        result=place(sig)
        if result is None:continue
        counts['open']+=n
        if witness is None:witness=(sig,result[-1])
    print(dict(counts),'distinct_group_budgets',len(signatures),'first',witness)
