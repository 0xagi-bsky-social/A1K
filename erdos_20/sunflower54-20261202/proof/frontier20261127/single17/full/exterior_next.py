"""Higher-degree exterior q-links with the finite-label deficit and joint saturation conditions."""
from itertools import combinations,product
from functools import cache
from collections import Counter
from saturated_low import cat,catalogue,common,shape,matches,union,vertices
from pasch_high_sites import intersecting_nine
from outer_hull import eight
def mass_possible(F,N):
    sites=vertices(union(F));d=len(F)
    weights=[sum((r&t).bit_count() for t in F if r!=t) for r in F];cap=tuple(5-w for w in weights)
    mark=sorted(sites,key=lambda v:min(cap[i] for i,t in enumerate(F) if t>>v&1))
    @cache
    def inside(at,R):
        if at==len(mark):return 0
        hits=tuple(i for i,t in enumerate(F) if t>>mark[at]&1)
        return max(j+inside(at+1,tuple(x-j if i in hits else x for i,x in enumerate(R))) for j in range(1+min(4 if N==56 else 7,*(R[i] for i in hits))))
    total=inside(0,cap)
    for n in ([18] if N==56 else [16,17,18]):
        spare=n-2-len(sites)
        if spare>=0 and total+(14-(9 if N==56 else 7))*spare>=14*(n-1)-(4*N-17)-(14-d):return True
    return False
def joint(F,p=-1):
    S=[t for t in F if (p<0 or not(t>>p&1)) and sum((t&f).bit_count() for f in F if f!=t)==5];poss=[]
    for T in S:
        pairs=[sum(1<<i for i in e) for e in combinations(vertices(T),2)];opts=[]
        for z in product(range(1,4),repeat=3):
            if sum(z)!=7:continue
            row=dict(zip(pairs,z))
            sig=[14-sum(bool(f>>v&1) for f in F)-sum(h for e,h in row.items() if e>>v&1) for v in vertices(T)]
            if min(sig)<0 or max(sig)>8 or sum(x>=8 for x in sig+[sum(not(f&T) for f in F)])>1:continue
            opts.append(row)
        if not opts:return False
        poss.append(opts)
    constraints=[]
    for v in vertices(union(S)):
        ids=[i for i,T in enumerate(S) if T>>v&1]
        C=common(F,v);coupled=set()
        lookup=[]
        for i in ids:
            a,b=vertices(S[i]^(1<<v));lookup.append({(r[(1<<v)|(1<<a)],r[(1<<v)|(1<<b)]):j for j,r in enumerate(poss[i])})
        for E,new in catalogue[shape(C)]:
            for m in matches(C,E):
                sel=[]
                for k,i in enumerate(ids):
                    a,b=vertices(S[i]^(1<<v));A,B=1<<m[a],1<<m[b]
                    if any(f&A and f&B for f in new):break
                    frequency=(sum(bool(f&A) for f in new),sum(bool(f&B) for f in new))
                    if frequency not in lookup[k]:break
                    sel.append(lookup[k][frequency])
                else:coupled.add(tuple(sel))
        if not coupled:return False
        constraints.append((ids,coupled))
    def dfs(assigned):
        if len(assigned)==len(S):return True
        options={i:set(range(len(poss[i]))) for i in range(len(S)) if i not in assigned}
        for ids,tuples in constraints:
            valid=[w for w in tuples if all(i not in assigned or assigned[i]==j for i,j in zip(ids,w))]
            if not valid:return False
            for k,i in enumerate(ids):
                if i in options:options[i]&={w[k] for w in valid}
        i=min(options,key=lambda i:len(options[i]))
        return any(dfs({**assigned,i:j}) for j in options[i])
    return dfs({})
if __name__=='__main__':
    for N,d in ((55,8),(56,9)):
        stats=Counter();remaining=[]
        for F in cat:
            if len(F)!=d or eight(F):continue
            if max(sum((t&r).bit_count() for r in F if t!=r) for t in F)>5:continue
            stats['weight']+=1
            if not mass_possible(F,N):continue
            stats['budget']+=1
            if not joint(F):continue
            remaining.append(F);stats['joint']+=1
        print(N,d,dict(stats),flush=True)
        from pathlib import Path
        (Path(__file__).resolve().parent/f'exterior_{d}_remaining.txt').write_text(''.join(' '.join(map(str,f))+'\n' for f in remaining))
