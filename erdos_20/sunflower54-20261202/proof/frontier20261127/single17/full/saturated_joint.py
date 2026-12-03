"""Jointly match every fully saturated p-free and p-bearing q-row at degree seven."""
from collections import Counter
from itertools import combinations,product
from functools import cache
from saturated_low import catalogue,matches,shape,common,vertices,union,H
@cache
def high_observations(a,F,p,marked,occ):
    C=common(F,a);es=[t^(1<<a) for t in marked]
    observed=set()
    for E,new in catalogue[shape(C)]:
        for m in matches(C,E):
            if p in m and occ>=0 and sum(bool(f>>m[p]&1) for f in new)+sum(bool(t>>p&1) for t in C)!=occ:continue
            vals=[]
            for e in es:
                b,c=vertices(e);B=1<<m[b];D=1<<m[c]
                if any(t&B and t&D for t in new):break
                vals.append((sum(bool(t&B) for t in new),sum(bool(t&D) for t in new)))
            else:observed.add(tuple(vals))
    return observed

def check(K,q,F,p,m):
    P=1<<p
    saturated=[];poss=[]
    for T in F:
        w=sum((t&T).bit_count() for t in F if t!=T)
        if w!=3+3*bool(T&P):continue
        opts=[]
        if not T&P:
            pairs=[sum(1<<j for j in e) for e in combinations(vertices(T),2)]
            for low in pairs:
                options={e:2 if e==low else 3 for e in pairs}
                sig=[14-sum(bool(f>>v&1) for f in F)-sum(z for e,z in options.items() if e>>v&1) for v in vertices(T)]
                sigmaq=sum(not(f&T) for f in F)
                if min(sig)<0 or max(sig)>8 or sum(z>=8 for z in [sigmaq,*sig])>1:continue
                opts.append(options)
        else:
            aa,bb=vertices(T^P);A=1<<m[aa];B=1<<m[bb];Q=1<<q
            if any((f&(A|B|Q))==A|B for f in K):return False
            pa=sum((f&(A|B|Q))==A for f in K);pb=sum((f&(A|B|Q))==B for f in K)
            if max(pa,pb)>3:return False
            sigp=sum(not(f&(A|B|Q)) for f in K);sigmaq=sum(not(f&T) for f in F)
            for x in range(4):
                sa=14-sum(bool(t>>aa&1) for t in F)-pa-x;sb=14-sum(bool(t>>bb&1) for t in F)-pb-x
                if min(sa,sb)<0 or max(sa,sb)>8 or sum(z>=8 for z in (sigp,sa,sb,sigmaq))>1:continue
                S=sigp+sa+sb;g=48-S-pa-pb-x
                if not(0<=g<=20 and S+2*g==60):continue
                demand=tuple(sorted((sigp,sa,sb),reverse=True))
                if g==19 and demand in ((8,7,7),(10,6,6)):continue
                opts.append({P|1<<aa:pa,P|1<<bb:pb,1<<aa|1<<bb:x})
        if not opts:return False
        saturated.append(T);poss.append(opts)
    conditions=[];Fm=tuple(F)
    for a in vertices(union(saturated)&~P):
        ids=[j for j,t in enumerate(saturated) if t>>a&1];marked=tuple(saturated[j] for j in ids)
        deg=sum(bool(t>>m[a]&1) for t in K) if a in m else -1
        obs=high_observations(a,Fm,p,marked,deg)
        if not obs:return False
        choices=set()
        for jseq in product(*(range(len(poss[j])) for j in ids)):
            al=tuple(tuple(poss[j][z][(1<<a)|(1<<b)] for b in vertices(saturated[j]^(1<<a))) for j,z in zip(ids,jseq))
            if al in obs:choices.add(jseq)
        if not choices:return False
        conditions.append((ids,choices))
    return any(all(tuple(sel[j] for j in ids) in opts for ids,opts in conditions) for sel in product(*(range(len(w)) for w in poss)))
