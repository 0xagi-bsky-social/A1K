"""Enumerate orbit representatives of the full private-clone Hall cuts for a complete point link."""
from pathlib import Path
from collections import Counter
import sys
H=Path(__file__).resolve().parent;sys.path.insert(0,str(H.parents[1]/'structure'))
from clone_hall_cuts import blocker_masks
def cuts(N,root,Y,G,im,units,ix,cut,connected=False,robust=False,small=False,short_hall=False):
    where={r:i for i,r in enumerate(root)};filt=tuple(blocker_masks(root,Y))
    halves=[[i for i,t in enumerate(root) if (t<64)==flag] for flag in (True,False)]
    actions={tuple(where[im(t,g)] for t in root) for g in G}
    def subset_reps(half):
        idx={v:j for j,v in enumerate(half)};local={tuple(idx[g[v]] for v in half) for g in actions}
        left=set(range(1<<len(half)));rep=[];covered=0
        while left:
            s=min(left);sites=[i for i in range(len(half)) if s>>i&1]
            orbit={sum(1<<g[i] for i in sites) for g in local};assert orbit<=left;left-=orbit;covered+=len(orbit)
            rep.append(sum(1<<half[i] for i in sites))
        assert covered==1<<len(half);return rep,local
    A,GA=subset_reps(halves[0]);B,GB=subset_reps(halves[1]);assert len(actions)==len(GA)*len(GB)
    cache={}
    for s in A:
        for t in B:
            S=s|t
            if not S:continue
            if short_hall and s and t and 3<S.bit_count()<len(root)-2:continue
            mass=tuple(j for j,mask in enumerate(filt) if mask&S)
            if len(mass)==len(Y):continue
            cache[mass]=max(cache.get(mass,0),S.bit_count()+N-54)
    for mass,rhs in cache.items():
        row=Counter()
        for j in mass:row[ix[Y[j]]]-=units[Y[j]]
        cut(row,-rhs)
    if not connected:return (len(A),len(B),len(cache))
    assert N==56
    # A trace fails to cross a bipartition precisely if the chosen part
    # is a union of the components of its edge graph.
    full=(1<<len(root))-1
    subsets={s|t for s in A for t in B if 0<(s|t)<full}
    if small:
        sides={sum(1<<j for j in half) for half in halves}
        subsets={S for S in subsets if min(S.bit_count(),(full^S).bit_count())<=2 or S in sides}
    if robust:
        from robust_split import add
        return (len(A),len(B),len(cache),*add(root,Y,ix,units,subsets,cut))
    crosses={s:Counter() for s in subsets}
    for D in Y:
        components=[1<<j for j in range(len(root))]
        for i,a in enumerate(root):
            for j,b in enumerate(root[:i]):
                if a&b!=a&D or a&b!=b&D:continue
                fi=next(k for k,c in enumerate(components) if c>>i&1)
                fj=next(k for k,c in enumerate(components) if c>>j&1)
                if fi!=fj:
                    components[fi]|=components[fj]
                    components.pop(fj)
        if len(components)==len(root):continue
        for S in subsets:
            if any((S&c) and (S&c)!=c for c in components):
                crosses[S][ix[D]]-=units[D]
    for row in crosses.values():cut(row,-1)
    return (len(A),len(B),len(cache),len(subsets),len({tuple(sorted(x.items())) for x in crosses.values()}))
