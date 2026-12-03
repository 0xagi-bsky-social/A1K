"""Conditional physical q-star overlap vectors at each ordinary site of an exterior row."""
from collections import Counter
def add(blocks,relevant,units,ix,profiles,stabs,sites,named,im):
    summary=[]
    for r in relevant:
        for q in range(r.bit_length()):
            if not(r>>q&1) or q!=min(g[q] for g in stabs[r]):continue
            a,inv,_=sites[q];mask,key,domain=named[a]
            signature=key[im(r,inv)&mask]
            physical=domain.get(signature,set())
            z=[Counter({ix[r]:units[r]}),Counter(),Counter(),Counter()]
            for u,opts in profiles[r].items():
                if not(u>>q&1):continue
                for h,j,m in opts:
                    k=(r&u).bit_count()+h;assert 1<=k<=3
                    z[k][j]+=m
            scale=units[r];pats=[()]+[tuple((i,w*scale) for i,w in enumerate((1,*v)) if w) for v in sorted(physical)]
            blocks.append(([tuple(sorted(row.items())) for row in z],pats));summary.append(len(pats))
    return summary
