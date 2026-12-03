"""Codegree bounds for every fixed subset of an 18-site board conditional on a selected row."""
from collections import Counter,defaultdict
from itertools import combinations
from math import comb
from low_roles import shape,common

SEVEN={(3,5,6,24),(3,5,24,40),(3,5,10,20),(3,5,10,12)}

def add(N,B,root,Y,relevant,units,ix,profiles,cut,c60=False,external10=False,minimum8=False,all10=False):
    n=max(root).bit_length()
    near_min=[7 if shape(common(root,a)) in SEVEN else 8 for a in range(n)] if N==56 else [6]*n
    if c60:
        near_min=[8]*n if N==56 else [7]*n
    if external10:
        assert N==56 and c60
        near_min=[9]*n
    if all10:
        assert N==56 and external10
        near_min=[10]*n
    if minimum8:
        assert N==55 and c60
        near_min=[8]*n
    mass=Counter()
    for r in relevant:
        k=4-r.bit_count()
        sums=defaultdict(Counter)
        for u in Y:
            l=4-u.bit_count()
            ordinary=[1<<i for i in range(n) if u>>i&1]
            for h,edge,w in profiles[r][u]:
                if h>k or l-h>B-k:continue
                for s in range(min(3,len(ordinary))+1):
                    for pts in combinations(ordinary,s):
                        S=sum(pts)
                        for i in range(min(h,3-s)+1):
                            for j in range(min(l-h,3-s-i)+1):
                                if s+i+j:
                                    sums[S,i,j][edge]+=comb(h,i)*comb(l-h,j)*w
        # Include empty pair sums, crucial if a site is forced to have positive degree.
        for S in [0]+[1<<i for i in range(n)]:
            if S:sums[S,0,0]
            else:
                if k:sums[S,1,0]
                if B>k:sums[S,0,1]
        for (S,i,j),row in sums.items():
            s=S.bit_count();m=s+i+j;den=comb(k,i)*comb(B-k,j)
            assert den
            chosen=int((S&r)==S and j==0)
            known=sum((S&f)==S for f in root) if i+j==0 else 0
            upper=(14,6,2)[m-1]
            U=row.copy();U[ix[r]]-=(upper-known-chosen)*den*units[r];cut(U,0)
            mass['upper']+=1
            if m==1:
                lower=near_min[S.bit_length()-1] if S else (9 if c60 else 8) if N==56 else (8 if c60 else 6) if i else 0
                if external10 and not S:lower=10
                if lower:
                    L=Counter({e:-w for e,w in row.items()})
                    L[ix[r]]+=(lower-known-chosen)*den*units[r];cut(L,0);mass['lower']+=1
    return dict(mass)
