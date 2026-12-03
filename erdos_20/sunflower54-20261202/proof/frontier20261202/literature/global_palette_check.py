"""Elementary projections and the per-color singleton-trace obstruction."""
from itertools import combinations
from partial_p10_trace import P,sf
for A in P:
    D=[T for T in P if T!=A]
    singles=[T for T in D if (T&A).bit_count()==1]
    assert len(singles)==6
    for L in range(1,64):
        if L.bit_count()==2 or (L.bit_count()==3 and L not in P):
            assert any(sf(T,B,L) for T,B in combinations(D,2))
    for T in singles:
        q=T&A
        assert any(T&B==q and B&q for B in D if B!=T)
c=[1<<i for i in range(6)]
palette=[a|b for a,b in combinations(c,2)]
for U in palette:
    for V in palette:
        for x in c:
            if not x&U:continue
            bad=[]
            for C in range(1<<len(c)):
                if C&x or C.bit_count()>2:continue
                if U&V&C:continue
                if any(a!=b and (a|b)&C==0 for a in c if a&U for b in c if b&V):continue
                bad.append(C)
            assert len(bad)<=1 and all(z.bit_count()==2 for z in bad)
print('10 deficient projections; all pair and triple traces; 450 palette-color flags; each has at most one two-site obstruction avoiding its designated color')
