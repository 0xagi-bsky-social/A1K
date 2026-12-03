"""Check the fixed six-point identities in the near-doubled neighborhood theorem."""
from itertools import combinations
from partial_p10_trace import P,edges,covers,sf
W=63
for V in [31^(1<<i) for i in range(5)]:
    missing=[a for a in covers if a&V==a]
    double=[a for a in P if a not in missing]
    assert len(missing)==2
    for L in range(1,64):
        if L.bit_count()==2:
            assert any(sf(a,b,L) for a,b in combinations(double,2))
        if L.bit_count()==3 and L not in missing and L not in double:
            assert any(sf(a,b,L) for a,b in combinations(double,2))
        if L.bit_count()==1:
            through=[a for a in double if a&L]
            assert any(sf(a,b,L) for a,b in combinations(through,2))
for a in [((1<<i)|(1<<j)) for i,j in combinations(range(7),2)]:
    for b in [((1<<i)|(1<<j)) for i,j in combinations(range(7),2)]:
        unavailable=[]
        for c in range(1<<7):
            if c.bit_count()>2:continue
            ok=(a&b&c)!=0 or any(x!=y and not(c&(x|y)) for x in [1<<i for i in range(7) if a&(1<<i)] for y in [1<<i for i in range(7) if b&(1<<i)])
            if not ok:unavailable.append(c)
        assert len(unavailable)<=2 and all(c.bit_count()==2 for c in unavailable)
print('all five choices of four-site special row checked; all pair and triple witnesses checked')
print('every pair of two-site palettes admits at most two incompatible two-color sets')
