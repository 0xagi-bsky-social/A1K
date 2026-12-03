"""Check every eight-block subfamily, including all four-point traces."""
from collections import Counter
from itertools import combinations
from pathlib import Path
d=Path(__file__).resolve().parent
Z=range(5);E=[(1<<i)|(1<<((i+1)%5)) for i in Z]
P=[32|e for e in E]+[s for s in range(32) if s.bit_count()==3 and all(s&e for e in E)]
assert len(P)==10 and len(set(P))==10
def sunflower(a,b,c):return (a&b)==(a&c)==(b&c)
for missing in combinations(P,2):
    K=set(P)-set(missing);H=[t|b for t in K for b in (64,128)]
    abstract={s for s in range(1,64) if s.bit_count()<=4 and not any(s&t==t for t in K) and not any(sunflower(a,b,s) for a,b in combinations(K,2))}
    literal=set()
    for X in combinations(range(12),4):
        x=sum(1<<i for i in X)
        if x&63 and x not in H and not any(sunflower(a,b,x) for a,b in combinations(H,2)):
            literal.add(x&63)
    assert abstract==set(missing)==literal
print('blocks',P,'omission pairs',45,'literal ambient four-sets per pair',495,'all nonzero exterior traces exactly the two missing triples')
