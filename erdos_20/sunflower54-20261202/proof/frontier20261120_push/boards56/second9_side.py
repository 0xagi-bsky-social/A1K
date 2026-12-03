"""A six-site side of a high centre, with every possible collection of internal four-sets."""
from itertools import permutations,combinations
from collections import Counter
from q8_domains import F
from pathlib import Path
H=Path(__file__).resolve().parent
def bit(s):return sum(1<<i for i in s)
def sf(a,b,c):return a&b==a&c==b&c
def enum():
    p=6;pb=1<<p;faces=[bit(f) for f in sorted(F)];assert faces[0]==7
    orientations={frozenset(bit(pi[i] for i in f) for f in F) for pi in permutations(range(6))}
    k4=[bit(s) for s in combinations(range(6),4)];full=Counter()
    for damage in [False,True]:
        ps=[pb|f for f in (faces[1:] if damage else faces)]
        template=[]
        for q in range(6):
            qb=1<<q;s=[i for i in range(7) if i!=q]
            actual={r^qb for r in ps if r&qb}
            completions=[z for z0 in orientations if actual <= (z:={bit(s[i] for i in range(6) if r>>i&1) for r in z0})]
            assert len(completions)==1
            potential={r|qb for r in completions[0] if not(r&pb)}
            assert len(potential)==5
            need=9-len(actual)
            template.append((bit(k4.index(t) for t in potential),need))
            for R in potential:full[damage,R]+=1
        assert all(full[damage,R]==2 for R in k4)
        pairbad=[bit((i,j)) for i,j in combinations(range(15),2) if any(sf(k4[i],k4[j],x) for x in ps)]
        triplebad=[bit((i,j,k)) for i,j,k in combinations(range(15),3) if sf(k4[i],k4[j],k4[k])]
        census=Counter();top=set()
        for M in range(1<<15):
            if any(M&s==s for s in pairbad) or any(M&s==s for s in triplebad):continue
            active=tuple(i for i,(a,n) in enumerate(template) if (M&a).bit_count()>=n)
            census[len(active),M.bit_count()]+=1
            if active:top.add(active)
        print('P',len(ps),'internals high-count/size',sorted(census.items()),'high subsets',sorted(top))
if __name__=='__main__':enum()
