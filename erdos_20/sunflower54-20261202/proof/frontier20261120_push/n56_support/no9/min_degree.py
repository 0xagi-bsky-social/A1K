"""Check the uniquely forced corner at a site of degree two in the 56-row branch."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
P=Path(__file__).resolve().parent;sys.path.insert(0,str(P));from dual import domain
T,B,S,rows=domain(56,16,20,43);deg=T[:,0]
for d in (1,2,3):
    ss=[z for z in S if z[0]==d];rr=rows[(deg[rows]==d).any(axis=1)]
    print('degree',d,'star classes',[(t[1],t[2])for t in ss],'row types',len(rr),'other degree words',Counter(tuple(deg[r])for r in rr))
if True:
    r=rows[deg[rows[:,0]]==2];assert len(r)==1 and tuple(deg[r[0]])==(2,16,16,16) and tuple(B[r[0]])==(9,71,71,71)
    tok=r[0,1];assert len(set(r[0,1:]))==1
    maxmodels=[]
    for l in (P.parents[1]/'stars/eligible_16.txt').open():
        s=list(map(int,l.split()))
        for m in s:
            h=Counter(m&a for a in s if a!=m);z=tuple(sorted(4*h[m^(1<<j)]+h[1<<j]for j in range(m.bit_length())if m>>j&1))
            if z!=tuple(T[tok,1:]):continue
            co={j:sum(bool(a&(1<<j))for a in s)for j in range(m.bit_length())if m>>j&1}
            if sorted(co.values())!=[1,5,5]:continue
            y=1<<next(j for j,n in co.items()if n==1);hu=m^y;H=[a for a in s if a&hu];one=[a^hu for a in H if (a&hu)==hu];assert len(one)==2 and y in one
            ds=[a^((a&hu)) for a in H if (a&hu).bit_count()==1];assert len(H)==8 and len(ds)==6 and len(set(ds))==3
            mid=0
            for a in ds:mid|=a
            assert mid.bit_count()==3 and len(set(ds))==3 and all(q.bit_count()==2 for q in ds)
            assert all(any(a==(j|e) for a in H)for j in (hu&-hu,hu^(hu&-hu))for e in set(ds))
            rem=set(s)-set(H);assert len(rem)==8 and all(a&b for a,b in combinations(rem,2))
            maxmodels.append((s,m))
    print('recognized degree-two row corner',tuple(T[tok]),'literal Q8 corners with genuinely private leaf',len(maxmodels),'in',len(set(tuple(s)for s,m in maxmodels)),'sixteen-star types')
