"""Recheck cyclic graph identities, all small Vega degree choices, and every extension frame receipt."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import hashlib
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'frontier20261127/cycle'))
from vega_models import graph,inverse

for k in range(2,20):
    n=3*k-1
    neighborhoods=[sum(1<<((i+j)%n) for j in range(k,2*k)) for i in range(n)]
    assert len(set(neighborhoods))==n
    for i in range(n):
        for j in range(n):
            assert sum((neighborhoods[i+x]>>j)&1 for x in (0,k if i+k<n else k-n,-k))==1+int(i==j)
    edges=[(i,j) for i,j in combinations(range(n),2) if neighborhoods[i]&(1<<j)]
    for (a,b),(c,d) in combinations(edges,2):
        if len({a,b,c,d})<4:continue
        left=neighborhoods[a]|neighborhoods[b]
        if left&(1<<c|1<<d):continue
        assert left|neighborhoods[c]|neighborhoods[d]==(1<<n)-1
print('cyclic base identities and induced edge domination verified at k=2..19')
for i in (2,3):
    for mu,nu in product(range(2),repeat=2):
        k=9*i-6-mu-nu
        if k>19:continue
        A=graph(i,mu,nu)
        assert len({tuple(r) for r in A})==len(A)
        M=inverse(A);scaled=[[k*t for t in row] for row in M]
        assert all(t.denominator==1 for row in scaled for t in row)
        scaled=[[int(t)for t in row]for row in scaled]
        omega=list(map(sum,scaled))
        assert min(omega)>0 and sum(omega)==3*k-1
        assert all(sum(a*b for a,b in zip(row,omega))==k for row in A)
        checked=0
        for extras in product(range(2),repeat=len(A)):
            s=sum(a*b for a,b in zip(extras,omega))
            for low in [-1,*range(len(A))]:
                if low>=0 and extras[low]:continue
                if 19*sum(omega)+s-(omega[low] if low>=0 else 0)!=55*k:continue
                deg=[19+a-int(j==low) for j,a in enumerate(extras)]
                counts=[sum(a*b for a,b in zip(row,deg)) for row in scaled]
                checked+=1
                assert any(x<=0 or x%k for x in counts) or (low>=0 and counts[low]!=k)
        print('Vega',i,mu,nu,'weighted-compatible degree choices',checked,'models 0')
catalog=here.parents[1]/'frontier20261120_push/next/all_links.txt'
raw=[list(map(int,line.split())) for line in catalog.read_text().splitlines()]
for n,d,total in [(17,15,976),(18,16,57),(18,15,1459)]:
    roots=[r[1:] for r in raw if r[0]==d]
    center=1<<(n-1)
    frames=here/f'frames_{n}_{d}.txt'
    answers=here/f'frame_exact_{n}_{d}.out'
    seen=set();types=Counter();nodes=0
    for idx,(record,answer) in enumerate(zip(frames.read_text().splitlines(),answers.read_text().splitlines(),strict=True)):
        root,r,*f=map(int,record.split());pos,label,opts,visited,yes=map(int,answer.split())
        assert idx==pos and root==label and yes==0 and visited>0 and opts>=0
        assert (root,r,tuple(f)) not in seen
        seen.add((root,r,tuple(f)));types[root,r]+=1;nodes+=visited
        assert len(set([r,*f]))==len(f)+1
        assert all(t.bit_count()==4 and t<(1<<n) for t in [r,*f])
        assert [t^center for t in f[:d]]==roots[root]
        assert sum(not(t&r) for t in f)==18 and sum(not(t&r) for t in f[:d])>=d-1
    assert len(seen)==total
    print('board',n,'degree',d,'frames',total,'marked traces',len(types),'nodes',nodes,'all closed','sha256',hashlib.sha256(answers.read_bytes()).hexdigest())
