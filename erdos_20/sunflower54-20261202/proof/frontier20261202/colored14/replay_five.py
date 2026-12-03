"""Independent integer verification of the two exceptional degree-nine links and the peak weight ceiling."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import struct
p=Path(__file__).resolve().parent
raw=[list(map(int,l.split()))for l in (p.parents[1]/'frontier20261120_push/next/all_links.txt').open()]
def w(K):
    intersections=Counter((x&y).bit_count()for x,y in combinations(K,2))
    return 3*len(K)**2+6*intersections[0]-2*intersections[2]
bounds={}
for d,*K in raw:
    if d!=14:continue
    c=[sum(bool(b&(1<<j)) for b in K)for j in range(16)]
    for pts in combinations(range(16),4):
        if max(c[j]for j in pts)>2:continue
        sel=sum(1<<j for j in pts)
        use=[1+(sel&r).bit_count()for r in K]
        # Sum of this charge over the five marked centres equals twelve times their union size.
        charge=sum(12//t for t in use)
        bounds[charge]=max(bounds.get(charge,-1),w(K))
dp={0:0}
for _ in range(5):
    q={}
    for x,v in dp.items():
        for y,u in bounds.items():
            if x+y<=660:q[x+y]=max(q.get(x+y,-1),v+u)
    dp=q
print('peak share charges',sorted(bounds.items()),'sum bound',max(dp.values()),flush=True)
assert max(dp.values())==4240
for degrees,minimum in [([9]+[12]*2+[13]*9+[14]*5,359),([9,11]+[13]*10+[14]*5,357)]:
    counts=Counter(degrees);allowed=set()
    for c in struct.iter_unpack('16B',(p/'cells17.bin').read_bytes()):
        if c[0]!=18:continue
        D=[sum(v for m,v in enumerate(c) if m>>i&1)for i in range(4)]
        if Counter(D)-counts or 9 not in D:continue
        if any(sum(v for m,v in enumerate(c)if (m&(1<<i|1<<j))==(1<<i|1<<j))>2 for i,j in combinations(range(4),2)if D[i]==D[j]==14):continue
        i=D.index(9)
        allowed.add(tuple(sorted((c[(1<<i)|(1<<j)]+4*c[15-(1<<j)],D[j]==14)for j in range(4)if i!=j)))
    shapes=passed=assignments=0
    for d,*K in raw:
        if d!=9 or max(K).bit_length()>16 or w(K)<minimum:continue
        shapes+=1
        for pts in combinations(range(16),5):
            assignments+=1;ok=True
            for T in K:
                pattern=[]
                for j in range(16):
                    unit=1<<j
                    if not T&unit:continue
                    hist=Counter(T&U for U in K if U!=T)
                    pattern.append((hist[unit]+4*hist[T^unit],j in pts))
                if tuple(sorted(pattern))not in allowed:ok=False;break
            passed+=int(ok)
    print('degree-nine minimum weight',minimum,'shapes',shapes,'5-site assignments',assignments,'allowed corners',len(allowed),'passing',passed,flush=True)
    assert passed==0
