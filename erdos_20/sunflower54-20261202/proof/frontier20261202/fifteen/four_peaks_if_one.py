"""Four pairwise codegree-one maxima would need a compatible pair of three-mark singleton stars."""
from itertools import combinations
from pathlib import Path
from collections import Counter
p=Path(__file__).resolve().parent
K=[list(map(int,l.split()[1:]))for l in (p.parents[1]/'frontier20261120_push/next/all_links.txt').open()if l.startswith('15 ')]
peak={}
for i,k in enumerate(K):
    sites=[z for z in range(max(k).bit_length())if sum(bool(r>>z&1)for r in k)==1]
    if len(sites)<3:continue
    assert all(all((r&sum(1<<z for z in a)).bit_count()<=1 for r in k)for a in combinations(sites,3))
    peak[i]=sites
def slices(k,m):
    row,= [r for r in k if r>>m&1]
    a,b=(z for z in range(row.bit_length()) if z!=m and row>>z&1)
    ans=[]
    for x,y in ((a,b),(b,a)):
        ans.append(tuple(sum(1 for r in k if not r>>m&1 and (r>>x&1)+2*(r>>y&1)==j) for j in range(4)))
    return ans
raw=(p/'cells15_peakcap3.bin').read_bytes();valid=set()
for at in range(0,len(raw),16):
    c=raw[at:at+16]
    D=[sum(v for m,v in enumerate(c)if m>>i&1)for i in range(4)]
    if D.count(15)!=2 or min(D)<8:continue
    if any(2*c[0]+sum(c[1<<j]for j in range(4)if j!=i)>60 for i in range(4)):continue
    p0,q=(i for i in range(4)if D[i]==15)
    b=(1<<p0)|(1<<q)
    if sum(v for m,v in enumerate(c)if (m&b)==b)!=1:continue
    a0,b0=(j for j in range(4)if j not in (p0,q))
    for a,b in ((a0,b0),(b0,a0)):
        z=tuple((1<<a if j&1 else 0)|(1<<b if j&2 else 0) for j in range(4))
        w=tuple(c[(1<<p0)|j]for j in z),tuple(c[(1<<q)|j]for j in z)
        valid.add(w);valid.add(w[::-1])
marked=[(i,y)for i,k in peak.items()for y in k];live=[]
for i,y in marked:
    for j,z in marked:
        if (i,y)>(j,z):continue
        if any((a,b)in valid for a in slices(K[i],y)for b in slices(K[j],z)):live.append((i,y,j,z))
print('three-singleton types',len(peak),'marked roots',len(marked),'legal oriented two-corner records',len(valid),'surviving unordered marked pairs',len(live),'type pairs',sorted({(i,j)for i,y,j,z in live}),flush=True)
(p/'four_peak_singleton_pairs.txt').write_text(''.join(' '.join(map(str,r))+'\n'for r in live))
