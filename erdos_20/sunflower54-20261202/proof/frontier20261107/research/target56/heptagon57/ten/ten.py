from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from eleven_ambient import admissible


def collect(base,pool,out):
    if len(base)==10:
        out.append(base)
        return
    while len(base)+len(pool)>=10:
        x=pool.pop()
        nextbase=base+[x]
        collect(nextbase,[v for v in pool if admissible(v,nextbase,2)],out)


def canonical(f):
    size=max(f).bit_length()
    deg=[sum(x>>i&1 for x in f) for i in range(size)]
    blocks=[[i for i in range(size) if deg[i]==k] for k in sorted(set(deg),reverse=True)]
    best=None
    for domain in product(*(permutations(bl) for bl in blocks)):
        seq=sum(domain,())
        image=tuple(sorted(sum(1<<j for j,i in enumerate(seq) if x>>i&1) for x in f))
        if best is None or image<best:best=image
    return best


def catalogue():
    faces=[sum(1<<i for i in q) for q in combinations(range(4),3)]
    seen=[]
    for n in range(1,5):
        for counts in combinations_with_replacement((1,2),n):
            site=3 if n==1 else 4
            b=[]
            for m,face in zip(counts,faces):
                for _ in range(m):
                    b.append(face|1<<site)
                    site+=1
            pool=[v for v in range(1<<site) if v.bit_count()==4 and admissible(v,b,2)]
            collect(b,pool,seen)
    orbits=sorted(set(canonical(x) for x in seen))
    return len(seen),orbits


if __name__=='__main__':
    total,orbits=catalogue()
    print('pointed',total,'isomorphism types',len(orbits))
    for i,h in enumerate(orbits):
        n=max(h).bit_length()
        tt=[u for u in range(1<<n) if u.bit_count()<=4 and admissible(u,h,1)]
        tt=[u for u in tt if not all((u&v).bit_count()>=2 for v in h)]
        print(i,n,len(tt),[sum(u.bit_count()==m for u in tt) for m in (1,2,3,4)])
    (HERE/'catalogue.json').write_text(json.dumps(orbits,indent=1)+'\n')
