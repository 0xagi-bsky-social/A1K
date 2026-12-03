"""List every prescribed trace of the five to eight remaining rows at the sixteen-point."""
from pathlib import Path
from collections import defaultdict,Counter
from functools import cache
from itertools import permutations,product
import sys
from coverage import here
OPEN=(11,17,19,20,21,23,24,31,32,33,34,35)

@cache
def autos(C):
    n=max(C).bit_length();col=[0]*n
    for rnd in range(n):
        tags={r:tuple(sorted(col[v] for v in range(n) if r>>v&1)) for r in C}
        indices=[(col[v],tuple(sorted(tags[r] for r in C if r>>v&1))) for v in range(n)]
        names=sorted(set(indices));nx=[names.index(z) for z in indices]
        if nx==col:break
        col=nx
    groups=[[v for v in range(n) if col[v]==x] for x in sorted(set(col))]
    g=[];domain=tuple(x for group in groups for x in group);raw=set(C)
    for prod in product(*(permutations(group) for group in groups)):
        image=dict(zip(domain,(x for gg in prod for x in gg)))
        if all(sum(1<<image[v] for v in range(n) if r>>v&1) in raw for r in C):g.append(tuple(image[j] for j in range(n)))
    return g

def run(k):
    shapes=[tuple(map(int,l.split()[1:])) for l in (here/f'shapes19_{k}.txt').open()]
    positions=defaultdict(dict);out=defaultdict(set);profile_counts=Counter()
    for l in (here/f'pointslices19_{k}.txt').open():
        i,s,j,n,*seq=map(int,l.split())
        if i in OPEN:positions[i][s]=(j,seq)
    for i,coords in positions.items():
        with (here/f'group_{i}.txt').open() as f:
            K=list(map(int,next(f).split()));ng=int(next(f));gen=[list(map(int,next(f).split())) for _ in range(ng)]
        for m in gen:assert {sum(1<<m[v] for v in range(17) if r>>v&1) for r in K}==set(K)
        seen=set()
        for s,(j,seq) in coords.items():
            if s in seen:continue
            queue=[s];seen.add(s)
            for r in queue:
                vs=[v for v in range(17) if r>>v&1]
                for perm in gen:
                    t=sum(1<<perm[v] for v in vs);assert coords[t][0]==j
                    if t not in seen:seen.add(t);queue.append(t)
            n=len(seq);mask=(1<<n)-1;C=shapes[j];assert n==max(C).bit_length()
            traces=[r&~s for r in K if r&s];fixed={v:m for m,v in enumerate(seq)}
            assert len(traces)==16-k and max(r.bit_count() for r in traces)<=2
            extra=sorted({v for r in traces for v in range(17) if r>>v&1 and v not in fixed})
            assert len(extra)<=13-n;data=[[v for v in range(17) if r>>v&1] for r in traces]
            for perm in autos(C):
                remap={v:perm[pos] for v,pos in fixed.items()}
                for inj in permutations(range(n,13),len(extra)):
                    m=dict(remap);m.update(zip(extra,inj));out[j].add(tuple(sorted(sum(1<<m[v] for v in vs) for vs in data)))
            profile_counts[j]+=len(queue)
        assert seen==set(coords)
    for j,patterns in sorted(out.items()):
        with (here/f'positive_{k}_{j}.txt').open('w') as f:
            for t in sorted(patterns):print(*t,file=f)
        print(k,j,'physical',profile_counts[j],'patterns',len(patterns),'automorphisms',len(autos(shapes[j])),flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:run(int(k))
