"""Glue compulsory triple traces of seven maximum points under common multiplicity at most three."""
from itertools import combinations,permutations
from collections import Counter
from pathlib import Path
here=Path(__file__).resolve().parent
K=[list(map(int,l.split()[1:]))for l in (here.parents[1]/'frontier20261120_push/next/all_links.txt').open()if l.startswith('15 ')]
def colored(v):
    all=[]
    for i,k in enumerate(K):
        elig=[j for j in range(v-1)if sum(bool(r&1<<j)for r in k)<=3]
        for a in combinations(elig,6):
            marked=sum(1<<j for j in a);trace=tuple(sorted(sum(1<<i for i,z in enumerate(a)if r>>z&1)for r in k))
            price=sum(12//(1+b.bit_count())for b in trace);all.append((price,i,a,trace))
    return all
def solve(v):
    eight_min=min(sum(12//(1+((sum(1<<z for z in a))&r).bit_count())for r in k) for k in K for a in combinations([j for j in range(v-1) if sum(bool(r&1<<j)for r in k)<=3],7))
    print('eight-site subsystems: lower price',eight_min,'total lower',eight_min*8,'capacity',660,flush=True)
    assert eight_min*8>660
    all=colored(v);lower=min(t[0]for t in all)
    viable=[x for x in all if x[0]+lower*6<=55*12]
    good=[x for x in viable if x[0]==lower];other=min(t[0]for t in viable if t[0]>lower)
    ng=7-(55*12-7*lower)//(other-lower)
    print('board',v,'minimum',lower,'next',other,'local choices',len(viable),'at least',ng,'minimizers',[(i,a)for c,i,a,tr in good],flush=True)
    assert lower==92 and other==98 and ng==5 and len(good)==1
    # Every triple of peaks has at least one of the first five points. The auxiliary
    # hypergraph stores presence of the corresponding three-peak row.
    points=tuple(range(7));trs=list(combinations(points,3));id3={S:i for i,S in enumerate(trs)}
    domain=[];touch=[]
    for p in points:
        u=tuple(z for z in points if z!=p);tm=sum(1<<i for i,s in enumerate(trs)if p in s);touch.append(tm)
        options=set()
        for c,i,a,rows in good if p<ng else viable:
            # Any row containing four peaks would meet one of the five minimum points.
            # Every three-peak row also meets one of them, and is simple on the peaks.
            if any(r.bit_count()>2 for r in rows):continue
            double=[r for r in rows if r.bit_count()==2]
            if len(set(double))!=len(double):continue
            for w in permutations(u):
                mask=sum(1<<id3[tuple(sorted((p,*(w[j] for j in range(6)if b>>j&1))))] for b in double)
                options.add((mask,c))
        domain.append(sorted(options))
    print('vertex domains',list(map(len,domain)),flush=True)
    solutions=Counter();nodes=0
    def go(at,decided,word,cost):
        nonlocal nodes
        nodes+=1
        if at==7:
            solutions[(word.bit_count(),cost)]+=1;return
        for mask,c in domain[at]:
            if cost+c+lower*(6-at)>660:continue
            if (mask^word)&decided&touch[at]:continue
            go(at+1,decided|touch[at],word|mask,cost+c)
    go(0,0,0,0)
    print('gluing nodes',nodes,'complete consistent cost/trace combinations',sum(solutions.values()),'profiles',dict(solutions),flush=True)
for v in (17,18):solve(v)
