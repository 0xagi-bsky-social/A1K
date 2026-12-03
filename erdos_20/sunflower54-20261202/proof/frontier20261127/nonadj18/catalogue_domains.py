"""Reconstruct rank-three type domains and verify support orbits by their exact weights."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from sys import argv
here = Path(__file__).resolve().parent
old = here.parent.parent / 'frontier20261120_push' / 'next' / 'nine'
def components(edges):
    pending = set(edges)
    answer=[]
    while pending:
        start=pending.pop()
        block={start}
        support=start
        while True:
            neighbors={edge for edge in pending if edge&support}
            if not neighbors:break
            for edge in neighbors: support |= edge
            pending-=neighbors
            block|=neighbors
        sites=[i for i in range(support.bit_length()) if support>>i&1]
        block=tuple(sorted(sum(1<<j for j,v in enumerate(sites) if edge>>v&1) for edge in block))
        answer.append((tuple(sites),block))
    return sorted(answer,key=lambda pair:(-len(pair[1]),pair[0]))
@cache
def orbit(edges):
    n=max(edges).bit_length()
    triples=list(combinations(range(n),3))
    labels={sum(1<<v for v in tri):i for i,tri in enumerate(triples)}
    ee=[tuple(i for i in range(n) if m>>i&1) for m in edges]
    patterns=set()
    auto=[]
    ident=sum(1<<labels[edge] for edge in edges)
    for pi in permutations(range(n)):
        image=sum(1<<labels[(1<<pi[a])|(1<<pi[b])|(1<<pi[c])] for a,b,c in ee)
        patterns.add(image)
        if image==ident:auto.append(pi)
    return frozenset(patterns),tuple(auto)
def fileints(path):
    return tuple(map(int,path.read_text().split()))
def main():
    types=[]
    names={}
    for k in range(4):
        blocks=components(fileints(here/f'first_{k}.txt'))
        pair=[]
        for name,(_,e) in zip((('9','9'),('10','8a'),('10','8b'),('10','q'))[k],blocks):
            patterns,_=orbit(e)
            assert patterns==set(fileints(here/f'orient_{name}.txt'))
            names[patterns]=name
            pair.append(patterns)
        types.append(pair)
    physical=(old/'eligible_18.txt').read_text().splitlines()
    source=[tuple(orbit(e)[0] for _,e in components(map(int,line.split()))) for line in physical]
    assert sorted(map(lambda p:tuple(map(min,p)),source))==sorted(tuple(map(min,p)) for p in types)
    print('verified complete eighteen-star catalogue',len(types))
    physical=(old/'eligible_17.txt').read_text().splitlines()
    with (here/'shapes17.txt').open('w') as out:
        for i,line in enumerate(physical):
            found=[]
            for sites,e in components(map(int,line.split())):
                patterns,_=orbit(e)
                if patterns not in names:
                    name=('seven_' if len(sites)==7 else 'six_')+str(i)
                    names[patterns]=name
                    (here/f'orient_{name}.txt').write_text(''.join(f'{x}\n' for x in sorted(patterns)))
                found.append(names[patterns])
            print(*found,file=out)
            print('seventeen',i,*found)
    if '--weights' not in argv:return
    for k in range(4):
        blocks=components(fileints(here/f'first_{k}.txt'))
        def info():
            saved=[]
            for sites,e in blocks:
                group=orbit(e)[1]
                @cache
                def rep(w,g=group):
                    orbit_w={tuple(w[i] for i in perm) for perm in g}
                    return min(orbit_w),len(orbit_w)
                saved.append((sites,rep))
            return saved
        lookup=info()
        n=sum(len(sites) for sites,_ in blocks)
        for size in 6,7:
            count=Counter()
            seen=set()
            for line in (here/f'boards_{k}_{size}.txt').read_text().splitlines():
                v,*labels=map(int,line.split())
                left,right=labels[:6],labels[6:]
                assert len(right)==size and len(set(labels))==len(labels) and set(range(n))|set(labels)==set(range(v))
                assert sorted(x for x in labels if x>=n)==list(range(n,v))
                first,second=set(left),set(right)
                w=tuple(int(x in first)+2*int(x in second) for x in range(n))
                h,j=[rep(tuple(w[i] for i in sites)) for sites,rep in lookup]
                key=(h[0],j[0])
                weight=h[1]*j[1]
                if k==0:
                    key=tuple(sorted(key))
                    if key[0]!=key[1]:weight*=2
                assert key not in seen
                seen.add(key)
                count[w.count(1),w.count(2)]+=weight
            truth={(a,b):comb(n,a)*comb(n-a,b) for a in range(7) for b in range(size+1) if a+b<=n}
            assert count==truth
            print('orbit weights',k,size,len(seen),sum(count.values()))

if __name__=='__main__':main()
