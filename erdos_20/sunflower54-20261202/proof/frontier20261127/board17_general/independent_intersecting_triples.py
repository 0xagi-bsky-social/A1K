"""Generate all small intersecting sunflower-free triple systems by one-row extension."""
from collections import defaultdict,Counter
from itertools import permutations,combinations,product
from functools import cache
from pathlib import Path
P=Path(__file__).resolve().parent
@cache
def canon(rr):
    rr=tuple(sorted(rr));points=sorted({i for r in rr for i in range(r.bit_length()) if r>>i&1})
    d={i:sum(r>>i&1 for r in rr) for i in points}
    groups=defaultdict(list)
    for i in points:
        trace=tuple(sorted(tuple(sorted(d[k] for k in points if k!=i and r>>k&1)) for r in rr if r>>i&1))
        groups[d[i],trace].append(i)
    cells=[groups[key] for key in sorted(groups)];word=None
    for subnet in product(*(permutations(c) for c in cells)):
        names=[j for tup in subnet for j in tup];p={j:1<<i for i,j in enumerate(names)}
        s=tuple(sorted(sum(p[j] for j in points if r>>j&1) for r in rr))
        if word is None or s<word:word=s
    return word
def bad(a,b,c):return (((a&b)|(a&c)|(b&c))&~(a&b&c))==0
def main():
    layer={(7,)};old=defaultdict(set)
    for line in (P.parents[1]/'frontier20261120_push/next/all_links.txt').open():
        d,*rr=map(int,line.split())
        if d>10 or not all(u&v for u,v in combinations(rr,2)):continue
        old[d].add(canon(tuple(rr)))
    lines=[]
    for d in range(1,11):
        print('size',d,'isomorphism classes',len(layer),'spans',dict(Counter(max(f).bit_length() for f in layer)),flush=True)
        assert layer==old[d]
        lines.extend((d,rr) for rr in sorted(layer))
        nxt=set()
        for rr in layer:
            s=max(rr).bit_length()
            for a,b,c in combinations(range(s+2),3):
                T=(1<<a)|(1<<b)|(1<<c)
                if T in rr or any(not (T&v) for v in rr) or any(bad(T,u,v) for u,v in combinations(rr,2)):continue
                nxt.add(canon(tuple(sorted((*rr,T)))))
        layer=nxt
    assert not layer
    (P/'independent_intersecting_bank.txt').write_text(''.join(' '.join(map(str,(d,*rr)))+'\n' for d,rr in lines))
    print('size eleven has zero extensions; classes match the independent project catalogue',flush=True)
if __name__=='__main__':main()
