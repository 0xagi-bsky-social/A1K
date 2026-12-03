"""Reconstruct all corners of a 56-family row containing a site of degree two."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path

HERE=Path(__file__).resolve().parent

def physical():
    tags=defaultdict(set); roots=defaultdict(set);index=Counter()
    for l in (HERE/'all_links.txt').open():
        d,*rows=map(int,l.split()); idx=index[d];index[d]+=1
        if d>14:continue
        for r in rows:
            overlaps=Counter(r&s for s in rows if s!=r)
            tag=tuple(sorted(4*overlaps[r^(1<<k)]+overlaps[1<<k] for k in range(r.bit_length()) if r>>k&1))
            tags[tag].add(d)
            if d==14:roots[tag].add(idx)
    return tags,roots

def reconstruct():
    tags,roots=physical(); sites=range(4);pairs=list(combinations(sites,2)); outcomes=set(); generated=0
    for triples in product(range(2),repeat=4):
        # h[j] rows have precisely R\{j} as their intersection with R.
        if sum(triples[1:])>1:continue
        for edges in product(range(4),repeat=6):
            pair=dict(zip(pairs,edges));t=sum(triples);e=sum(edges)
            if sum(triples[1:])+sum(pair[0,j] for j in (1,2,3))>1:continue
            choices=[];rowtags=[]
            for i in sites:
                adjoining=[(j,pair[tuple(sorted((i,j)))]) for j in sites if j!=i]
                tag=tuple(sorted(4*triples[j]+v for j,v in adjoining));rowtags.append(tag)
                known=1+t-triples[i]+sum(v for j,v in adjoining)
                choices.append([d for d in tags.get(tag,()) if 0<=d-known<=10 and (i or d==2)])
            for degrees in product(*choices):
                singletons=sum(degrees)-4-3*t-2*e
                mates=56-1-t-e-singletons
                if not 0<=mates<=20:continue
                generated+=1;outcomes.add(tuple(sorted(zip(degrees,rowtags))))
    print('admissible labeled corners',generated,'unordered types',len(outcomes))
    assert len(outcomes)==4
    allowed=set()
    for row in sorted(outcomes):
        print(row)
        repeated={tag for (d,tag),mult in Counter(row).items() if d==14 and mult>=2}
        assert len(repeated)==1;allowed.update(repeated)
    assert allowed=={(0,1,2),(1,1,4)}
    for key in sorted(allowed):print('rank-14 roots with token',key,sorted(roots[key]))
    assert set.union(*(roots[tag] for tag in allowed))=={2,5,8,16,18,19}

if __name__=='__main__':reconstruct()
