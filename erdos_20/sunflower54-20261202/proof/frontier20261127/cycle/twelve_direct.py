"""Reconstruct all pairs of two-triangle graphs; no rank-three catalogue is used."""
from collections import Counter
from itertools import combinations,permutations

def triangle_edges(sites):
    return [1<<u | 1<<v for tri in (sites[:3],sites[3:]) for u,v in combinations(tri,2)]


def main():
    first=triangle_edges(list(range(6)))
    tallies=Counter()
    for overlap in range(7):
        for places in combinations(range(6),overlap):
            for old in permutations(range(6),overlap):
                mapped=dict(zip(places,old))
                fresh=iter(range(6,12-overlap))
                other=[mapped[j] if j in mapped else next(fresh) for j in range(6)]
                a,b=12-overlap,13-overlap
                rows=[e|(1<<a) for e in first]+[e|(1<<b) for e in triangle_edges(other)]
                tallies['labelings']+=1
                if any((x&y)==(x&z)==(y&z) for x,y,z in combinations(rows,3)):continue
                tallies['sunflower-free bases']+=1
                pairs=[(x&y,x,y) for x,y in combinations(rows,2)]
                for k in range(3):
                    for used in combinations(range(b+1),k):
                        new=sum(1<<t for t in (*used,*range(b+1,b+4-k)))
                        assert new.bit_count()==3
                        tallies['fresh extensions tested']+=1
                        if not any(c==(x&new)==(y&new) for c,x,y in pairs):
                            tallies['admitted']+=1
    print(dict(tallies),'accepted',tallies['admitted'])
    assert tallies['admitted']==0


if __name__=='__main__': main()
