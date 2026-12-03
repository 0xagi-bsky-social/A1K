"""Exact three-cell deficiency tests and isomorphism of the common pair link at the lowest possible second degree."""
from itertools import permutations
from pathlib import Path
from functools import cache
from collections import defaultdict
from local_geometry import admissible,TOP,H
def vertices(mask):return tuple(i for i in range(mask.bit_length()) if mask>>i&1)
@cache
def shape(edges):
    masks=sorted(set(i for e in edges for i in vertices(e)))
    return min(tuple(sorted(sum(1<<pi[masks.index(i)] for i in vertices(e)) for e in edges)) for pi in permutations(range(len(masks))))
def common(F,p):return tuple(sorted(t^(1<<p) for t in F if t>>p&1))
def run():
    for N in (55,56):
        d=N-50;patterns=defaultdict(set)
        for l in (TOP/'complete_through15.txt').read_text().splitlines():
            n,*F=map(int,l.split())
            if n!=d:continue
            for p in range(max(F).bit_length()):
                edges=common(F,p)
                if edges and admissible(F,p,N):
                    patterns[shape(edges)].add(tuple(F))
        print('order',N,'degree',d,'surviving physical shapes',len(set.union(*patterns.values())), 'common graphs',sorted(patterns))
        if N==56:
            assert len(patterns)==1
            graph=next(iter(patterns));assert len(graph)==4 and max(graph).bit_length()==6
        for a in range(11):
            root=tuple(map(int,(H.parent/f'first_{a}.txt').read_text().split()))
            labels=[x for x in range(max(root).bit_length()) if shape(common(root,x)) in patterns]
            print('root',a,'compatible ordinary sites',labels)
            if N==56 and a>=2:assert not labels
if __name__=='__main__':run()
