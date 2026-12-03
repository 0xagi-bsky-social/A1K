"""Independently check both degree thresholds in the unfiltered physical catalogue."""
from pathlib import Path
from itertools import combinations
from collections import Counter
D=Path(__file__).resolve().parent
def support(F):return {v for r in F for v in range(r.bit_length()) if r>>v&1}
def run():
    data=[list(map(int,l.split())) for l in (D.parents[1]/'single18/complete_through15.txt').read_text().splitlines()]
    for N in (55,56):
        counts=Counter();shapes=[]
        for d,*F in data:
            if d>N-49:continue
            weights={r:sum((r&t).bit_count() for t in F if t!=r) for r in F}
            if d<=N-50:
                counts['small physical systems']+=1
                for p in [-1]+sorted(support(F)):
                    assert any(w+2*N-58>2*d+42+3*int(p>=0 and bool(r>>p&1)) for r,w in weights.items())
                    counts['center tests']+=1
            elif all(w+2*N-58<=2*d+42 for w in weights.values()):
                assert N==55 and d==6 and len(support(F))==12 and set(weights.values())=={2}
                G=set(F);first=G.pop();a={first}|{t for t in G if t&first};b=set(F)-a
                for C in [a,b]:
                    assert len(C)==3 and len(support(C))==6
                    assert all((r&t).bit_count()==1 for r,t in combinations(C,2))
                    r,s,t=C;assert not r&s&t
                assert not support(a)&support(b);shapes.append(F)
        assert len(shapes)==(1 if N==55 else 0)
        print('order',N,dict(counts),'external threshold links',len(shapes),'first',shapes[:1])
if __name__=='__main__':run()
