"""All degree-seven partner configurations beside a seventeen-point at order 56."""
from itertools import combinations
from collections import Counter
from pathlib import Path
from low_roles import shape,common
D=Path(__file__).resolve().parent
def run():
    shapes=Counter()
    for t in (D.parents[1]/'single18/complete_through15.txt').read_text().splitlines():
        d,*F=map(int,t.split())
        if d!=7:continue
        for p in {u for r in F for u in range(r.bit_length()) if r>>u&1}:
            if not all(sum((t&r).bit_count() for r in F if r!=t)<=2+3*bool(t>>p&1) for t in F):continue
            free=[t for t in F if not(t>>p&1)];old=[t for t in F if t>>p&1]
            assert len(old)==4 and len(free)==3 and all((r&s).bit_count()==1 for r,s in combinations(free,2))
            assert not free[0]&free[1]&free[2] and all(not r&s for r in old for s in free)
            shapes[shape(common(F,p))]+=1
    print('marked degree-seven templates',sum(shapes.values()),'common graphs',dict(shapes))
    for i in range(11):
        root=list(map(int,(D.parent/f'first_{i}.txt').read_text().split()))
        labels=[q for q in range(max(root).bit_length()) if shape(common(root,q)) in shapes]
        print('seventeen type',i,'eligible seven-sites',labels)
if __name__=='__main__':run()
