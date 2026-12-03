"""Exact arithmetic of the isolated row forced by a point of degree three."""
from itertools import combinations_with_replacement
from pathlib import Path
here=Path(__file__).resolve().parents[1]/'board17_general'
remaining=[]
for a,b,c in combinations_with_replacement(range(4),3):
    cells=tuple(sorted((14-a-b,14-a-c,14-b-c),reverse=True))
    if max(cells)>10 or min(cells)>=9:continue
    g=10+a+b+c
    remaining.append((*cells,g))
    print('pair trace counts',a,b,c,'singleton counts',*cells,'disjoint',g)
targets={(10,10,8,17):'groups',(9,9,8,18):'groups',(8,8,8,19):'orbits'}
assert set(remaining)==set(targets)
for vals,prefix in targets.items():
    a,b,c,g=vals;path=here/f'{prefix}_global_{a}_{b}_{c}_{g}.log'
    lines=path.read_text().splitlines()
    assert any(x.startswith('relaxed neighborhoods 0 ') for x in lines)
    assert lines[-1].startswith(f'cell sizes {a} {b} {c} disjoint {g} ')
    print(path.name, next(x for x in lines if x.startswith('relaxed neighborhoods ')))
