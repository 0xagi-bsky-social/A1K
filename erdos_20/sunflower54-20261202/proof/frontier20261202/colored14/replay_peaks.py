"""Reconstruct disjoint-neighborhood-independent peak exclusions directly from masks and saved terminals."""
from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path
import re
p=Path(__file__).resolve().parent;f=p.parent/'fourteen'
source=p.parents[1]/'frontier20261120_push/next/all_links.txt'
roots=[list(map(int,l.split()[1:]))for l in source.open()if l.startswith('14 ')]
assert len(roots)==200
pattern=r'result 55 14 {i} {j} threshold 1 alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+'
def closed(file,i,j):
    if not file.is_file():return False
    lines=file.read_text().splitlines()
    return bool(lines and re.fullmatch(pattern.format(i=i,j=j),lines[-1]))
for c in (6,5,4,3):
    total=0;via=Counter()
    for i,K in enumerate(roots):
        marks=[j for j in range(16)if sum(r>>j&1 for r in K)==c]
        anyclosed=any(closed(t,i,-1)for k in ('cohigh17_results','degree19_pair_results')for t in (f/k).glob(f'{i}_*.out'))
        for j in marks:
            total+=1
            if anyclosed:via['full']+=1;continue
            paths= [f/f'cap_marked17/{i}_{j}.out'] if c>=5 else (f/f'cap521_marks{c}').glob(f'{i}_{j}_*.out')
            assert any(closed(t,i,j)for t in paths),(c,i,j)
            via['single']+=1
    print('cap',c,'all marks',total,'replayed via',dict(via))
for h in range(8,14):
    num=0;sources=set();charges=[]
    for i,K in enumerate(roots):
        deg=[sum(r>>j&1 for r in K)for j in range(16)]
        good=sum(1<<j for j,d in enumerate(deg)if d<=3)
        chosen={j for j in range(16) if deg[j] and closed(f/f'any_pair_results/{i}_{j}.out',i,j)}
        for ix in combinations(range(16),h-1):
            m=sum(1<<j for j in ix)
            if m&~good:continue
            score=sum(12//(1+(m&r).bit_count())for r in K)
            charges.append(score)
            if score*h<=660:
                assert chosen.intersection(ix),(h,i,m)
                sources.add(i);num+=1
    print('peaks',h,'minimum charge',min(charges),'average-eligible roots',len(sources),'all markings covered',num)
