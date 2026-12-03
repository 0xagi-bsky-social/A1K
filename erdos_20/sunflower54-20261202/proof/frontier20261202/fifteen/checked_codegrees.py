"""Identify fully exhausted pairs of peak degrees at each common multiplicity."""
from pathlib import Path
import re
p=Path(__file__).resolve().parent
pr=re.compile(r'selected unweighted root orbits (\d+) result 55 15 (\d+) -1 threshold 0 alignments (\d+) pruned (\d+) leaves (\d+) colored (\d+) open (\d+) peak pool (\d+)')
for co in range(6,0,-1):
    tab=p/f'paired_fifteens_co{co}.txt'
    if not tab.exists():continue
    raw=[tuple(map(int,l.split()))for l in tab.read_text().splitlines()]
    roots={r[0] for r in raw}
    for v in (17,18):
        matches=[]
        for i in roots:
            f=p/f'allpair_{v}_{co}_{i}.out'
            if not f.is_file():continue
            m=pr.fullmatch(f.read_text().strip())
            if m:
                a=tuple(map(int,m.groups()));assert a[1]==i
                matches.append(a)
        if len(matches)==len(roots):
            assert not any(t[6] for t in matches)
            print(v,co,'marked pairs',len(raw),'roots',len(roots),'orbit cases',sum(t[0] for t in matches),'alignments',sum(t[2] for t in matches),'leaves',sum(t[4] for t in matches),'colored',sum(t[5] for t in matches),'open 0')
        else:print(v,co,'partial roots',len(matches),'of',len(roots))
