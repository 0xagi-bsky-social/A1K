from itertools import combinations
from pathlib import Path
from collections import Counter
p=Path(__file__).resolve().parent
k=[list(map(int,l.split()[1:]))for l in (p.parents[1]/'frontier20261120_push/next/all_links.txt').open()if l.startswith('14 ')]
for h,cap in ((8,82),(9,73),(10,66)):
    hits={}
    for i,K in enumerate(k):
        deg=[sum(r>>j&1 for r in K)for j in range(16)]
        for s in combinations([j for j,v in enumerate(deg)if v<=3],h-1):
            m=sum(1<<j for j in s);charge=sum(12//(1+(m&r).bit_count())for r in K)
            if charge<=cap:hits[i,m]=charge
    with (p/f'cheap{h}.txt').open('w')as f:
        for (i,m),w in hits.items():f.write(f'{i} {m} {w}\n')
    print('h',h,'root types',len({i for i,m in hits}),'marks',len(hits),'individual minima',sorted(Counter(hits.values()).items()),'roots at 64',sorted({i for (i,m),w in hits.items()if w==64}),flush=True)
