"""Reconcile the degree-seven covering leaves with literal unweighted two-star traversals."""
from pathlib import Path
import re
p=Path(__file__).resolve().parent
roots={78,84,462,469,515,519,747,798,818,824,1018,2347}
read=lambda f:{tuple(map(int,l.split()))for l in f.read_text().splitlines()}
cover=set.union(*(read(p/f'seven_cover_{r}.txt') for r in roots))
assert cover==read(p/'seven_pair_roles.txt')
assert all('covered True' in next(l for l in reversed((p/'seven_cover_replay.log').read_text().splitlines()) if l.startswith(f'source {r} ')) for r in roots)
for v in (17,18):
    f=p/f'physical_seven{v}.log'
    pat=r'selected unweighted root orbits (\d+) result 55 15 (\d+) -1 threshold 0 alignments (\d+) pruned (\d+) leaves (\d+) colored (\d+) open (\d+) peak pool (\d+)'
    hits=[tuple(map(int,m)) for m in re.findall(pat,f.read_text())]
    assert len(hits)==len({r[0]for r in cover}) and {q[1]for q in hits}=={r[0] for r in cover} and all(q[6]==0 for q in hits)
    print('support',v,'seven links',len(roots),'literal cases',len(cover),'unmarked pairs',len({(r[0],r[2])for r in cover}),'roots',len(hits),'orbit cases',sum(q[0]for q in hits),'alignments',sum(q[2]for q in hits),'leaves',sum(q[4]for q in hits),'colored',sum(q[5]for q in hits),'open',sum(q[6]for q in hits))
