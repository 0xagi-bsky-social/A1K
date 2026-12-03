"""Check the last 288 joined boards by literal remaining four-sets and their degree quotas."""
from collections import Counter
from itertools import combinations
from pathlib import Path

directory = Path(__file__).resolve().parent
pool = [sum(1 << i for i in four) for four in combinations(range(2,16),4)]
residuals = Counter()
for line in (directory / 'pair_first_joins.txt').read_text().splitlines():
    board, highs, *fixed = map(int,line.split())
    assert len(fixed) == len(set(fixed)) == 20
    assert all(x.bit_count() == 4 for x in fixed)
    assert all((x&y).bit_count() <= 2 for x,y in combinations(fixed,2))
    assert all(not (x&y == y&z == z&x) for x,y,z in combinations(fixed,3))
    needs = [(8 if i==16 else (7 if highs>>i&1 else 6))-sum((x>>i)&1 for x in fixed)
             for i in range(17)]
    assert sum(needs)==28 and not any(needs[i] for i in [0,1,16])
    candidates = []
    pairs = [(x|y,x&y) for x,y in combinations(fixed,2)]
    for x in pool:
        if any(d<=0 and (x>>j&1) for j,d in enumerate(needs)): continue
        if any((x&y).bit_count()>2 for y in fixed): continue
        if any(x&both == common for both,common in pairs): continue
        candidates.append(x)
    if min(needs)<0: reason='fixed degree over quota'
    elif len(candidates)<7: reason='fewer than seven remaining rows'
    elif any(sum((x>>j)&1 for x in candidates)<n for j,n in enumerate(needs)):
        reason='site quota unavailable'
    else: reason='unresolved'
    residuals[reason]+=1
print(dict(residuals))
assert sum(residuals.values())==288 and not residuals['unresolved']
