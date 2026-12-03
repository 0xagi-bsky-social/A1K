"""Minimal number of degree-14 coordinates forced by the corner inequality on a physical link."""
import sys,hashlib,json
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from price import here
N=int(sys.argv[1]) if len(sys.argv)>1 else 56
assert N in (55,56)
source=here.parents[1]/'frontier20261120_push/next/all_links.txt'
res={};hold=defaultdict(list);counts=defaultdict(Counter);index=Counter()
for line in source.open():
    d,*sets=map(int,line.split())
    if d not in ((5,6,7,8,9) if N==55 else (6,7,8,9,10)):continue
    j=index[d];index[d]+=1;span=max(sets).bit_length()
    need=[sum((v&m).bit_count() for v in sets if v!=m)-(2*d+98-2*N) for m in sets]
    if max(need)>3:continue
    targets=[(m,y) for m,y in zip(sets,need) if y>0]
    # Induced benchmark for a single unknown global family: degree-14 labels
    # in the triple contribute at most one unit each above degree thirteen.
    forced=0
    for m,h in targets:
        if h==3:forced|=m
    extra=sorted(set(z for m,h in targets for z in range(span) if m>>z&1 and not forced>>z&1))
    for k in range(len(extra)+1):
        found=None
        for p in combinations(extra,k):
            b=forced+sum(1<<j for j in p)
            if all((b&m).bit_count()>=h for m,h in targets):found=b;break
        if found is not None:
            counts[d][found.bit_count()]+=1;hold[d].append([j, found.bit_count(), found]);break
    else:raise AssertionError()
for d in index:
    res[d]={'raw':index[d],'min_high_histogram':dict(sorted(counts[d].items())),'feasible':len(hold[d]),'sharpest':min(counts[d],default=None)}
(here/f'h62/number_high{N}.json').write_text(json.dumps({'catalogue_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'degrees':res,'witnesses':hold},separators=(',',':'))+'\n');print(res)
