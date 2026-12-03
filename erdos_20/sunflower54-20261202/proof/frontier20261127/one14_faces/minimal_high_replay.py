"""Recompute the optimal marked-coordinate covering number by branching on an unsatisfied triple."""
import sys,json,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
here=Path(__file__).resolve().parent
N=int(sys.argv[1]) if len(sys.argv)>1 else 56
assert N in (55,56)
source=here.parents[1]/'frontier20261120_push/next/all_links.txt'
prior=json.loads((here/f'h62/number_high{N}.json').read_text());assert hashlib.sha256(source.read_bytes()).hexdigest()==prior['catalogue_sha256']
class_id=Counter();hist=defaultdict(Counter);opts={}
for line in source.open():
    d,*masks=map(int,line.split())
    if str(d) not in prior['degrees']:continue
    j=class_id[d];class_id[d]+=1
    triples=[frozenset(v for v in range(x.bit_length()) if x & (1<<v)) for x in masks]
    targets=[]
    for x in triples:
        overlap=sum(len(y&x) for y in triples if y!=x)
        # H62 gives 2d+(39+|H intersection x|) >= 53+overlap.
        lower=2*N-59+overlap-2*d-39
        if lower>3:break
        if lower>0:targets.append((x,lower))
    else:
        @lru_cache(maxsize=None)
        def additional(mark):
            failures=[]
            for S,k in targets:
                missing=k-len(S&mark)
                if missing>0:
                    choices=list(combinations(S-mark,missing))
                    failures.append(choices)
            if not failures:return 0
            choices=min(failures,key=len)
            return min(len(c)+additional(mark.union(c)) for c in choices)
        value=additional(frozenset());hist[d][value]+=1;opts[d,j]=value
expected={(int(d),j):n for d,ls in prior['witnesses'].items() for j,n,m in ls}
assert expected==opts
receipt={}
for d in class_id:
    assert class_id[d]==prior['degrees'][str(d)]['raw']
    assert dict(hist[d])=={int(k):v for k,v in prior['degrees'][str(d)]['min_high_histogram'].items()}
    receipt[d]={'raw':class_id[d],'admissible':sum(hist[d].values()),'required_marked_points':min(hist[d],default=None),'minima':dict(sorted(hist[d].items()))}
(here/f'h62/number_high{N}_verified.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt)
