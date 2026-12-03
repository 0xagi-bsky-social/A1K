"""Independently identify all physical root cases from the completed eighteen-site gluing."""
import json
from collections import Counter
from itertools import combinations
from peak_witness import H,getu
from overlap_cases import realize
def run():
    T=getu(16,'expanded16_12',pointed=True)
    assert sorted(T)==[tuple(tuple(t) for t in r) for r in json.loads((H/'peak_pointed_tokens.json').read_text())]
    data=json.loads((H/'overlap_13.json').read_text())
    expected={}
    for i,(h,e,ds,opts) in enumerate(data):
        for j,col in enumerate(opts):
            f=realize(h,e,col)
            if max(f)>=1<<16:continue
            c=Counter(r&15 for r in f)
            tokens=tuple(sorted((ds[p],*sorted(4*c[15^(1<<j)]+c[(1<<j)|(1<<p)] for j in range(4) if j!=p)) for p in range(4)))
            if tokens in T:expected[i,j]=f
    ls=(H/'site16_all_roots.txt').read_text().splitlines()
    actual={tuple(dt[:2]):tuple(dt[11:]) for l in ls[1:] for dt in [list(map(int,l.split()))]}
    assert len(actual)==len(ls)-1==8427 and expected==actual
    print('all root templates',len(data),'literal neighborhoods',sum(len(x[-1]) for x in data),'minimum-price signatures',len(T),'physical representatives',len(actual))
if __name__=='__main__':run()
