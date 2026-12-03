"""Enumerate degree counts under the exact per-degree moment ceilings."""
from pathlib import Path
from collections import Counter
import json,sys
P=Path(__file__).resolve().parent
def calculate(N,cap,D=20):
    W={}
    for line in (P/'stars.txt').open():
        d,_,w=map(int,line.split(maxsplit=3)[:3]);W[d]=max(W.get(d,0),w)
    degree=next(m for m in range(1,cap+1) if m+m//2+3*(cap+min(10,cap-1))>=2*(N-D)+2)
    limit=6*N*(N+1)-12*(N*D//2);ns=[0]*(cap+1);records=[]
    def visit(d,remaining,space,moment):
        if d<degree:
            if not remaining and moment>=limit:records.append([moment,ns.copy()])
            return
        if remaining>space*d or moment*d+remaining*W[d]<limit*d:return
        for n in range(min(space,remaining//d)+1):
            ns[d]=n;visit(d-1,remaining-n*d,space-n,moment+n*W[d])
        ns[d]=0
    assert all(W[d]*j>=W[j]*d for d in range(degree,cap+1) for j in range(degree,d))
    visit(cap,4*N,43,0);records.sort(reverse=True)
    path=P/f'inventories_{N}_{cap}_{D}.json';path.write_text(json.dumps(records,separators=(',',':'))+'\n')
    print(N,cap,'minimum degree',degree,'moment floor',limit,'inventories',len(records),'support distribution',dict(sorted(Counter(sum(n) for _,n in records).items())),flush=True)
if __name__=='__main__':calculate(*map(int,sys.argv[1:]))
