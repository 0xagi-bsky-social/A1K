"""Charge the four link weights at a weakest incident row of any prescribed degree."""
from collections import defaultdict
from itertools import combinations_with_replacement
from functools import cache
from pathlib import Path
import json,sys
P=Path(__file__).resolve().parent
def option_tables(cap):
    tokens=[tuple(map(int,l.split())) for l in (P/'tokens.txt').open()]
    score=[]
    for d,*fields in tokens:
        h=sum(x//4 for x in fields);s=d-1-h-sum(x%4 for x in fields)
        score.append(3*(d+s)-h)
    low=defaultdict(dict);high=defaultdict(dict);ceil={}
    for line in (P/'stars.txt').open():
        d,span,w,*ids=map(int,line.split())
        if d>cap:continue
        a=min(score[t] for t in ids);b=max(score[t] for t in ids)
        low[d][a]=max(low[d].get(a,0),w);high[d][b]=max(high[d].get(b,0),w);ceil[d]=max(ceil.get(d,0),w)
    return low,high,ceil
def pareto(m):
    top=-1;out=[]
    for s,w in sorted(m.items(),reverse=True):
        if w>top:out.append((s,w));top=w
    return tuple(out)
def run(N,cap,D,check):
    data=json.loads((P/f'inventories_{N}_{cap}_{D}.json').read_text())
    low,high,W=option_tables(cap)
    bound=6*N*(N+1)-12*(N*D//2);score=3*(2*(N-D)+2)
    @cache
    def cost(d,partners):
        state=pareto(low[d]);ideal=W[d]+sum(W[a] for a in partners)
        for a in partners:
            dest={}
            for s,w in state:
                for t,v in high[a].items():
                    k=s+t;dest[k]=max(dest.get(k,0),w+v)
            state=pareto(dest)
        return ideal-max((w for s,w in state if s>=score),default=-10**6)
    record=[]
    for ceil,ns in data:
        assert ceil==sum(n*W[j] for j,n in enumerate(ns) if n)
        points=tuple(d for d,n in enumerate(ns) if n)
        loss=0
        for d in points:
            options=(p for p in combinations_with_replacement(points,3) if all(p.count(j)+(d==j)<=ns[j] for j in set(p)))
            loss=max(loss,min(cost(d,p) for p in options))
            if loss>ceil-bound:break
        record.append([loss,int(ceil-loss>=bound)])
    path=P/f'weakest_{N}_{cap}_{D}.json'
    if check:assert record==json.loads(path.read_text())
    else:path.write_text(json.dumps(record,separators=(',',':'))+'\n')
    print('members',N,'degree cap',cap,'disjoint cap',D,'inventories',len(record),'remaining',sum(r[1] for r in record),'closed',sum(not r[1] for r in record),flush=True)
    if len(record)<10:print('initial ceilings, required losses and new ceilings',[(w,l,w-l) for (w,_),(l,_) in zip(data,record)],'required',bound)
if __name__=='__main__':run(*map(int,sys.argv[1:4]),sys.argv[4]=='check')
