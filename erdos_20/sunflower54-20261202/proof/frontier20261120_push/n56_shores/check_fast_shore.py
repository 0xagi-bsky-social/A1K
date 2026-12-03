"""Verify raw nonnegative covers using only the printed witness traces and the ordinary fibre inequalities."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from collections import Counter
import json,sys
ROOT=Path(__file__).resolve().parent
@lru_cache(maxsize=4096)
def upto(mask,k):
    bits=[1<<j for j in range(mask.bit_length()) if mask>>j&1]
    return tuple(sum(z) for s in range(k+1) for z in combinations(bits,s))

def verify(H, receipt):
    h=len(H);U=0
    for x in H:U|=x
    forbidden=set()
    for a,b in combinations(H,2):
        assert a&b and a!=b
        c=a&b
        forbidden.update(c|z for z in upto(U^(a|b),3-c.bit_count()))
    cap={};miss={}
    for t in upto(U,3):
        if t in forbidden:continue
        k=t.bit_count();m=sum(1<<j for j,x in enumerate(H) if not t&x)
        common=sum(t&x==t for x in H)
        if not m:
            if h==20:continue
            b=2
        else:
            b=19 if not k else [0,20,6,2][k]-common
            if k and common:b=min(b,[0,10,3,1][k])
            b=min(b,19,20-h+m.bit_count())
        if b>0:cap[t]=b;miss[t]=m
    r=iter(receipt);i=next(r);claimed=next(r);used=set();cost=0
    for _ in range(next(r)):
        typ=next(r)
        if typ==1:
            s=next(r);g={t for t in cap if t&s==s};value=[0,20,6,2][s.bit_count()]-sum(s&x==s for x in H)
        elif typ==2:
            x=H[next(r)];s=next(r);g={t for t in cap if t&x==s};value=[19,10,3,1][s.bit_count()]-sum(y!=x and (y&x)==s for y in H)
        elif typ==3:
            assert h==19;g={t for t in cap if not miss[t]};value=2
        else:
            assert typ==4
            g=[next(r) for _ in range(next(r))];assert set(g)<=cap.keys() and len(g)==len(set(g))
            assert all(t&u or miss[t]&miss[u] for t,u in combinations(g,2));v=0
            for t in g:v|=miss[t]
            value=min(19,20-h+v.bit_count())
        assert value>=0;cost+=value;used.update(g)
    assert next(r,None) is None
    exact=cost+sum(bound for t,bound in cap.items() if t not in used);assert exact==claimed
    return i,exact

def check(k,h,prefix="augment"):
    src=ROOT/f'{prefix}_{k}_{h}_reps.jsonl';rec=ROOT/f'{prefix}_{k}_{h}_fast.txt';stats=Counter()
    with src.open() as f,rec.open() as g:
        for i,(a,b) in enumerate(zip(f,g,strict=True)):
            origin,H=json.loads(a);j,cap=verify(H,list(map(int,b.split())));assert j==i;stats[cap]+=1
    print(k,h,'independently rebuilt traces and verified integer covers',sum(stats.values()),'maximum',max(stats),'open55',sum(v for b,v in stats.items() if b>=54-h),'open56',sum(v for b,v in stats.items() if b>=55-h),flush=True)
if __name__=='__main__':check(int(sys.argv[1]),int(sys.argv[2]),*sys.argv[3:])
