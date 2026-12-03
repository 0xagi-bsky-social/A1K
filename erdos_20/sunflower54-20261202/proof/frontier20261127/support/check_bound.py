"""Verify a support price from the original tokens, star lists and raw four-corner signatures."""
from pathlib import Path
import json,struct,sys
from collections import Counter
q=Path(__file__).resolve().parent;p=q.parents[1]/'frontier20261120_push';inputs=p/'next'
def verify(n,cap,unique,cutoff=6):
    suffix='' if cutoff==6 else f'_low{cutoff}'
    scale,terms,goal=json.loads((q/f'bound_{n}_{cap}_{unique}{suffix}.json').read_text())
    tokens=[tuple(map(int,x.split())) for x in (inputs/'tokens.txt').read_text().splitlines()]
    active=sorted((j for j,t in enumerate(tokens) if t[0]<=cap),key=lambda j:(tokens[j][0]>cutoff,j))
    index={t:i for i,t in enumerate(active,1)}
    private=len(active)+1
    rank=private+1;free=rank+1;moment=free+1;excess=moment+1;rowcount=excess+1
    y=dict(terms);get=lambda j:y.get(j,0)
    neq=1+sum(tokens[t][0]<=cutoff for t in active)
    assert all(0<=j<=rowcount and (j<neq or v>=0) for j,v in y.items()) and scale>0
    floor=6*(n+1-20)
    required=6*n*(n+1)-12*{55:546,56:557}[n]
    total=(4*n*get(0)+2*get(private)+get(rank)+(56-n)*get(free)
           -required*get(moment)-n*floor*get(excess)+n*get(rowcount))
    distinct=set();sites=0
    for line in (inputs/'stars.txt').open():
        d,span,w,*ts=map(int,line.split())
        if d>cap:continue
        key=d,w,tuple(ts)
        if key in distinct:continue
        distinct.add(key);sites+=1
        price=d*get(0)+(d==1)*get(private)+(d>=unique)*get(rank)-w*(get(moment)+get(excess))
        price+=(1 if d<=cutoff else -1)*sum(get(index[t]) for t in ts)
        upper=min(4*n//d,1 if d>=unique else 2 if d==1 else n)
        total+=upper*max(0,scale-price)
    rows=0
    raw=q/'low_55_20.bin' if n==55 else p/'n56_support'/'low_56_20.bin'
    if cutoff!=6:raw=q/f'low_{n}_{cutoff}.bin'
    for ts in struct.iter_unpack('<4H',raw.read_bytes()):
        d=[tokens[t][0] for t in ts]
        if max(d)>cap or sum(x>=unique for x in d)>1:continue
        rows+=1
        assert any(x<=cutoff for x in d)
        assert sum(x<=6 for x in d)<=1
        triple=sum(v//4 for t in ts for v in tokens[t][1:])
        pair=sum(v%4 for t in ts for v in tokens[t][1:])
        assert triple%3==pair%2==0
        disjoint=n+3+2*(triple//3)+pair//2-sum(d)
        assert 0<=disjoint<=20
        val=get(rowcount)+int(1 in d and triple==0)*get(free)+6*(20-disjoint)*get(excess)
        val+=sum((1 if D>cutoff else -1)*get(index[t]) for t,D in zip(ts,d))
        total+=n*max(0,-val)
    assert total==goal
    print('N',n,'point cap',cap,'unique threshold',unique,'stars',sites,'rows',rows,'support',total,'/',scale,'floor',total//scale,flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:verify(*map(int,arg.split(',')))
