"""Evaluate a previously certified exterior-row dual on any new rooted domains."""
from collections import defaultdict
from functools import cache
import sys
import numpy as np
from row_consistency import here,trial,load_root
from outside_lp import run as base_model
from mate_transport import run as transport_model
from local_donors import table


def lookup(keys,values,x):
    idx=np.searchsorted(keys,x);idx=np.minimum(idx,len(keys)-1)
    return np.where(keys[idx]==x,values[idx],0)


class RowPrice:
    def __init__(self,i,co=3):
        self.i=i
        domains,rows,angles=trial(i,11,True,co);self.angles=angles
        A,b,w,ub,W,S,k,u=base_model(i,True,cap=11,co=co,return_model=True)
        start=len(w)-2380
        if (here/f"mate_transport_{i}_c11_k{co}_holes.npz").exists():
            E,b,T,bt,w,ub,W=transport_model(i,11,co,'holes',True)
            proof=np.load(here/f'mate_transport_{i}_c11_k{co}_holes.npz')
            p,q=proof['p'],proof['q'];assert np.all(q>=0)
            adjustment=T.astype('int64').T@q;extra=int(bt@q)
        else:
            E=A;proof=np.load(here/f'outside_proof_{i}_c11_k{co}_0.npz')
            p=proof['price'];adjustment=np.zeros(len(w),'int64');extra=0
        self.unit=int(proof['scale']);self.proj={};idx=17;constant=int(np.sum(p[:17]))
        for e,raw in enumerate(rows):
            constant+=p[idx];idx+=1
            for j,(v,x,y,col) in enumerate(angles[e]):
                keys=np.unique(raw[:,j]);self.proj[e,v]=(keys,p[idx:idx+len(keys)])
                idx+=len(keys)
        idx+=1;self.grade=p[idx:idx+17];idx+=17;self.cell=p[idx:].reshape(16,7)
        score=self.unit*w-E.astype('int64').T@p-adjustment
        self.const=int(self.unit*W+b@p+extra-constant+np.maximum(0,score[start:])@ub[start:])

    def ceiling(self,data):
        if len(data)!=3:return -10**15
        sites,rows,angles=data;val=self.const;byspot=[[] for _ in sites]
        for e,raw in enumerate(rows):
            vs=sorted(t[0] for t in angles[e]);cells=np.zeros((len(raw),8),dtype='int64');reward=np.zeros(len(raw),'int64')
            for j,(v,x,y,col) in enumerate(angles[e]):
                a,b,z=(1<<vs.index(t) for t in (v,x,y))
                for bit,shift in [(a,15),(a|b,10),(a|z,5),(a|b|z,0)]:cells[:,bit]=(raw[:,j]>>shift)&31
                keys,prices=self.proj[e,v];reward+=lookup(keys,prices,raw[:,j]);byspot[v].append((col,keys,prices))
            cells[:,0]=39-cells.sum(axis=1);reward-=cells[:,:7]@self.cell[e];val+=int(reward.max())
        dp={0:0}
        for v,a in enumerate(sites):
            payoff=self.unit*a[:,1]-self.grade[v]*a[:,0]
            for col,keys,prices in byspot[v]:payoff-=lookup(keys,prices,a[:,col])
            grades={int(d):int(payoff[a[:,0]==d].max()) for d in np.unique(a[:,0])}
            nex={}
            for n,w in dp.items():
                for d,z in grades.items():
                    if n+d<=204:nex[n+d]=max(nex.get(n+d,-10**15),w+z)
            dp=nex
        return val+dp.get(204,-10**15)


def make(i):
    from row_consistency import all_roots
    root=all_roots()[i];orbit,costs,_=table(i);rp=RowPrice(i)
    cost={k:v for k,v in costs.items() if k[1]>=12 and sum((e>>k[0])&1 for e in root)>=3}
    order=sorted(cost,key=lambda t:(cost[t],t));n=len(order)
    prev=rp.ceiling(trial(i,11,True,3))
    assert prev<18480*rp.unit
    def check(tags):
        removed=defaultdict(list)
        for v,d,w in tags:removed[v].append(2048*d+w)
        ban=[removed[orbit[j]] if j<len(orbit) else [] for j in range(17)]
        data=trial(i,15,True,ban=ban,force_high=True)
        z=rp.ceiling(data);return z
    lo=0;hi=n
    while lo+1<hi:
        md=(lo+hi)//2;z=check(order[:md])
        if z<18480*rp.unit:hi=md
        else:lo=md
    print(i,'prefix',hi,'/',n,'cost',int(sum(cost[t] for t in order[:hi])),flush=True)
    keep=set(order[:hi])
    for divisions in (8,28):
        step=max(1,hi//divisions)
        for j in range(hi,0,-step):
            group=keep.intersection(order[max(0,j-step):j])
            if group and check(keep-group)<18480*rp.unit:keep-=group
    groups=defaultdict(set)
    for t in keep:groups[t[:2]].add(t)
    for g in sorted(groups.values(),key=lambda g:-sum(cost[t] for t in g)):
        if check(keep-g)<18480*rp.unit:keep-=g
    z=check(keep);assert z<18480*rp.unit
    with (here/f'priced_donors_{i}.txt').open('w') as f:
        for t in sorted(keep):print(*t,file=f)
    print(i,'groups',len(keep),'cost',int(sum(cost[t] for t in keep)),'ceiling',z,'scale',rp.unit,flush=True)
    load_root.cache_clear()
if __name__=='__main__':
    for v in sys.argv[1:]:make(int(v))
