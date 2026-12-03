"""Separate a fixed degree profile using colored link corners and whole rows."""
from pathlib import Path
import inspect
import sys
import numpy as np

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'fourteen'))
import prices
def load(name):
    raw=np.loadtxt(here/(name+'.rows'),dtype=np.int32,ndmin=2)
    S=np.fromfile(here/(name+'.stars'),dtype='<u2').reshape(-1,16).astype(np.int32)
    ids=np.loadtxt(here/(name+'.tokens'),dtype=np.int32,ndmin=2)
    n=int(ids[:,0].max())+1
    deg=np.zeros(n,dtype=np.int32);deg[ids[:,0]]=ids[:,1]//(32**3)
    row=np.c_[raw[:,4],raw[:,:4],np.stack([(deg[raw[:,:4]]==d).sum(1)for d in range(9,15)],axis=1)]
    ts=S[:,2:];ts[ts==0]=n
    return n,S,row
def propagate(data,p):
    n,S,R=data
    while len(S) and len(R):
        size=len(S)+len(R);cap=np.array([max(S[S[:,0]==d,1],default=-100000) for d in range(9,15)])
        top=int(cap@p);budget=(top-12210)//6;budget-=(budget%2==0)
        if budget<3:return None
        gd=S[:,0]-9
        S=S[(top-cap[gd]+S[:,1])>=12228]
        valid=np.zeros(n+1,bool);valid[S[:,2:]]=True
        R=R[valid[R[:,1:5]].all(1)&(R[:,0]<=budget)]
        lo=np.full(n+1,10000);lo[n]=0
        np.minimum.at(lo,R[:,1:5].ravel(),np.repeat(R[:,0],4))
        cost=lo[S[:,2:]].sum(1);keep=cost<=budget
        S=S[keep];b=2*S[:,1]-3*cost[keep];g=S[:,0]-9
        caps=np.array([max(b[g==i],default=-100000) for i in range(6)])
        S=S[(caps@p-caps[g]+b)>=24420]
        if len(S)+len(R)==size:return n,S,R
    return None
def go(name,p):
    data=propagate(load(name),np.asarray(p));print(name,'fixed point',None if data is None else (len(data[1]),len(data[2])),flush=True)
    if data is None:return
    S,R=data[1:];env=dict(prices.__dict__,here=here)
    code=inspect.getsource(prices.separate).replace('11952','12228').replace('72,p','18,p').replace('+72*int','+18*int').replace("name='-'.join(map(str,p))","name="+repr(name)).replace("f'{v}_{name}.json'","f'{name}.json'").replace('range(120)','range(180)')
    exec(code,env)
    (here/'spectrum_prices').mkdir(exist_ok=True)
    print(name,'exact price',env['separate'](data,p,(np.arange(len(S)),np.arange(len(R))),17),flush=True)
if __name__=='__main__':go(sys.argv[1],tuple(map(int,sys.argv[2:])))
