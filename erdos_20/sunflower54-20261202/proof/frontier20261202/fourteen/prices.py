"""Separate actual degree spectra by matching link tokens to whole-row tokens."""
import json,sys,struct
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix,csr_matrix,vstack,hstack
from scipy.optimize import linprog
here=Path(__file__).resolve().parent
def load(v):
    with (here/f'spectrum_domain{v}.bin').open('rb') as f:
        n,r,s=struct.unpack('<III',f.read(12))
        st=np.fromfile(f,dtype='<u2',count=16*s).reshape(-1,16).astype(np.int32)
        rows=np.fromfile(f,dtype='<u2',count=11*r).reshape(-1,11).astype(np.int32)
        assert not f.read(1)
    return n,st,rows
def domain(data,p):
    n,st,rr=data;gd=st[:,0];w=st[:,1];tok=st[:,2:];R=rr[:,1:5];de=rr[:,0]
    used=np.array(p)>0;si=used[gd-9];ri=(rr[:,5:]<=p).all(1)
    while si.any() and ri.any():
        s=np.flatnonzero(si);r=np.flatnonzero(ri)
        cap=np.array([max(w[s[gd[s]==k]],default=-10000) for k in range(9,15)])
        up=sum(cap*np.array(p));D=2*((up-11880)//12)
        if D<12:return None
        s=s[up-cap[gd[s]-9]+w[s]>=11952]
        av=np.zeros(n+1,bool);av[tok[s]]=True
        r=r[av[R[r]].all(1)]
        if not len(r):return None
        m=np.full(n+1,100);m[n]=0
        np.minimum.at(m,R[r].ravel(),np.repeat(de[r],4))
        s=s[m[tok[s]].sum(1)<=D]
        b=2*w[s]-3*m[tok[s]].sum(1)
        c=np.array([max(b[gd[s]==k],default=-100000) for k in range(9,15)])
        u=sum(c*np.array(p))
        if u<23760:return None
        s=s[u-c[gd[s]-9]+b>=23760]
        if len(s)==si.sum() and len(r)==ri.sum():return s,r
        si[:]=False;si[s]=True;ri[:]=False;ri[r]=True
def make(data,dom):
    n,st,raw=data;ss,rr=dom
    s=st[ss];r=raw[rr]
    live,inv=np.unique(np.r_[s[:,2:].ravel(),r[:,1:5].ravel()],return_inverse=True)
    ns=len(s);nr=len(r);k=len(live)
    ii=np.r_[np.repeat(np.arange(ns),14),np.repeat(ns+np.arange(nr),4)]
    vals=np.r_[np.ones(14*ns,dtype=np.int32),np.full(4*nr,-1,dtype=np.int32)]
    scores=coo_matrix((vals,(ii,inv)),shape=(ns+nr,k)).tocsr()
    if live[-1]==n:scores=scores[:,:-1];live=live[:-1]
    gr=np.r_[s[:,0]-9,np.full(nr,6)];off=coo_matrix((np.ones(len(gr),dtype=np.int32),(np.arange(len(gr)),gr)),shape=(len(gr),7)).tocsr()
    deficit=np.r_[np.zeros(ns,dtype=np.int32),r[:,0]*6]
    A=hstack([scores,csr_matrix(deficit[:,None]),off],format='csr')
    obj=np.r_[s[:,1],np.zeros(nr,dtype=np.int32)]
    return live,gr,A,obj
def separate(data,p,ds,v):
    s,r=ds;live,gr,A,b=make(data,ds);k=len(live);group=[np.flatnonzero(gr==g) for g in range(7)]
    co=np.r_[np.zeros(k),72,p,55];scale=100000
    # Grade-specific constants are optimized but discarded for independent integer replay.
    bounds=[(-140,140)]*k+[(-10,1)]+[(-10000,10000)]*7
    used=set()
    for g in group:
        if len(g):used.update(g[np.linspace(0,len(g)-1,min(22,len(g)),dtype=int)])
    for it in range(120):
        ix=np.array(sorted(used),dtype=int);sol=linprog(co,A_ub=-A[ix],b_ub=-b[ix],bounds=bounds,options={'threads':1})
        if not sol.success:return 'solver status '+sol.message
        if sol.fun>=11952-1e-8:return 'fractional feasible' if it else 'coarse fractional feasible'
        z=np.rint(sol.x[:k+1]*scale).astype(np.int64);res=b.astype(np.int64)*scale-A[:,:k+1]@z
        top=[int(res[g].max()) if len(g) else 0 for g in group]
        U=sum(x*y for x,y in zip(p+(55,),top))+72*int(z[-1]);target=11952*scale
        if U<target:
            doc=dict(support=v,p=p,scale=scale,eta=int(z[-1]),prices={str(i):int(t) for i,t in zip(live,z) if t},upper=U,threshold=target,star_rows=[len(s),len(r)])
            name='-'.join(map(str,p))
            (here/'spectrum_prices'/f'{v}_{name}.json').write_text(json.dumps(doc,separators=(',',':'))+'\n')
            return ('strict',it,U-target,len(s),len(r))
        bad=res/scale-sol.x[k+1:][gr];new=set()
        for g in group:
            t=g[bad[g]>1.e-7]
            if len(t):
                cnt=min(len(t),25);new.update(t[np.argpartition(bad[t],-cnt)[-cnt:]])
        new-=used
        if not new:return ('no strict certificate',U-target)
        used|=new
    return 'iteration limit'
def main(v,top):
    data=load(v);(here/'spectrum_prices').mkdir(exist_ok=True)
    items=[(tuple(p),e) for p,e in map(json.loads,(here/f'spectrum{v}.jsonl').open()) if e and p[-1] in top]
    for p,e in sorted(items,key=lambda pe:(pe[0][-1],pe[1][0])):
        name=here/'spectrum_prices'/f"{v}_{'-'.join(map(str,p))}.json"
        if name.exists():continue
        D=domain(data,p)
        assert D is not None
        print(p,separate(data,p,D,v),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),list(map(int,sys.argv[2:])))
