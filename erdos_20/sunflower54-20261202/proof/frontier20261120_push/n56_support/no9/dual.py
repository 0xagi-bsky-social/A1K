"""Optimize and rigorously price the unrestricted no-intersecting-nine branch."""
from array import array
from collections import Counter
from ctypes import POINTER
from pathlib import Path
import json,sys
import numpy as np
P=Path(__file__).resolve().parent;sys.path.insert(0,str(P.parents[1]/'extern'))
from clp_price import create,destroy,load,log,solve,optimal,dual,D,I
def domain(N,cap,g,board):
    T=np.loadtxt(P.parents[1]/'next/tokens.txt',dtype=np.int32);n=len(T)
    h=(T[:,1:]//4).sum(axis=1);ee=(T[:,1:]%4).sum(axis=1);deg=T[:,0];B=3*(deg+deg-1-h-ee)-h
    L=[]
    for line in (P/'stars.txt').open():
        d,span,W,*ts=map(int,line.split())
        if d<=cap and span<board:L.append((d,W,tuple(ts)))
    S=sorted(set(L));rr=np.fromfile(P/f'rows{N}.bin',dtype='<u2').reshape(-1,4)
    rr=rr[deg[rr[:,3]]<=cap];gg=(6*N+6-B[rr].sum(axis=1))//6;rr=rr[gg<=g]
    while len(rr) and S:
        ok=set(map(int,np.unique(rr)));S=[s for s in S if ok.issuperset(s[2])]
        hit=np.zeros(n,dtype=bool)
        for _,_,ts in S:hit[list(ts)]=True
        r=rr[hit[rr].all(axis=1)]
        if len(r)==len(rr):break
        rr=r
    return T,B,S,rr
def solveit(N,cap,g,board,check):
    T,B,S,rr=domain(N,cap,g,board);n=len(T);mass=n;tri=n+1;h=(T[:,1:]//4).sum(axis=1);d=T[:,0]
    ptr=array('i',[0]);ix=array('i');val=array('i');ubs=array('i');obj=array('i')
    def add(z,ub,o):
        for j,w in z:
            if w:ix.append(j);val.append(w)
        ptr.append(len(ix));ubs.append(ub);obj.append(o)
    for deg,W,ts in S:add(Counter(ts).items(),min(board,4*N//deg),1)
    for r in rr.tolist():add([(t,-c)for t,c in Counter(r).items()]+[(mass,1),(tri,-sum(h[t]for t in r)//3)],N,0)
    val=np.frombuffer(val,np.int32);ix=np.frombuffer(ix,np.int32);ptr=np.frombuffer(ptr,np.int32);ub=np.frombuffer(ubs,np.int32);obj=np.frombuffer(obj,np.int32)
    rhs=np.r_[np.zeros(n),N,-2*(2*N-81)];lo=rhs.copy();lo[-1]=-1.e50;f=P/f'price_{N}_{cap}_{g}_{board}.json'
    if check:
        r=json.loads(f.read_text());den=r[1];y=np.zeros(n+2,dtype=np.int64)
        for k,q in r[2]:y[k]=q
    else:
        m=create();den=10**9
        try:
            z=(ptr,ix,val.astype(float),np.zeros(len(ub)),ub.astype(float),-obj.astype(float),lo,rhs);log(m,0);load(m,len(ub),len(rhs),*[a.ctypes.data_as(POINTER(I if j<2 else D))for j,a in enumerate(z)]);solve(m,0)
            if not optimal(m): print('master infeasible; uniqueness requires a homogeneous certificate',flush=True);return
            a=dual(m);y=np.array([round(-a[k]*den)if k<=n else max(0,round(-a[k]*den))for k in range(n+2)],dtype=np.int64)
        finally:destroy(m)
    assert y[-1]>=0 and max(abs(int(t))for t in y)<10**15
    reduced=den*obj.astype(np.int64)-np.add.reduceat(y[ix]*val,ptr[:-1]);right=int(sum(int(a)*int(b)for a,b in zip(rhs,y)));sr=reduced[:len(S)];rim=rr.size//4
    # Lower and upper bounds for every degree count are imposed exactly in this DP.
    bydeg={q:max(int(v)for (dd,W,ts),v in zip(S,sr)if dd==q) for q in set(dd for dd,W,ts in S)}
    rem={0:0}
    for deg,gain in sorted(bydeg.items()):
        new=dict(rem)
        for k,v in rem.items():
            for j in range(1+(4*N-k)//deg):
                kk=k+j*deg;new[kk]=max(new.get(kk,-10**25),v+j*gain)
        rem=new
    star_gain=rem[4*N];rrgain=N*int(max(reduced[len(S):]));tot=right+star_gain+rrgain
    record=[tot,den,[[int(i),int(y[i])]for i in np.flatnonzero(y)]]
    if check:assert record==r
    else:f.write_text(json.dumps(record,separators=(',',':'))+'\n')
    print('N',N,'pointcap',cap,'disjoint cap',g,'board',board,'eligible degrees',sorted(bydeg),'stars',len(S),'rows',len(rr),'right',right,'star residual',star_gain,'row residual',rrgain,'numerator',tot,'denominator',den,'integer upper support',tot//den,flush=True)
if __name__=='__main__':solveit(*map(int,sys.argv[1:5]),len(sys.argv)>5)
