"""Reconcile labelled degree/codegree pairs across sites and each of a row's six pairs."""
from collections import Counter
from ctypes import POINTER
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
from math import comb
import json,sys
from hull_price import np,P
from seventeen_ports import O,data
from seventeen_portfolio import States
from clp_price import create,destroy,log,load,optimal,solve,dual,D,I
from twin_ports import check
@lru_cache(maxsize=1)
def setup():
    S=States();T=data(18)[0];codes=1+T[:,1:]%4+np.sum(T[:,1:]//4,axis=1)[:,None]-T[:,1:]//4
    C=np.arange(1,7);H=np.concatenate([np.array([(codes==k).sum(axis=1)for k in C]).T,np.zeros((1,6),dtype=np.int64)]);pre=H[S.T].sum(axis=1);assert np.all(pre%C==0)
    rec=np.fromfile(O/'labeled_pairs.bin',dtype=np.dtype([('r','<u4'),('c','u1',(6,))]));original=np.fromfile(P.parent/'stars/rows_17.bin',dtype='<u2').reshape(-1,4)
    raw=original[rec['r']]; where={tuple(map(int,r)):i for i,r in enumerate(S.R)};index=np.fromiter((where[tuple(map(int,r))] for r in raw),dtype=np.int32,count=len(raw));idx={}
    for i,r in enumerate(index):idx.setdefault(r,[]).append(i)
    return S,pre//C,rec['c'],idx

def model(n,floor):
    S,neighbors,typed,by=setup();ss,rr=S.domain(tuple(n));ns={d:v for d,v in enumerate(n,6)if v}
    allowed=np.ones(len(ss),dtype=bool)
    for c in range(1,7):
        cap={d:sum(z for g,z in ns.items()if d+g>=18+c)-int(2*d>=18+c) for d in ns}
        allowed&=neighbors[ss,c-1:].sum(axis=1)<=np.array([cap[d]for d in S.S[ss]])
    ss=ss[allowed]
    while len(rr):
        good=np.zeros(S.N+1,dtype=bool);good[-1]=True;good[S.R[rr]]=True;ss=ss[good[S.T[ss]].all(axis=1)];good[:]=False;good[S.T[ss]]=True;keep=rr[good[S.R[rr]].all(axis=1)]
        if len(keep)==len(rr):break
        rr=keep
    names={('token',int(t)):j for j,t in enumerate(np.unique(S.R[rr]))}
    def label(*key):return names.setdefault(key,len(names))
    dp={d:label('degree',d)for d in ns};mass=label('rows');point={(d,c):label('site',d,c)for d in ns for c in range(1,7)}
    pairs=list(combinations_with_replacement(ns,2));rows={(d,e,c):label('rows',d,e,c)for d,e in pairs for c in range(1,min(6,d+e-18)+1)}
    eq=len(names);gmin=label('edge');trip=label('triple');wmin=label('moment');quot={(d,e):label('quota',d,e)for d,e in pairs};N=len(names)
    p=[0];ix=[];v=[];ub=[]
    def col(z,cap):
        for j,x in z:
            if x:ix.append(j);v.append(x)
        p.append(len(ix));ub.append(cap)
    for s in ss:
        d=int(S.S[s]);v1=[(names['token',int(t)],freq)for t,freq in Counter(S.T[s,:d]).items()];v1.extend([(dp[d],1),(wmin,-int(S.W[s]))]);v1.extend((point[d,c],int(neighbors[s,c-1]))for c in range(1,7));col(v1,ns[d]);
    ntyped=0
    for r in rr:
        p0=[(names['token',int(t)],-freq)for t,freq in Counter(S.R[r]).items()];p0.extend([(mass,1),(gmin,-int(S.G[r])),(trip,-int(S.H[r]))]);pairds=[tuple(sorted(map(int,z)))for z in combinations(S.D[r],2)];seen=set()
        for i in by[r]:
            inds=tuple(sorted(rows[(*de,int(c))]for de,c in zip(pairds,typed[i]) if (*de,int(c)) in rows))
            if len(inds)<6 or inds in seen:continue
            seen.add(inds);col(p0+list(Counter(inds).items()),57);ntyped+=1
    cap0={p:comb(ns[p[0]],2)if p[0]==p[1]else ns[p[0]]*ns[p[1]] for p in pairs}
    for (d,e,c),j in rows.items():
        ends=[(point[d,c],-2)]if d==e else [(point[d,c],-1),(point[e,c],-1)]
        col(ends+[(j,-c),(quot[d,e],1)],cap0[d,e])
    last=[(dp[d],-ns[d])for d in ns]+[(mass,-57),(gmin,2*floor),(trip,72),(wmin,13680)]+[(j,-cap0[k])for k,j in quot.items()];col(last,1)
    return eq,N,np.array(p,dtype=np.int32),np.array(ix,dtype=np.int32),np.array(v,dtype=np.int32),ub,(len(ss),len(rr),ntyped)

def price(n,floor,dest):
    if dest.exists():return
    eq,N,p,ix,v,ub,ct=model(n,floor);a=np.zeros(len(ub));a[-1]=-1
    args=(p,ix,v.astype(float),np.zeros(len(ub)),np.asarray(ub,dtype=float),a,np.r_[np.zeros(eq),np.full(N-eq,-1e50)],np.zeros(N));cm=create()
    try:
        log(cm,0);load(cm,len(ub),N,*[u.ctypes.data_as(POINTER(I if j<2 else D))for j,u in enumerate(args)]);solve(cm,0);assert optimal(cm);d=10**8;y=dual(cm);weights=[round(-y[j]*d)if j<eq else max(0,round(-y[j]*d))for j in range(N)]
    finally:destroy(cm)
    b=check(N,p,ix,v,ub,weights,d);dest.write_text(json.dumps([n,floor,ct,d,b,weights],separators=(',',':'))+'\n');print(n,floor,ct,b,d,flush=True)
def one(f):
    n,floor,_,_,den,prior,y=json.loads(f.read_text());price(n,floor,O/f.name.replace('ports_','pairs_'))

if __name__=='__main__':
    for f in sorted(O.glob('ports_18_*_n*.json')):
        r=json.loads(f.read_text());
        if len(r)>2 and r[5]>=r[4]:one(f)
