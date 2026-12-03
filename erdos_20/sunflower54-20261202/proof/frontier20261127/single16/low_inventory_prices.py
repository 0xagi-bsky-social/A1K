"""Price full point-link incidence at a fixed maximum-sixteen inventory, naming partners of degree eight."""
from collections import Counter
from pathlib import Path
from functools import cache
from scipy.sparse import coo_matrix
import numpy as np
import sys,json
from incremental import discover
here=Path(__file__).resolve().parent
old=here.parents[1]/'frontier20261120_push/next'
T=np.loadtxt(old/'tokens.txt',dtype='int64');lookup={tuple(x):i for i,x in enumerate(T)}
@cache
def rows(with_pairs=False):
    C=np.fromfile(here.parent/'triple_moments/cells_56_16_18.bin',dtype='uint8').reshape(-1,16).astype('int64')
    n=len(C);D=np.array([[0]*4]*n,dtype='int64')
    for j in range(4):D[:,j]=C[:,[s for s in range(16) if s>>j&1]].sum(1)
    keys=np.empty_like(D)
    for i in range(4):
        companions=[j for j in range(4) if i!=j]
        ports=np.array([C[:,(1<<i)|(1<<j)]+4*C[:,15^(1<<j)] for j in companions]).T
        plain=np.c_[D[:,i],np.sort(ports,axis=1)]
        kinds,reverse=np.unique(plain,axis=0,return_inverse=True)
        keys[:,i]=np.array([lookup[tuple(r)] for r in kinds])[reverse]
        name=np.sort(8*D[:,companions]+ports,axis=1);small=D[:,i]==8
        keys[small,i]=((8*256+name[small,0])*256+name[small,1])*256+name[small,2]
    raw=np.c_[np.sort(keys,axis=1),np.sort(D,axis=1),20-C[:,0]]
    if with_pairs:
        pairs=[]
        for j in range(4):
            for k in range(j):
                mask=(1<<j)|(1<<k)
                co=C[:,[x for x in range(16) if x&mask==mask]].sum(axis=1)
                assert (co>=1).all() and (co<=6).all()
                a=np.minimum(D[:,j],D[:,k])-8;b=np.maximum(D[:,j],D[:,k])-8
                pairs.append(8*(9*a+b)+co)
        raw=np.c_[raw,np.sort(np.stack(pairs,axis=1),axis=1)]
    tab=np.unique(raw,axis=0)
    return tab[:,:4],tab[:,4:8],tab[:,8],tab[:,9:]
def price(h,idx,H,balanced=False,with_pairs=False):
    file=here/f'links_h{h}_{idx}.txt'
    if not file.is_file():return
    S=[]
    for line in file.open():
        d,w,*ts=map(int,line.split());assert len(ts)==d;S.append((d,w,ts))
    t,deg,e,all_pairs=rows(with_pairs);pick=np.ones(len(e),dtype=bool)
    for d,count in enumerate(H,8):
        if count<4:pick&=(deg==d).sum(1)<=count
    rr=t[pick];dd=e[pick];pairs=all_pairs[pick];floor=12492
    while True:
        allowed=set(map(int,np.unique(rr)));S=[s for s in S if all(k in allowed for k in s[2])]
        mx={v:max((w for d,w,_ in S if d==v),default=-10000) for v in range(8,17)}
        upper=sum(n*mx[d] for d,n in enumerate(H,8))
        if upper<floor:
            print('scalar',h,idx,upper,flush=True);return
        S=[s for s in S if upper-mx[s[0]]+s[1]>=floor]
        known={k for d,w,ts in S for k in ts};stay=np.isin(rr,list(known)).all(1)
        if stay.all():break
        rr=rr[stay];dd=dd[stay];pairs=pairs[stay]
    if not len(rr):print('no rows',h,idx,flush=True);return
    pair_ids=sorted(map(int,np.unique(pairs//8))) if with_pairs else []
    keys=sorted(known)+[-1-g for g in pair_ids]
    key={t:i for i,t in enumerate(keys)};K=len(key);L=len(S);I=[];J=[];V=[]
    def add(i,j,v):I.append(i);J.append(j);V.append(v)
    for i,(d,w,atoms) in enumerate(S):
        for t in atoms:add(i,key[t],1)
        add(i,K+d-8,1);add(i,K+10,w)
    rids=np.empty_like(rr)
    for j in range(4):
        un,rv=np.unique(rr[:,j],return_inverse=True);rids[:,j]=np.array([key[t] for t in un])[rv]
    inds=L+np.arange(len(rr));I=np.r_[I,np.repeat(inds,4),inds,inds,inds,inds];J=np.r_[J,rids.ravel(),*[np.full(len(rr),K+j) for j in (9,11,12,13)]]
    V=np.r_[V,-np.ones(4*len(rr)),np.ones(len(rr)),(dd>=2),dd,(dd==0)].astype('int64')
    if balanced:
        # The same family realizes both its total point-link weight and
        # its row deficits. Their difference is exactly 12,432.
        I=np.r_[I,inds];J=np.r_[J,np.full(len(rr),K+10)];V=np.r_[V,-6*dd]
    if with_pairs:
        for j in range(6):
            word=pairs[:,j]
            kinds,rv=np.unique(word//8,return_inverse=True)
            I=np.r_[I,inds];J=np.r_[J,np.array([key[-1-int(k)] for k in kinds])[rv]]
            V=np.r_[V,60//(word%8)]
    A=coo_matrix((V,(I,J)),shape=(len(rr)+L,K+14)).tocsr()
    b=np.r_[np.zeros(K),H,56,floor,1,34,23].astype('int64')
    groups=[(np.array([i for i,s in enumerate(S) if s[0]==d]),n) for d,n in enumerate(H,8) if n]
    groups.append((inds,56));bounds=[(-1.,1.)]*(K+14);bounds[-4:]=[(-.2,0),(-1,0),(0,1),(-1,0)]
    if balanced:
        b[K+10]=12432;b[K+12]=26;b[K+13]=31
        bounds[K+10]=(-.2,.2)
    for g in pair_ids:
        a,d=divmod(g,9);index=key[-1-g]
        capacity=H[a]*H[d] if a!=d else H[a]*(H[a]-1)//2
        b[index]=60*capacity;bounds[index]=(0,1)
    print('pricing',h,idx,'links',L,'rows',len(rr),'symbols',K,flush=True)
    mode=f'h{h}balance' if balanced else f'h{h}low'
    if with_pairs:mode=f'h{h}paircapacity'
    discover(A,b,bounds,groups,idx,keys,list(range(8,17)),[],mode)
if __name__=='__main__':
    h=int(sys.argv[1]);with_pairs='--pair-capacity' in sys.argv[2:]
    balanced=with_pairs or '--balanced' in sys.argv[2:]
    wanted={int(x) for x in sys.argv[2:] if x not in ('--balanced','--pair-capacity')}
    for l in (here/f'cases_h{h}.txt').open():
        i,*a=map(int,l.split())
        if not wanted or i in wanted:price(h,i,a[:9],balanced,with_pairs)
