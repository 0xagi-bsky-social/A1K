"""Couple the two ends of every exterior disjoint pair across classes of exterior four-sets."""
from collections import Counter,defaultdict
import sys
import numpy as np
from scipy.sparse import coo_matrix, hstack,csr_matrix
from scipy.optimize import linprog
from outside19_global import run as base_model
from row19 import here,all_roots,load_root
from outer_sym import generators


def buckets(root,S,mode):
    K=all_roots()[root]
    if mode=='orbit':
        slot={s:j for j,s in enumerate(S.tolist())};parent=list(range(len(S)))
        def top(x):
            if parent[x]!=x:parent[x]=top(parent[x])
            return parent[x]
        vs=[tuple(k for k in range(17) if s>>k&1) for s in S.tolist()]
        for perm in generators(K):
            p=[1<<j for j in perm]
            for j,v in enumerate(vs):parent[top(slot[sum(p[t] for t in v)])]=top(j)
        orbits=sorted(set(top(j) for j in range(len(S))));lookup={v:j for j,v in enumerate(orbits)}
        return np.array([lookup[top(j)] for j in range(len(S))])
    span=max(K).bit_length();lab=[(sum(not s&e for e in K),(s>>span).bit_count()) for s in S.tolist()]
    if mode=='k':lab=[(x,) for x,y in lab]
    kinds={v:j for j,v in enumerate(sorted(set(lab)))}
    return np.array([kinds[t] for t in lab])


def run(i,cap,co,mode,return_model=False):
    init=base_model(i,True,cap=cap,co=co,return_model=True)
    if init is None:return
    A,b,w,ub,const,S,k,u=init
    N=len(S);offset=len(w)-N;K=all_roots()[i];group=buckets(i,S,mode)
    count=group.max()+1;mark=np.zeros(N,dtype='int32')
    for j,r in enumerate(K):mark+=((S&r)==0)*(1<<j)
    partners=np.zeros((N,count),dtype='int16')
    for j,s in enumerate(S):partners[j]=np.bincount(group[((S&s)==0)&((mark&mark[j])==0)],minlength=count)
    pairs=[];groups=[np.flatnonzero(group==t) for t in range(count)]
    for a,g in enumerate(groups):
        for c in range(a,count):
            m=partners[g,c].sum()
            if m:pairs.append((a,c,m//2 if a==c else m))
    n=len(w);num=n+len(pairs);eq=hstack([A,csr_matrix((A.shape[0],len(pairs)))],format='csr')
    rr=[];cc=[];data=[];rhs=[];keys=[]
    def add(key,idx,val,z):
        rr.extend([len(rhs)]*len(idx));cc.extend(idx);data.extend(val);rhs.append(z);keys.append(key)
    w=w.copy();w[offset:]=12*k
    w=np.r_[w,np.full(len(pairs),12)];ubs=np.r_[ub,np.array([min(522,m) for a,d,m in pairs])]
    for j,(a,d,m) in enumerate(pairs):
        for f,t in [(a,d)] if a==d else [(a,d),(d,a)]:
            g=groups[f];z=partners[g,t];ix=g[z>0];z=z[z>0]
            add(('between',f,t),np.r_[offset+ix,n+j],np.r_[-z,2 if a==d else 1],0)
    for f,g in enumerate(groups):
        ix=[];val=[]
        for j,(a,d,m) in enumerate(pairs):
            if a==f or d==f:ix.append(n+j);val.append((a==f)+(d==f))
        add(('cap',f),np.r_[offset+g,np.array(ix,dtype='int32')],np.r_[k[g]-u[g],val],0)
    add(('edgecap',),np.r_[offset+np.arange(N),n+np.arange(len(pairs))],np.r_[k,np.ones(len(pairs),dtype='int32')],522)
    U=coo_matrix((data,(rr,cc)),shape=(len(rhs),num)).tocsr();rhs=np.array(rhs)
    print('transport',i,cap,co,mode,'classes',count,'edge pairs',len(pairs),'variables',num,'constraints',len(rhs),flush=True)
    if return_model:return eq,b,U,rhs,w,ubs,const
    sol=linprog(-w,A_eq=eq,b_eq=b,A_ub=U,b_ub=rhs,bounds=list(zip(np.zeros(num),ubs)),method='highs',options={'threads':1,'time_limit':60})
    print(i,sol.status,None if sol.fun is None else const-sol.fun,flush=True)
    if sol.status==0:
        scale=1000000;p=np.rint(-scale*sol.eqlin.marginals).astype('int64');q=np.maximum(0,np.rint(-scale*sol.ineqlin.marginals).astype('int64'))
        z=int(scale*const+b@p+rhs@q+np.maximum(0,scale*w-eq.astype('int64').T@p-U.astype('int64').T@q)@ubs)
        print('confirmed upper',i,z,scale,flush=True)
        if z<18480*scale:np.savez_compressed(here/f'transport19_{i}_c{cap}_k{co}_{mode}.npz',p=p,q=q,upper=z,scale=scale)
    load_root.cache_clear()
if __name__=='__main__':
    for a in sys.argv[4:]:run(int(a),int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
