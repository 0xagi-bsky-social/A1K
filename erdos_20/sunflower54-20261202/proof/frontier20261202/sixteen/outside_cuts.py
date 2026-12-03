"""Refine exterior degree-moment bounds with pair/triple capacities and incompatible exterior rows."""
from itertools import combinations
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from outside_lp import run as model
from row_consistency import here,all_roots,load_root


def search(root,cap=11,co=3,iterations=50):
    A,rhs,w,ub,const,S,k,u=model(root,True,cap=cap,co=co,return_model=True)
    n=len(w);N=len(S);offset=n-N;K=all_roots()[root]
    constraints=[];bounds=[];tags=[];seen=set()
    def add(t,idx,vs,b):
        if t in seen:return
        seen.add(t);constraints.append((idx,vs));bounds.append(b);tags.append(t)
    def same(t,idx,b):add(t,idx,np.ones(len(idx),dtype='int32'),b)
    for g in (2,3):
        for U in combinations(range(17),g):
            mask=sum(1<<j for j in U);fixed=sum((e&mask)==mask for e in K)
            ix=np.flatnonzero((S&mask)==mask)
            same(('capacity',mask),ix,(6 if g==2 else 2)-fixed)
    def graph(j):
        t=int(S[j]);out=np.zeros(N,dtype=bool)
        for r in K:
            inter=t&r
            out|=((S&t)==inter)&((S&r)==inter)
        out[j]=False
        return out
    cache={}
    def compat(j):
        if j not in cache:cache[j]=graph(j)
        return cache[j]
    for it in range(iterations):
        rr=[];cc=[];vv=[]
        for j,(a,b) in enumerate(constraints):
            rr.extend([j]*len(a));cc.extend(offset+a);vv.extend(b)
        U=coo_matrix((vv,(rr,cc)),shape=(len(constraints),n)).tocsr()
        sol=linprog(-w,A_eq=A,b_eq=rhs,A_ub=U,b_ub=bounds,bounds=list(zip(np.zeros(n),ub)),method='highs',options={'threads':1,'time_limit':45})
        print(root,it,sol.status,const-sol.fun if sol.fun is not None else None,'constraints',len(bounds),flush=True)
        if sol.status==2:
            # Lift all inequalities with an independent nonnegative slack. The
            # phase-I dual has a nonpositive coefficient on each original <= row.
            from scipy.sparse import hstack,vstack,identity
            from scipy.sparse import csr_matrix as empty
            m1=A.shape[0];m2=U.shape[0];M=vstack([A,U],format='csr');nr=m1+m2
            Q=vstack([empty((m1,m2)),identity(m2,format='csr')],format='csr')
            phase=linprog(np.r_[np.zeros(n+m2),np.ones(2*nr)],A_eq=hstack([M,Q,identity(nr),-identity(nr)]),b_eq=np.r_[rhs,bounds],
                bounds=list(zip(np.zeros(n),ub))+[(0,None)]*(m2+2*nr),options={'threads':1,'time_limit':90})
            if phase.status==0:
                p=np.rint(10000*phase.eqlin.marginals[:m1]).astype('int64')
                q=np.minimum(0,np.rint(10000*phase.eqlin.marginals[m1:]).astype('int64'))
                z=int(rhs@p+np.array(bounds)@q-np.maximum(0,A.astype('int64').T@p+U.astype('int64').T@q)@ub)
                print('exact infeasibility',z,flush=True)
                if z>0:save('infeas',root,cap,co,p,q,z,tags)
            return
        if sol.status!=0:return
        scale=10000;p=np.rint(-scale*sol.eqlin.marginals).astype('int64');q=np.maximum(0,np.rint(-scale*sol.ineqlin.marginals).astype('int64'))
        z=int(scale*const+rhs@p+np.array(bounds)@q+np.maximum(0,scale*w-A.astype('int64').T@p-U.astype('int64').T@q)@ub)
        print('integer upper',z,scale,flush=True)
        if z<18480*scale:
            save('upper',root,cap,co,p,q,z,tags);return
        before=len(seen);x=sol.x[-N:];active=np.flatnonzero(x>1e-6)
        for j in active:
            ix=active[compat(j)[active] & (x[active]+x[j]>1+1e-7)]
            for b in ix:
                if b>j:same(('clique',(int(j),int(b))),np.array([j,b]),1)
            dis=np.flatnonzero((S&S[j])==0)
            mult=39-int(u[j]-k[j]);val=x[dis].sum()+mult*x[j]
            if val>39+1e-6:add(('mate',int(j)),np.r_[dis,j],np.r_[np.ones(len(dis),dtype='int64'),mult],39)
        order=active[np.argsort(-x[active])]
        for j in order:
            cl=[int(j)];left=compat(j).copy()
            for z in order:
                if left[z]:cl.append(int(z));left&=compat(z)
            if len(cl)>2 and sum(x[cl])>1+1e-7:
                cl=tuple(sorted(cl));same(('clique',cl),np.array(cl),1)
        if len(seen)==before:return
    load_root.cache_clear()


def save(label,r,c,k,p,q,val,items):
    import json
    name=here/f'outside_cut_{r}_c{c}_k{k}_{label}.json'
    name.write_text(json.dumps({'root':r,'cap':c,'min_co':k,'mode':label,'integer':val,'scale':10000,
                               'equalities':p.tolist(),'inequalities':[[item,int(cost)] for item,cost in zip(items,q) if cost]})+'\n')
if __name__=='__main__':
    for v in sys.argv[3:]:search(int(v),int(sys.argv[1]),int(sys.argv[2]))
