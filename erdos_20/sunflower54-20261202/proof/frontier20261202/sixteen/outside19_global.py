"""Test the aggregate disjoint-mate identity with literal exterior four-set columns."""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from row19 import here,trial,all_roots,weight


def run(i,with_site_words,hist=None,cap=15,co=1,return_model=False,ban=None):
    data=trial(i,11 if hist is not None else cap,True,co,ban=ban);
    if len(data)!=3:
        print(i,cap,co,"preliminary exclusion",data,flush=True);return
    sites,rows,edges=data;root=all_roots()[i]
    roles=[];rcols=[];X=[];Y=[];V=[];rhs=[];scores=[];limits=[]
    def eq(columns,values,b):
        rid=len(rhs);rhs.append(b);X.extend([rid]*len(columns));Y.extend(columns);V.extend(values)
    def add(n,s):
        start=len(scores);scores.extend(s);limits.extend([(0,1)]*n);return np.arange(start,start+n)
    for v,s in enumerate(sites):
        keys=s[:,[0,*list(range(4,s.shape[1],3))]] if with_site_words else s[:,:1]
        uniq,idx=np.unique(keys,axis=0,return_inverse=True);w=np.full(len(uniq),-1000.);np.maximum.at(w,idx,s[:,1])
        ids=add(len(uniq),w);eq(ids,[1]*len(ids),1);roles.append((ids,uniq))
    for e,raw in enumerate(rows):
        ids=add(len(raw),[0]*len(raw));eq(ids,[1]*len(ids),1)
        vs=sorted(t[0] for t in edges[e]);counts=np.zeros((len(raw),8),dtype='int64')
        for j,(v,x,y,c) in enumerate(edges[e]):
            a,b,z=(1<<vs.index(t) for t in (v,x,y))
            for bit,shift in [(a,15),(a|b,10),(a|z,5),(a|b|z,0)]:counts[:,bit]=(raw[:,j]>>shift)&31
            if with_site_words:
                cols,choices=roles[v];values=choices[:,1+(c-4)//3];rawv=raw[:,j]
                for val in np.unique(rawv):
                    p=cols[values==val];q=ids[rawv==val]
                    eq(np.r_[p,q],np.r_[np.ones(len(p)),-np.ones(len(q))],0)
        counts[:,0]=39-counts.sum(axis=1);rcols.append((ids,counts,vs))
    if hist is not None:
        from collections import Counter
        for d,num in Counter(hist).items():
            cols=np.array([ix for ids,choices in roles for ix,z in zip(ids,choices) if z[0]==d],dtype='int64')
            eq(cols,[1]*len(cols),num)
        for j,(ids,choices) in enumerate(roles):
            for idx,z in zip(ids,choices):
                if (j>=12)!=(z[0]>=12) or z[0] not in hist:limits[idx]=(0,0)
    caps=np.loadtxt(here/f'mate_bound_{i}.txt',dtype='int64');assert len(caps)==2380;S,k,u=caps.T;u=np.minimum(u,19)
    si=add(len(S),6*(k+u));eq(si,[1]*len(si),39)
    rowbound=here/f'row_bound_{i}.txt'
    if rowbound.exists():
        computed=np.loadtxt(rowbound,dtype='int64');assert np.array_equal(S,computed[:,0])
        for h,z in enumerate(computed[:,2]):
            if z<0:limits[si[h]]=(0,0)
    for v,(ids,gs) in enumerate(roles):
        pts=si[(S&(1<<v))!=0];eq(np.r_[ids,pts],np.r_[gs[:,0],-np.ones(len(pts))],sum((r>>v)&1 for r in root))
    for e,(ids,values,vs) in enumerate(rcols):
        re=sum(1<<v for v in vs)
        for m in range(7):
            mask=sum((1<<v) for j,v in enumerate(vs) if (m>>j)&1)
            pts=si[(S&re)==mask];eq(np.r_[ids,pts],np.r_[values[:,m],-np.ones(len(pts))],0)
    A=coo_matrix((np.array(V), (np.array(X),np.array(Y))),shape=(len(rhs),len(scores))).tocsr()
    const=sum(weight(root,r) for r in root)
    print(i,with_site_words,hist,'rows',len(rhs),'cols',len(scores),'nonzeros',A.nnz,flush=True)
    if return_model:return A,np.array(rhs,dtype="int64"),np.array(scores,dtype="int64"),np.array([r[1] for r in limits],dtype="int64"),int(const),S,k,u
    res=linprog(-np.array(scores),A_eq=A,b_eq=rhs,bounds=limits,method='highs',options={'threads':1,'time_limit':50})
    print(i,with_site_words,res.message,'optimum',None if res.fun is None else const-res.fun,'target',18480,flush=True)
    if res.status==2:
        from scipy.sparse import hstack,identity
        nr=len(rhs);I=identity(nr,format='csr')
        phase=linprog(np.r_[np.zeros(len(scores)),np.ones(2*nr)],A_eq=hstack([A,I,-I],format='csr'),b_eq=rhs,
                      bounds=limits+[(0,None)]*(2*nr),method='highs',options={'threads':1,'time_limit':90})
        if phase.status==0:
            scale=10000;p=np.rint(phase.eqlin.marginals*scale).astype('int64')
            ub=np.array([k[1] for k in limits],dtype='int64')
            margin=int(np.array(rhs,dtype='int64')@p-np.maximum(0,A.astype('int64').T@p)@ub)
            print('integer infeasibility margin',margin,'scale',scale,flush=True)
            if margin>0:
                np.savez_compressed(here/f'outside_farkas_{i}_c{cap}_k{co}_{0 if hist is None else sum(17**j*v for j,v in enumerate(hist))}.npz',price=p,margin=margin,scale=scale)
    if res.status==0 and const-res.fun<18480-1e-5:
        # Direct numerical dual rounding and integer evaluation across all
        # bounded primal columns. This remains safe even when HiGHS returns
        # numerically inexact dual multipliers.
        scale=10000;p=np.rint(-res.eqlin.marginals*scale).astype('int64')
        mx=np.maximum(0,scale*np.array(scores,dtype='int64')-(A.astype('int64').T@p))*np.array([k[1] for k in limits],dtype='int64')
        upper=int(scale*const+np.array(rhs,dtype='int64')@p+mx.sum())
        print('integer upper',upper, 'scale',scale,flush=True)
        if upper<18480*scale:np.savez_compressed(here/f'outside_proof_{i}_c{cap}_k{co}_{0 if hist is None else sum(17**j*v for j,v in enumerate(hist))}.npz',price=p,upper=upper,scale=scale)
if __name__=='__main__':
    for x in sys.argv[2:]:run(int(x),bool(int(sys.argv[1])))
