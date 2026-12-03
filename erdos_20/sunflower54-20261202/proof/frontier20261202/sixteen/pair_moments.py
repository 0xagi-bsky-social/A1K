"""Exterior-pair orbits with the exact second moments of the eight cells at each root row."""
import sys
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from row_consistency import here,trial,all_roots,weight,load_root
from outer_sym import generators


class Rows:
    def __init__(self):self.r=[];self.c=[];self.v=[];self.b=[]
    def add(self,parts,b):
        j=len(self.b);self.b.append(b)
        for ids,z in parts:
            ids=np.atleast_1d(ids);z=np.broadcast_to(np.atleast_1d(z),ids.shape)
            ix=np.flatnonzero(z)
            if len(ix):self.r.append(np.full(len(ix),j,'int32'));self.c.append(ids[ix]);self.v.append(z[ix])
    def matrix(self,n):
        return coo_matrix((np.concatenate(self.v),(np.concatenate(self.r),np.concatenate(self.c))),shape=(len(self.b),n)).tocsr()


def model(i,cap,co,endpoint=True):
    dom=trial(i,cap,True,co)
    if len(dom)!=3:print(i,'arc excluded',dom,flush=True);return
    site,rows,edges=dom;K=all_roots()[i];raw=np.fromfile(here/f'pair_orbits_{i}.bin','int32')
    N,C,P,F,width=raw[:5];pv=raw[5:5+P];pe=raw[5+P:5+P+F];pos=5+P+F
    orbit=raw[pos:pos+N];data=raw[pos+N:].reshape(C,width);sN=data[:,0];G=orbit.max()+1;mass=np.bincount(orbit)
    M=np.loadtxt(here/f'mate_bound_{i}.txt',dtype='int32');S,k,u=M.T;assert len(S)==N and np.all(S[:-1]<S[1:])
    point=[];perms=generators(K)
    for v in pv:
        s={v}
        while True:
            t=s|{g[j] for g in perms for j in s}
            if t==s:break
            s=t
        point.append(s)
    loc={v:j for j,s in enumerate(point) for v in s};assert len(loc)==17
    E=Rows();U=Rows();objective=[];limits=[]
    def cols(c,ub):
        start=len(objective);objective.extend(c);limits.extend(np.broadcast_to(ub,(len(c),)));return np.arange(start,start+len(c),dtype='int32')
    x=cols(12*np.bincount(orbit,weights=k).astype('int64'),1)
    Y=cols(12*sN*(data[:,3]==0),1);E.add([(x,mass)],39)
    for g in range(G):
        inc=(data[:,1]==g).astype('int32')+(data[:,2]==g)
        E.add([(Y,sN*inc),(x[g],-38*mass[g])],0)
        U.add([(Y,sN*inc*(data[:,3]==0)),(x[g],int((k[orbit==g]-u[orbit==g]).sum()))],0)
    # The occupied-pair frequency cannot exceed either endpoint's frequency.
    for j in range(C if endpoint else 0):
        a,b=data[j,1:3];U.add([(Y[j],1),(x[a],-1)],0)
        if a!=b:U.add([(Y[j],1),(x[b],-1)],0)
    U.add([(x,np.bincount(orbit,weights=k).astype('int64')),(Y,sN*(data[:,3]==0))],544)
    degs=[];prob=[];score=[]
    for j,v in enumerate(pv):
        ds=np.unique(site[v][:,0]);degs.append(ds)
        pp=cols(np.zeros(len(ds),dtype='int64'),1);prob.append(pp)
        wmax=np.array([site[v][site[v][:,0]==d,1].max() for d in ds])
        zz=cols(np.full(len(ds),len(point[j]),dtype='int64'),wmax);score.append(zz)
        E.add([(pp,1)],1)
        dg=sum((r>>int(v))&1 for r in K);ix=np.flatnonzero((S&(1<<v))!=0)
        E.add([(pp,ds),(x,-np.bincount(orbit[ix],minlength=G))],dg)
        E.add([(pp,[(int(d)-dg)*(int(d)-dg-1)//2 for d in ds]),(Y,-data[:,4+j])],0)
        for h,d in enumerate(ds):U.add([(zz[h],1),(pp[h],-wmax[h])],0)
    for er,e in enumerate(pe):
        rawrow=rows[e];angles=edges[e];vs=sorted(a[0] for a in angles);cells=np.zeros((len(rawrow),8),'int32')
        for t,(v,a,b,col) in enumerate(angles):
            c,d,f=(1<<vs.index(q) for q in (v,a,b))
            for m,sh in [(c,15),(c|d,10),(c|f,5),(c|d|f,0)]:cells[:,m]=(rawrow[:,t]>>sh)&31
        cells[:,0]=39-cells.sum(axis=1)
        words=cols(np.zeros(len(cells),dtype='int64'),1);E.add([(words,1)],1)
        for m in range(7):
            mask=sum(1<<v for j,v in enumerate(vs) if (m>>j)&1);ix=np.flatnonzero((S&K[e])==mask)
            E.add([(words,cells[:,m]),(x,-np.bincount(orbit[ix],minlength=G))],0)
        for b in range(8):
            for a in range(b+1):
                both=cells[:,b]*(cells[:,a]-int(a==b))
                if a==b:both//=2
                coeff=data[:,4+P+36*er+b*(b+1)//2+a]
                E.add([(Y,coeff),(words,-both)],0)
        for t,(v,_,_,col) in enumerate(angles):
            group=site[v];keys=np.unique(group[:,col]);rep=loc[v]
            grades=sum((r>>v)&1 for r in K)+cells[:,[b for b in range(8) if (b>>vs.index(v))&1]].sum(axis=1)
            for j,d in enumerate(degs[rep]):
                qq=group[group[:,0]==d]
                wcost=np.full(len(keys),-1000,dtype='int64')
                np.maximum.at(wcost,np.searchsorted(keys,qq[:,col]),qq[:,1])
                z=wcost[np.searchsorted(keys,rawrow[:,t])]
                applicable=grades==d
                assert np.all(z[applicable]>=0)
                E.add([(words,applicable.astype('int32')),(prob[rep][j],-1)],0)
                U.add([(score[rep][j],1),(words,-np.where(applicable,z,0))],0)
    n=len(objective);a=E.matrix(n);b=U.matrix(n)
    return a,np.array(E.b,'int64'),b,np.array(U.b,'int64'),np.array(objective,'int64'),np.array(limits,'int64'),sum(weight(K,r) for r in K)


def run(i,cap,co,endpoint=True):
    inputs=model(i,cap,co,endpoint)
    if inputs is None:return
    E,b,U,r,w,ub,base=inputs
    print(i,cap,co,'variables',len(w),'equalities',len(b),'inequalities',len(r),'nonzeros',E.nnz+U.nnz,flush=True)
    sol=linprog(-w,A_eq=E,b_eq=b,A_ub=U,b_ub=r,bounds=list(zip(np.zeros(len(w)),ub)),method='highs' if endpoint else 'highs-ipm',options={'threads':1,'time_limit':75})
    print(i,'status',sol.status,sol.message,'optimum',base-sol.fun if sol.fun is not None else None,flush=True)
    if sol.status==0:
        scale=1000000;p=np.rint(-scale*sol.eqlin.marginals).astype('int64');q=np.maximum(0,np.rint(-scale*sol.ineqlin.marginals).astype('int64'))
        z=int(scale*base+b@p+r@q+np.maximum(0,scale*w-E.astype('int64').T@p-U.astype('int64').T@q)@ub)
        print('integer upper',i,z,'scale',scale,'threshold',18480*scale,flush=True)
        if z<18480*scale:np.savez_compressed(here/f'second_moment_{i}_c{cap}_k{co}_e{int(endpoint)}.npz',p=p,q=q,upper=z,scale=scale)
    load_root.cache_clear()
if __name__=='__main__':
    for a in sys.argv[3:]:run(int(a),int(sys.argv[1]),int(sys.argv[2]))
