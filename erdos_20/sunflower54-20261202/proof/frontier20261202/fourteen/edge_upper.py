"""Integer upper bounds for W averaged over complete point-link and row tokens at fixed peak count."""
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix,csr_matrix,hstack,vstack
from scipy.optimize import linprog
import sys,json
from prices import here,load
from moment import profiles
def solve(h,minimum,total=None,selected=None):
 n,S,R=load(17);W0=12216 if minimum==1 else 12540
 pp=[p for p in profiles(17) if p[-1]==h];weights=np.array([359,442,533,636,741,858])
 if total is not None:W0=11880+6*total
 if selected is not None:pp=[p for p in pp if tuple(p)==tuple(selected)]
 pp=np.asarray([p for p in pp if p@weights>=W0])
 if not len(pp):return print(h,'arithmetic empty',flush=True)
 ppgr=pp[:,:].max(0);sd=S[:,0]-9;allowed=np.array([max((p@weights-W0 for p in pp if p[g]),default=-100000) for g in range(6)])
 S=S[weights[sd]-S[:,1]<=allowed[sd]]
 R=R[R[:,0]>=minimum];
 if total is not None:R=R[R[:,0]<=minimum+total-55*minimum]
 R=R[np.any(np.array([(R[:,5:]<=p).all(1) for p in pp]),axis=0)]
 # Consistent corners and one global total weight budget, even before selecting prices.
 while len(S) and len(R):
  old=len(S)+len(R);valid=np.zeros(n+1,bool);valid[S[:,2:]]=True;R=R[valid[R[:,1:5]].all(1)]
  valid[:]=False;valid[R[:,1:5]]=True;valid[n]=True;S=S[valid[S[:,2:]].all(1)]
  if total is not None and len(R):
   lo=np.full(n+1,1000);lo[n]=0;np.minimum.at(lo,R[:,1:5].ravel(),np.repeat(R[:,0]-minimum,4));S=S[lo[S[:,2:]].sum(axis=1)<=total-55*minimum]
  cap=np.array([max(S[S[:,0]==d,1],default=-100000) for d in range(9,15)])
  pp=pp[(pp@cap)>=W0]
  if not len(pp):return print(h,'support empty',flush=True)
  sd=S[:,0]-9;allowed=np.array([max((p@cap-W0 for p in pp if p[g]),default=-100000) for g in range(6)])
  S=S[cap[sd]-S[:,1]<=allowed[sd]]
  if len(S)+len(R)==old:break
 if not len(S) or not len(R):return print(h,'token empty',flush=True)
 ns=len(S);N=len(S)+len(R)
 tokens=np.r_[S[:,2:].ravel(),R[:,1:5].ravel()];vocab,idx=np.unique(tokens,return_inverse=True)
 row=np.r_[np.repeat(np.arange(ns),14),np.repeat(ns+np.arange(len(R)),4)]
 value=np.r_[np.ones(ns*14,dtype=int),-np.ones(len(R)*4,dtype=int)]
 z=coo_matrix((value,(row,idx)),shape=(N,len(vocab))).tocsr();z=z[:,:-1] if vocab[-1]==n else z;vocab=vocab[:z.shape[1]]
 group=np.r_[S[:,0]-9,np.full(len(R),6)];V=np.r_[S[:,1],np.zeros(len(R),dtype=int)]
 G=coo_matrix((np.ones(N),(np.arange(N),group)),shape=(N,7)).tocsr();M=hstack([z,G,csr_matrix((N,1))],format='csr');nz=z.shape[1]
 spectra=csr_matrix(np.c_[np.zeros((len(pp),nz)),pp,np.full(len(pp),55),-np.ones(len(pp))])
 obj=np.r_[np.zeros(nz+7),1];bounds=[(-150,150)]*nz+[(-20000,20000)]*7+[(-100000,100000)]
 gs=[np.where(group==g)[0] for g in range(7)];chosen=set()
 for ids in gs:
  if len(ids):chosen.update(ids[np.linspace(0,len(ids)-1,min(14,len(ids)),dtype=int)])
 scale=100000;best=10**18;path=here/('edge17_h%d_d%d'%(h,minimum)+('' if total is None else '_T%d'%total)+('' if selected is None else '_'+'-'.join(map(str,selected)))+'.json')
 for it in range(95):
  active=np.array(sorted(chosen),dtype=int)
  opt=linprog(obj,A_ub=vstack([-M[active],spectra],format='csr'),b_ub=np.r_[-V[active],np.zeros(len(pp))],bounds=bounds,options={'threads':1})
  assert opt.success,opt.message
  pr=np.rint(opt.x[:nz]*scale).astype(np.int64)
  resid=scale*V-np.asarray(z@pr).astype(np.int64)
  ceiling=np.array([max(resid[g],default=0) for g in gs])
  U=int(max(pp@ceiling[:6]+55*ceiling[6]))
  if U<best:
   best=U
   doc=dict(h=h,minDelta=minimum,exact_total=total,selected=selected,weight_min=W0,scale=scale,degree_maxima=ceiling[:6].tolist(),row_max=int(ceiling[6]),upper=U,token_prices=[[int(i),int(c)] for i,c in zip(vocab,pr) if c])
   path.write_text(json.dumps(doc,separators=(',',':'))+'\n')
  if U<scale*W0 or (best/scale-opt.fun)<0.01:break
  gap=resid/scale-opt.x[nz:nz+7][group];more=set()
  for ids in gs:
   if len(ids):
    bad=ids[gap[ids]>1e-7]
    if len(bad):
     take=min(len(bad),30);more.update(bad[np.argpartition(gap[bad],-take)[-take:]])
  more-=chosen
  if not more:break
  chosen.update(more)
 print('h',h,'min deficit',minimum,'spectra',len(pp),'links',ns,'rows',len(R),'best upper',best,'scale',scale,'required',W0*scale,'edge lower',-(-(18480*scale-best)//(12*scale)),'iteration',it,flush=True)
if __name__=='__main__':
 a=int(sys.argv[1])
 for h in map(int,sys.argv[2:]):solve(h,a)
