"""Integer-priced relaxed upper bound for an entire board with h mutually nonadjacent maximum points."""
from pathlib import Path
import sys
import numpy as np
from scipy.sparse import coo_matrix,csr_matrix,hstack
from scipy.optimize import linprog
p=Path(__file__).resolve().parent;v=int(sys.argv[1]);h=int(sys.argv[2]);minD=int(sys.argv[3]) if len(sys.argv)>3 else 9
raw=np.fromfile(p/f'degree19_data{v}.bin',dtype=np.int32);pad,ns,nr=map(int,raw[:3]);S=raw[3:3+ns*17].reshape(-1,17);R=raw[3+ns*17:].reshape(-1,13)
S=S[S[:,0]+8>=minD];R=R[(R[:,12]<=1)&(R[:,5:5+minD-8]==0).all(1)]
# Remove unused row tokens and impossible stars before setting prices.
while True:
 nS,nR=len(S),len(R);ss=np.zeros(pad+1,bool);ss[S[:,2:].ravel()]=1;R=R[ss[R[:,1:5]].all(1)]
 rr=np.zeros(pad+1,bool);rr[R[:,1:5].ravel()]=1;rr[pad]=1;S=S[rr[S[:,2:]].all(1)]
 if len(S)==nS and len(R)==nR:break
ns,nr=len(S),len(R);tok,inv=np.unique(np.r_[S[:,2:].ravel(),R[:,1:5].ravel()],return_inverse=True);assert tok[-1]==pad;k=len(tok)-1
rows=np.r_[np.repeat(np.arange(ns),15),ns+np.repeat(np.arange(nr),4)];values=np.r_[np.ones(ns*15,dtype=np.int8),np.full(nr*4,-1,dtype=np.int8)]
A=coo_matrix((values,(rows,inv)),shape=(ns+nr,k+1)).tocsr()[:,:k]
group=np.r_[(S[:,0]==7).astype(int),(2+(R[:,12]==1)).astype(int)];w=np.r_[S[:,1],np.zeros(nr,dtype=int)]
A=hstack([A,csr_matrix(np.r_[np.zeros(ns,dtype=int),6*R[:,0]][:,None]),csr_matrix(np.r_[S[:,0]+8,np.zeros(nr,dtype=int)][:,None]),coo_matrix((np.ones(ns+nr,dtype=np.int8),(np.arange(ns+nr),group)),shape=(len(group),4))],format='csr')
mult=np.array([v-h,h,55-15*h,15*h]);tot=np.r_[np.zeros(k),6,220,mult];groups=[np.flatnonzero(group==j)for j in range(4)];chosen=set();print('board',v,'h',h,'min',minD,'groups',list(map(len,groups)),'labels',k,flush=True)
for g in groups:
 if len(g):chosen.update(g[np.linspace(0,len(g)-1,min(15,len(g)),dtype=int)])
for it in range(120):
 idx=np.array(sorted(chosen),dtype=int);sol=linprog(tot,A_ub=-A[idx],b_ub=-w[idx],bounds=[(-140,140)]*k+[(-30,1),(-1000,1000)]+[(-20000,20000)]*4,options={'threads':1})
 if not sol.success:print(sol.message,flush=True);break
 if sol.fun>=12216-1e-8:print('active relaxation already supports objective',sol.fun,'iteration',it,flush=True);break
 scale=100000;z=np.rint(scale*sol.x[:-4]).astype(np.int64);vals=w.astype(np.int64)*scale-A[:,:-4]@z
 U=int(np.dot(mult,np.array([vals[g].max() if len(g) else 0 for g in groups],dtype=np.int64))+6*z[k]+220*z[k+1])
 if U<12216*scale:
  print('integer certificate',U/scale,'iteration',it,flush=True);np.savez(p/f'whole19_price{v}_{h}_{minD}.npz',scale=scale,token=tok[:-1],z=z,upper=U);break
 viol=vals/scale-sol.x[-4:][group];old=len(chosen)
 for g in groups:
  x=g[viol[g]>1e-8]
  if len(x):count=min(len(x),25);chosen.update(x[np.argpartition(viol[x],-count)[-count:]])
 if len(chosen)==old:print('no strict integer certificate',U/scale,flush=True);break
