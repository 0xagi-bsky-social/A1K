"""Price every full incidence against the exact common graphs of a distinguished unique maximum."""
from pathlib import Path
import sys
import numpy as np
from scipy.sparse import coo_matrix,csr_matrix,hstack
from scipy.optimize import linprog
p=Path(__file__).resolve().parent;raw=np.fromfile(p/'colored17_1.bin',dtype=np.int32);pad,ng,ns,nr=raw[:4]
S=raw[4:4+ns*34].reshape(-1,34);R=raw[4+ns*34:].reshape(-1,6);peak=S[S[:,0]==15];S=S[S[:,0]!=15]
for index in map(int,sys.argv[1:]):
 root=peak[index];gm=np.bincount(root[17:][root[17:]>=0],minlength=ng);assert gm.sum()==16
 st=S[gm[S[:,17]]>0];rr=R;token0=root[2:17];assert pad not in token0
 groups0=sorted(set(st[:,17]))
 while len(st) and len(rr):
  nS,nR=len(st),len(rr);t1=np.zeros(pad+1,bool);t1[st[:,2:17].ravel()]=1;t1[token0]=1;rr=rr[t1[rr[:,2:]].all(1)]
  av=np.zeros(pad+1,bool);av[rr[:,2:].ravel()]=1;av[pad]=1;st=st[av[st[:,2:17]].all(1)];nS1,nR1=len(st),len(rr)
  if nS==nS1 and nR==nR1:break
 if not len(st)or not len(rr)or any(not (st[:,17]==g).any()for g in np.flatnonzero(gm)):
  print('root state',index,'empty',flush=True);continue
 ns,nr=len(st),len(rr);tok,inv=np.unique(np.r_[st[:,2:17].ravel(),rr[:,2:].ravel(),token0],return_inverse=True);k=len(tok)-1;assert tok[-1]==pad
 rootfreq=np.bincount(inv[-15:],minlength=k+1)[:k];si=inv[:-15];I=np.r_[np.repeat(np.arange(ns),15),ns+np.repeat(np.arange(nr),4)];V=np.r_[np.ones(ns*15,dtype=np.int8),np.full(nr*4,-1,dtype=np.int8)]
 feat=coo_matrix((V,(I,si)),shape=(ns+nr,k+1)).tocsr()[:,:k]
 sg=np.flatnonzero(gm);lookup={g:i for i,g in enumerate(sg)};groups=np.r_[np.array([lookup[g] for g in st[:,17]]),len(sg)+rr[:,1]];ngp=len(sg)+2
 A=hstack([feat,csr_matrix(np.r_[np.zeros(ns,dtype=int),6*rr[:,0]][:,None]),csr_matrix(np.r_[st[:,0],np.zeros(nr,dtype=int)][:,None]),coo_matrix((np.ones(ns+nr,dtype=np.int8),(np.arange(ns+nr),groups)),shape=(ns+nr,ngp))],format='csr')
 W=np.r_[st[:,1],np.zeros(nr,dtype=int)];mult=np.r_[gm[sg],40,15];tot=np.r_[-rootfreq,18,205,mult];group=[np.flatnonzero(groups==j) for j in range(ngp)]
 chosen=set()
 for g in group:chosen.update(g[np.linspace(0,len(g)-1,min(15,len(g)),dtype=int)])
 print('root state',index,'weight',root[1],'stars',ns,'whole rows',nr,'unknown prices',k,flush=True)
 for it in range(130):
  ix=np.array(sorted(chosen),dtype=np.int64);sol=linprog(tot,A_ub=-A[ix],b_ub=-W[ix],bounds=[(-180,180)]*k+[(-25,1),(-1000,1000)]+[(-20000,20000)]*ngp,options={'threads':1})
  if not sol.success:print('solver failure',sol.message,flush=True);break
  if sol.fun+root[1]>=12228-1e-8:print('root state',index,'fractional',it,sol.fun+root[1],flush=True);break
  scale=100000;z=np.rint(scale*sol.x[:k+2]).astype(np.int64);res=scale*W-A[:,:k+2]@z
  U=int(scale*root[1]+tot[:k+2].astype(np.int64)@z+mult@np.array([max(res[g])for g in group],dtype=np.int64))
  if U<12228*scale:
   print('root state',index,'strict',it,U,flush=True);np.savez(p/f'one_peak17_certificate{index}.npz',root=root,scale=scale,z=z,tokens=tok[:-1],upper=U);break
  gaps=res/scale-sol.x[k+2:][groups];old=len(chosen)
  for g in group:
   ts=g[gaps[g]>1e-8]
   if len(ts):n=min(24,len(ts));chosen.update(ts[np.argpartition(gaps[ts],-n)[-n:]])
  if old==len(chosen):print('no strict separator',U,flush=True);break
