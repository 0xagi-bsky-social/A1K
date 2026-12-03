"""Signed incidence inequalities for four peaks of mutual multiplicity at most one."""
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
import sys,json
p=Path(__file__).resolve().parent;v=int(sys.argv[1]);from scipy.sparse import csr_matrix
source=p/f'four_peak_scores{v}.txt'
tags=set();n=0
for l in source.open():
 a=list(map(int,l.split()));tags.update(a[7:]);n+=1
tags=sorted(tags);ix={x:i for i,x in enumerate(tags)};G=len(tags)
raw=np.zeros((n,G+9),dtype=np.int16);weights=np.zeros(n,dtype=np.int16)
for i,l in enumerate(source.open()):
 d,w,b,s0,s2,w0,w2,*ts=map(int,l.split());weights[i]=w
 for t in ts:raw[i,ix[t]]+=1 if d==15 else -1
 raw[i,G:]=[d,s0,s2,-w0,-w2,w0+w2-w,-b,int(d==15),int(d!=15)]
for n2 in (5,6):
 n0=n2-5;n1=55-n2-n0;mask=(raw[:,G+1]<=n0) & ((n2==5) | (raw[:,G+7]==0) | (raw[:,G+2]==3))
 A=csr_matrix(raw[mask].astype(np.int32));W=weights[mask].astype(np.int64);h=A[:,G+7].toarray().ravel()>0
 totals=np.r_[np.zeros(G,dtype=int),220,4*n0,4*n2,-216*n0,-216*n2,-216*n1,-3*(220-10*v),4,v-4].astype(np.int64)
 indices=set();groups=[np.flatnonzero(h),np.flatnonzero(~h)]
 for group in groups:indices.update(group[np.linspace(0,len(group)-1,min(64,len(group)),dtype=int)])
 for z in range(100):
  idx=np.array(sorted(indices),dtype=int);res=linprog(totals,A_ub=-A[idx],b_ub=-W[idx],bounds=[(-1000,1000)]*(G+3)+[(0,1000)]*4+[(-100000,100000)]*2,options={'threads':1})
  assert res.success,res.message
  violations=W-A@res.x
  if res.fun>=11952 or max(violations)<1e-7:break
  for gr in groups:
   cnt=min(30,len(gr));indices.update(gr[np.argpartition(violations[gr],-cnt)[-cnt:]])
 assert res.success,res.message
 scale=10000;prices=np.rint(scale*res.x[:-2]).astype(np.int64);gap=scale*W-A[:,:-2]@prices
 U=int(totals[:-2]@prices+4*max(gap[h])+(v-4)*max(gap[~h]));print(v,n2,'signatures',len(W),'scored maximum',U/scale,'lower',11952,'eliminated',U<11952*scale,flush=True)
 if U<11952*scale:(p/f'four_peak_price{v}_{n2}.json').write_text(json.dumps(dict(tags=tags,scale=scale,prices=list(map(int,prices)),upper=U))+'\n')
