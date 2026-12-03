"""Sparse signed pricing of finite local trace convex hulls."""
from block_model import *
def exact(model,cert):
 n,base,blocks=model
 if isinstance(cert,dict):assert not blocks[cert['empty']][1];return 1
 a,z=cert;lhs=[0]*n;right=0
 for i,m in a:
  assert type(m)==int and m>=0
  row,b=base[i];right+=b*m
  for j,w in row:lhs[j]+=w*m
 assert len(z)==len(blocks)
 for (usage,patterns),items in zip(blocks,z):
  coeff=dict(items);assert len(coeff)==len(items)
  if any(type(v)!=int for v in coeff.values()):raise AssertionError()
  for k,v in coeff.items():
   for j,w in usage[k]:lhs[j]+=v*w
  right+=max(sum(coeff.get(t,0)*q for t,q in p) for p in patterns)
 return sum(min(v,0) for v in lhs)-right
def discover(model):
 import numpy as np
 from scipy.optimize import linprog
 from scipy.sparse import csr_matrix
 n,base,blocks=model
 for k,(z,p) in enumerate(blocks):
  if not p:return {'empty':k}
 a=len(base);pos=[];offset=a
 for z,p in blocks:pos.append(offset);offset+=len(z)
 width=offset-a;negative=width;begin_B=offset+width;begin_l=begin_B+len(blocks);M=begin_l+n
 # alpha and signed (positive-minus-negative) coordinates are nonnegative.
 ub=[(0,None)]*begin_B+[(None,None)]*len(blocks)+[(None,0)]*n
 obj=[1]*begin_B+[0]*(M-begin_B)
 cols=[{} for i in range(n)]
 for i,(row,b) in enumerate(base):
  for j,w in row:cols[j][i]=-w
 mats=[];seed=[]
 for k,(use,patterns) in enumerate(blocks):
  for t,ix in enumerate(use):
   for j,w in ix:cols[j][pos[k]+t]=-w;cols[j][pos[k]+t+negative]=w
  if len(use)>80:
   index=[];values=[];ptr=[0]
   for pt in patterns:
    for t,w in pt:index.append(t);values.append(w)
    ptr.append(len(index))
   T=csr_matrix((np.array(values,dtype=np.int16),index,ptr),shape=(len(patterns),len(use)))
   seed.append(set(map(int,np.asarray(T.argmin(axis=0)).ravel()))|set(map(int,np.asarray(T.argmax(axis=0)).ravel())))
  else:
   T=np.zeros((len(patterns),len(use)),dtype=np.int16)
   for m,pt in enumerate(patterns):
    for t,w in pt:T[m,t]=w
   seed.append(set(map(int,np.argmin(T,axis=0)))|set(map(int,np.argmax(T,axis=0))))
  mats.append(T)
 for j in range(n):cols[j][begin_l+j]=1
 split={i:b for i,(r,b) in enumerate(base) if b}
 for j in range(len(blocks)):split[begin_B+j]=1
 for j in range(n):split[begin_l+j]=-1
 prior=[list(d.items()) for d in cols]+[list(split.items())];bp=[0]*n+[-1]
 for it in range(120):
  allrows=list(prior)
  for k,(use,pats) in enumerate(blocks):
   for j in sorted(seed[k]):
    rr=[(begin_B+k,-1)]
    for t,v in pats[j]:rr.append((pos[k]+t,v));rr.append((pos[k]+t+negative,-v))
    allrows.append(rr)
  ix=[];vs=[];ptr=[0]
  for row in allrows:
   for j,w in row:ix.append(j);vs.append(w)
   ptr.append(len(ix))
  mat=csr_matrix((vs,ix,ptr),shape=(len(allrows),M))
  sol=linprog(obj,A_ub=mat,b_ub=bp+[0]*(len(allrows)-len(bp)),bounds=ub,method='highs')
  if sol.status==2:return None
  assert sol.success,sol.message
  x=sol.x;positive=[];zs=[]
  for k,((use,pats),T) in enumerate(zip(blocks,mats)):
   start=pos[k];num=len(use);v=x[start:start+num]-x[start+negative:start+negative+num]
   scores=T@v;zs.append(v)
   # Add multiple distinct maximizers when the separating direction is too optimistic.
   viol=np.where(scores>x[begin_B+k]+1e-7)[0]
   if len(viol):
    add=viol if len(viol)<=6 else viol[np.argpartition(scores[viol],-6)[-6:]]
    seed[k].update(map(int,add));positive.append(float(scores.max()-x[begin_B+k]))
  if not positive or sum(positive)<.99:
   rate=10**7;ca=[[j,round(float(v)*rate)] for j,v in enumerate(x[:a]) if round(float(v)*rate)>0]
   cz=[[[t,round(float(v)*rate)] for t,v in enumerate(w) if round(float(v)*rate)] for w in zs]
   if exact(model,[ca,cz])>0:return [ca,cz]
  if not positive:raise RuntimeError('unrounded separator failed exact comparison')
 return None
def run(d,c,low,special,cap,bin1,bin2,check):
 m=build(c,d,low,bin1,bin2,special,cap);suffix='-'.join(map(str,special)) or 'none'
 name=HERE/f'orbitprice-{d}-{c}-16-min{low}-cap{cap or 15}-hi{suffix}.json'
 if check:info=json.loads(name.read_text());p=info['certificate']
 else:p=discover(m)
 margin=exact(m,p) if p is not None else None
 if p is not None:assert margin>0
 info=dict(degree=d,model=c,minimum=low,cap=cap,additional_high=list(special),row_orbits=m[0],base_constraints=len(m[1]),block_sizes=[len(z) for i,z in m[2]],margin=margin,certificate=p)
 if check:assert info==json.loads(name.read_text())
 else:name.write_text(json.dumps(info,separators=(',',':'))+'\n')
 print('BLOCK PRICE',d,c,low,special,'margin',margin,'pattern counts',info['block_sizes'],flush=True)
 return margin
if __name__=='__main__':
 d,low=map(int,sys.argv[4:6]);cap=None;positions=tuple(int(v) for v in sys.argv[6].split(',') if v!='-')
 for c in map(int,sys.argv[7:]):run(d,c,low,positions,cap,sys.argv[1],sys.argv[2],sys.argv[3]=='check')
