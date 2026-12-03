"""Fractional upper bounds for arbitrary completions of a three-heavy-cell rooted core."""
from collections import defaultdict,Counter
from pathlib import Path
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import json,sys
P=Path(__file__).resolve().parent
base=next(tuple(map(int,l.split()[1:])) for l in (P/'independent_intersecting_bank.txt').open() if l.startswith('10 '))
def sf(a,b,c):return not (((a&b)|(b&c)|(a&c))&~(a&b&c))
def submasks(t):
 while t:
  yield t;t=(t-1)&v
def solve(bskip):
 a,b,c,d=[1<<i for i in range(12,16)];R=a|b|c|d
 A=[a|t for i,t in enumerate(base) if i];B=[b|t for i,t in enumerate(base) if i!=bskip]
 C=[c|(t<<6) for i,t in enumerate(base) if i]
 F=[R,*A,*B,*C];X=A+B
 assert len(F)==28
 fixed_pairs=list(combinations(F,2))
 traces=[];uppers=[]
 for k in range(5):
  for points in combinations(range(16),k):
   t=sum(1<<j for j in points)
   if t in F or any(sf(t,x,y) for x,y in fixed_pairs):continue
   if not all((t&x) for x in X) and not all((t&x) for x in C):raise RuntimeError(t)
   cap=(55,20,6,2,1)[k]
   if k:cap=min(cap,(55,20,6,2,1)[k]-sum(t&x==t for x in F))
   if cap>0:traces.append(t);uppers.append(cap)
 rows=[];cols=[];vals=[];caps=[];desc=[]
 def add(name,arr,limit):
  term=[(i,j) for i,j in enumerate(arr) if j]
  if not term:return
  if not all(isinstance(v,int) and v>=0 for _,v in term):raise ValueError()
  if sum(uppers[i]*v for i,v in term)<=limit:return
  if limit<0:raise ValueError((name,limit))
  j=len(caps);caps.append(limit);desc.append(name)
  for i,w in term:rows.append(j);cols.append(i);vals.append(w)
 for k,cap in ((1,20),(2,6),(3,2)):
  for points in combinations(range(16),k):
   t=sum(1<<j for j in points)
   add(('subset',t),[int(t&v==t) for v in traces],cap-sum(t&x==t for x in F))
 for row in F:
  bits=[1<<j for j in range(16) if row>>j&1]
  for k,cap in ((0,20),(1,10),(2,3),(3,1)):
   for pts in combinations(bits,k):
    z=sum(pts);add(('fiber',row,z),[int(v&row==z) for v in traces],cap-sum(x&row==z for x in F))
  for omit in bits:
   def w(t):
    q=t&row
    return 2 if not q else int(q in bits and q!=omit)
   add(('three',row,omit),[w(v) for v in traces],64-sum(w(x) for x in F))
 for fixed in (X,C,A,B):
  roof=20-len(fixed)
  def hits(z):return all(z&q for q in fixed)
  # Every outside row hitting a whole intersecting cell costs a vertex of a triangle-free graph.
  if roof==2:add(('ramsey',tuple(fixed)),[int(hits(v)) for v in traces],5-sum(hits(x) for x in F if x not in fixed))
  # Group candidates by shared point or by their common missed fixed member; each group intersects.
  for j in range(16):
   label=1<<j
   add(('hits_point',tuple(fixed),label),[int(bool(v&label) and hits(v)) for v in traces],roof-sum(bool(x&label) and hits(x) for x in F if x not in fixed))
  for q in F:
   add(('hits_miss',tuple(fixed),q),[int(not(v&q) and hits(v)) for v in traces],roof-sum(not(x&q) and hits(x) for x in F if x not in fixed))
 mat=coo_matrix((vals,(rows,cols)),shape=(len(caps),len(traces))).tocsr()
 res=linprog(-np.ones(len(traces)),A_ub=mat,b_ub=caps,bounds=list(zip([0]*len(traces),uppers)),method='highs')
 if not res.success:raise RuntimeError(res.message)
 # Reprice by rounded nonnegative integral weights; individually price every uncovered column.
 scale=1000000;weight=np.maximum(0,np.rint(-res.ineqlin.marginals*scale).astype(np.int64))
 lack=np.maximum(0,scale-(mat.T@weight));cert_price=int(np.dot(caps,weight)+np.dot(uppers,lack))
 p=P/f'heavy_price_{bskip}.json'
 p.write_text(json.dumps({'skip':bskip,'fixed':F,'traces':traces,'uppers':uppers,'denominator':scale,'nonzero_constraints':[(desc[i],int(w)) for i,w in enumerate(weight) if w],'integer_cost':cert_price,'bound_including_base':len(F)+cert_price//scale})+'\n')
 print(bskip,'trace columns',len(traces),'inequalities',len(caps),'certified real extension upper',cert_price/scale,'total integral upper',len(F)+cert_price//scale,flush=True)
if __name__=='__main__':
 for i in range(10):solve(i)
