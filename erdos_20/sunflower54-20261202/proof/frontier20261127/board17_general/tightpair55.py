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
def solve(bskip,A0,B0):
 board=max([*A0,*B0]).bit_length()+4
 a,b,c,d=[1<<i for i in range(board-4,board)]
 R=a|b|c|d; A=[a|t for t in A0]; B=[b|t for t in B0];F=[R,*A,*B]
 C=[];X=A
 masks={frozenset(B)}
 for x in A:
  hits={y for y in B if y&x};masks|={frozenset(v&hits) for v in masks}
 for ys in masks:
  witness=[R,*ys,*[x for x in A if all(x&y for y in ys)]]
  if len(witness)>20:
   (P/f'pair_prices55max17/{len(A)}_{len(B)}_{bskip}.json').write_text(json.dumps({'fixed':F,'fixed_intersecting_clique':witness,'bound_including_base':0})+'\n')
   print(len(A),len(B),bskip,'already has',len(witness),'mutually intersecting fixed rows',flush=True)
   return
 fixed_pairs=list(combinations(F,2))
 traces=[];uppers=[]
 for k in range(5):
  for points in combinations(range(board),k):
   t=sum(1<<j for j in points)
   if t in F or any(sf(t,x,y) for x,y in fixed_pairs):continue
   cap=(55,17,6,2,1)[k]
   if k:cap=min(cap,(55,17,6,2,1)[k]-sum(t&x==t for x in F))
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
 for k,cap in ((1,17),(2,6),(3,2)):
  for points in combinations(range(board),k):
   t=sum(1<<j for j in points)
   add(('subset',t),[int(t&v==t) for v in traces],cap-sum(t&x==t for x in F))
 for k in (2,):
  for pts in combinations(range(board),k):
   key=sum(1<<j for j in pts);w=lambda t:(t&key).bit_count()
   add(('site_budget',key),[w(t) for t in traces],15*k+2-sum(w(t) for t in F))
 for row in F:
  bits=[1<<j for j in range(board) if row>>j&1]
  for k,cap in ((0,20),(1,10),(2,3),(3,1)):
   for pts in combinations(bits,k):
    z=sum(pts);add(('fiber',row,z),[int(v&row==z) for v in traces],cap-sum(x&row==z for x in F))
  for j in range(board):
   label=1<<j
   cost=lambda t: (7+2*int(bool(t&label))) if not (t&row) else 0
   add(('shore',row,label),[cost(t) for t in traces],162-sum(cost(x) for x in F))
  for omit in bits:
   def w(t):
    q=t&row
    return 2 if not q else int(q in bits and q!=omit)
   add(('three',row,omit),[w(v) for v in traces],62-sum(w(x) for x in F))
 cliques={tuple(A),tuple(B)}; common={frozenset(B)}
 for x in A:
  hits={u for u in B if u&x};common|={frozenset(q&hits) for q in common}
 for q in common:
  left={x for x in A if all(x&y for y in q)}
  right={y for y in B if all(y&x for x in left)};g=tuple(sorted((*left,*right)))
  cliques.add(g);cliques.add(tuple(sorted((R,*g))))
 for fixed in sorted(cliques):
  assert all(x&y for x,y in combinations(fixed,2))
  roof=20-len(fixed)
  def hits(z):return all(z&q for q in fixed)
  # Every outside row hitting a whole intersecting cell costs a vertex of a triangle-free graph.
  if roof<0:
   print('closed fixed clique',bskip,len(fixed),flush=True);return
  if roof<=5:
   budget=[0,2,5,8,13,19][roof];add(('ramsey',tuple(fixed)),[int(hits(v)) for v in traces],budget-sum(hits(x) for x in F if x not in fixed))
  # Group candidates by shared point or by their common missed fixed member; each group intersects.
  for j in range(board):
   label=1<<j
   add(('hits_point',tuple(fixed),label),[int(bool(v&label) and hits(v)) for v in traces],roof-sum(bool(x&label) and hits(x) for x in F if x not in fixed))
  for q in F:
   add(('hits_miss',tuple(fixed),q),[int(not(v&q) and hits(v)) for v in traces],roof-sum(not(x&q) and hits(x) for x in F if x not in fixed))
 from guaranteed_intersections import generator
 findcuts=generator(F,traces);priorcuts=set()
 for it in range(120):
  mat=coo_matrix((vals,(rows,cols)),shape=(len(caps),len(traces))).tocsr()
  res=linprog(-np.ones(len(traces)),A_ub=mat,b_ub=caps,bounds=list(zip([0]*len(traces),uppers)),method='highs',options={'threads':1})
  if not res.success:raise RuntimeError(res.message)
  if len(F)-res.fun<54.99 or it==119:break
  before=len(caps)
  degree=[sum(bool(t>>j&1) for t in F)+sum(x for x,t in zip(res.x,traces) if t>>j&1) for j in range(board)]
  S=sum(1<<j for j,v in enumerate(degree) if v>15+1e-7)
  if S and sum(degree[j]-15 for j in range(board) if S>>j&1)>2+1e-6:
   w=lambda t:(t&S).bit_count();add(('site_budget',S),[w(t) for t in traces],15*S.bit_count()+2-sum(w(t) for t in F))
  for base,extended in findcuts(res.x,20261127+it):
   tag=tuple(base),tuple(extended)
   if tag in priorcuts:continue
   priorcuts.add(tag); ext=set(extended)
   add(('clique',base,extended),[int(t in ext) for t in traces],20-len(base))
  if len(caps)==before:break
 # Reprice by rounded nonnegative integral weights; individually price every uncovered column.
 scale=1000000;weight=np.maximum(0,np.rint(-res.ineqlin.marginals*scale).astype(np.int64))
 lack=np.maximum(0,scale-(mat.T@weight));cert_price=int(np.dot(caps,weight)+np.dot(uppers,lack))
 p=P/f'pair_prices55max17/{len(A)}_{len(B)}_{bskip}.json'
 p.write_text(json.dumps({'target':55,'point_bound':17,'three_bound':62,'skip':bskip,'fixed':F,'traces':traces,'uppers':uppers,'denominator':scale,'nonzero_constraints':[(desc[i],int(w)) for i,w in enumerate(weight) if w],'integer_cost':cert_price,'bound_including_base':len(F)+cert_price//scale})+'\n')
 print(len(A),len(B),bskip,'trace columns',len(traces),'inequalities',len(caps),'cuts',len(priorcuts),'certified real extension upper',cert_price/scale,'total integral upper',len(F)+cert_price//scale,flush=True)
if __name__=='__main__':
 f=P/f'pair_portfolio_{sys.argv[1]}_{sys.argv[2]}.txt'
 (P/'pair_prices55max17').mkdir(exist_ok=True)
 for i,l in enumerate(f.read_text().splitlines()):
  r=list(map(int,l.split()));k=r.index(-1)
  old=P/f'pair_prices/{k}_{len(r)-k-1}_{i}.json'
  if old.exists() and json.loads(old.read_text())['bound_including_base']>=55 and not (P/f'pair_prices55max17/{k}_{len(r)-k-1}_{i}.json').exists():solve(i,r[:k],r[k+1:])
