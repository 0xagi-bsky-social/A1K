"""Signed integer prices on T-versus-ordinary pair graphs in exact-transversal rank-four families."""
from pathlib import Path
import json,numpy as np
from scipy.optimize import linprog
from collections import Counter
p=Path(__file__).resolve().parent
table=[list(map(int,l.split())) for l in (p/'h62/exact_partition.txt').open()]
ports=1+max(t for S in table for t in S[3:]);results={}
for n in (55,56):
 target=11952 if n==55 else 12480
 for peak in range(14,21):
  rows=[t for t in table if t[1]<=peak]
  # Exact codegree-graph counts on each shore agree. Every row has one color
  # label and three ordinary labels, all colors having global degree at most peak.
  A=np.zeros((len(rows),ports+2),dtype=int);w=np.zeros(len(rows),dtype=int)
  for j,(side,d,weight,*colors) in enumerate(rows):
   A[j,side]=d;w[j]=weight
   for t,v in Counter(colors).items():A[j,2+t]=(1 if side else -1)*v
  rhs=np.array([3*n,n]+[0]*ports);sol=linprog(-w,A_eq=A.T,b_eq=rhs,bounds=(0,None),method='highs',options={'threads':1});assert sol.success
  scale=100000;pi=np.rint(sol.eqlin.marginals[2:]*scale).astype('int64')
  scores=scale*w+A[:,2:]@pi
  # Independent ceilings per site-degree, followed by a two-shore integer knapsack
  caps=[{},{}]
  for (side,d,*_),v in zip(rows,scores):caps[side][d]=max(int(v),caps[side].get(d,-10**19))
  def knap(s,m):
   v=[0]+[-10**40]*m
   for k in range(1,m+1):v[k]=max(v[k-d]+z for d,z in caps[s].items() if d<=k)
   return v
  u=knap(0,3*n)[-1]+knap(1,n-peak)[-1]+caps[1][peak]
  results[n,peak]={'upper':u,'required':scale*target,'scale':scale,'pi':pi.tolist(),'caps':caps,'closed':u<scale*target}
  print(n,peak,round(u/scale,3),target,u<scale*target,flush=True)
(p/'h62/exact_partition_prices.json').write_text(json.dumps({f'{n}_{h}':r for (n,h),r in results.items()},separators=(',',':'))+'\n')
