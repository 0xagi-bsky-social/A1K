"""Three labelled transversal centers: match every complete cross-pair graph to its own color."""
import sys,itertools,json
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
p=Path(__file__).resolve().parent;rows=[list(map(int,l.split())) for l in (p/'h62/exact_partition.txt').open()]
T=defaultdict(dict);O={}
for side,d,w,*gs in rows:
 if side:T[d][tuple(gs)]=max(T[d].get(tuple(gs),0),w)
 elif len(gs)<=3:
  for pattern in set(itertools.permutations(gs+[-1]*(3-len(gs)))):O[pattern]=max(w,O.get(pattern,0))
def run(ds):
 n=sum(ds);goal=6*n*(n-19);dest=p/'h62'/('tricolor_'+'_'.join(map(str,ds))+'.jsonl');fresh=dest.open('w');stats=Counter();best=-10**20;bestroot=None;seen=set()
 for row in itertools.product(*(sorted(T[d].items()) for d in ds)):
  if any(ds[i]==ds[i+1] and row[i]>row[i+1] for i in range(2)):continue
  roots=tuple(v[0] for v in row);rootW=sum(v[1] for v in row);groups=[Counter(v) for v in roots];labels=[(i,g) for i,v in enumerate(groups) for g in sorted(v)];num={q:i for i,q in enumerate(labels)}
  valid=[(q,w) for q,w in O.items() if all(g==-1 or g in groups[i] for i,g in enumerate(q))]
  A=np.zeros((len(valid),len(num)),dtype=int);Y=np.array([groups[i][g] for i,g in labels])
  for j,(q,w) in enumerate(valid):
   for i,g in enumerate(q):
    if g>=0:A[j,num[i,g]]=1
  W=np.array([w for q,w in valid]);res=linprog(-W,A_eq=A.T,b_eq=Y,bounds=(0,None),method='highs',options={'threads':1})
  if res.success:scale=100000;pr=-res.eqlin.marginals
  else:
   assert res.status==2;sol=linprog(Y,A_ub=-A,b_ub=np.zeros(len(A)),bounds=(-1,1),method='highs',options={'threads':1});assert sol.success and sol.fun<0;scale=0;pr=sol.x
  pi=np.rint((scale or 1000000)*pr).astype('int64');diff=max(0,int(np.max(scale*W-A@pi)));bound=scale*rootW+int(Y@pi)+int(sum(Y))*diff
  closed=bound<scale*goal;stats[closed]+=1
  if not closed and bound/(scale or 1)>best:best=bound/(scale or 1);bestroot=roots
  print(json.dumps({'roots':roots,'w':rootW,'price':pi.tolist(),'scale':scale,'excess':diff,'upper':bound,'required':scale*goal,'closed':closed},separators=(',',':')),file=fresh)
 fresh.close();print(ds,'closed',dict(stats),'peak open',best,'root',bestroot,flush=True)
if __name__=='__main__':
 for profile in sys.argv[1:]:run(tuple(map(int,profile.split(','))))
