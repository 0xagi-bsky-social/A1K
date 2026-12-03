"""Budget of four units below the maximal link weight for the near-regular 17-site case."""
from pathlib import Path
from itertools import combinations_with_replacement,product
from collections import Counter,defaultdict
from prices import load,here
import numpy as np
p={10:1,12:1,13:12,14:3};w={10:442,12:636,13:741,14:858}
n,st,rr=load(17)
stars={(int(s[0]),w[int(s[0])]-int(s[1]),tuple(sorted(map(int,s[2:2+s[0]])))) for s in st if s[0] in p and w[int(s[0])]-int(s[1])<=4}
rows={tuple(sorted(map(int,r[1:5]))) for r in rr if r[0]==2 and all(pop<=p.get(i+9,0) for i,pop in enumerate(r[5:]))}
print('near-maximal stars before propagation',sorted(Counter((g,l) for g,l,t in stars).items()),flush=True)
while True:
 a={t for _,_,ts in stars for t in ts};rs={r for r in rows if set(r)<=a};tt={t for r in rs for t in r}
 weights={d:min((l for g,l,s in stars if g==d),default=100) for d in p}
 shared=sum(p[d]*x for d,x in weights.items());ss={s for s in stars if set(s[2])<=tt and shared-weights[s[0]]+s[1]<=4}
 if len(ss)==len(stars) and len(rs)==len(rows):break
 stars,rows=ss,rs
print('retained',sorted(Counter((g,l)for g,l,t in stars).items()),'row types',len(rows),flush=True)
for d in p:print('grade',d,'loss spectra',sorted({l for g,l,s in stars if g==d}))
print('required star-loss totals',sum(p[g]*w[g] for g in p)-12540,flush=True)
# With so few exceptional links an integer token obstruction can be cheaper than optimizing dual prices.
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix
stars=sorted(stars);rows=sorted(rows);tok=sorted({t for r in rows for t in r});N=len(stars)+len(rows)
A=[];b=[]
def constraint(t,v):A.append(t);b.append(v)
for i in p:constraint([int(g==i)for g,l,s in stars]+[0]*len(rows),p[i])
constraint([l for g,l,s in stars]+[0]*len(rows),4);constraint([0]*len(stars)+[1]*len(rows),55)
for t in tok:constraint([s.count(t)for g,l,s in stars]+[-r.count(t)for r in rows],0)
a=csr_matrix(np.array(A,dtype=float));b=np.array(b)
rel=linprog(np.zeros(N),A_eq=a,b_eq=b,bounds=(0,None),options={'threads':1});print('LP status',rel.status,rel.message,flush=True)
if rel.status==2:
 # Find signed separating coefficients and check every generated column by integer arithmetic.
 y=linprog(b,A_ub=-a.T,b_ub=np.zeros(N),bounds=[(-1,1)]*len(b),options={'threads':1})
 scale=1000000;price=np.rint(y.x*scale).astype(np.int64);coef=np.asarray(A,dtype=np.int64).T@price
 groups=[[j for j,(g,l,s) in enumerate(stars) if g==d] for d in p]+[list(range(len(stars),N))]
 bound=sum(cnt*int(coef[ids].min()) for cnt,ids in zip([*p.values(),55],groups) if ids)
 target=int(b@price);print('rounded target',target,'minimum group total',bound,flush=True)
 if bound>target:
  import json
  (here/'regular18_price.json').write_text(json.dumps(dict(prices=price.tolist(),tokens=tok,target=target,lower=bound))+'\n')
else:
 r=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(np.zeros(N),np.full(N,55)),constraints=LinearConstraint(a,b,b),options={'time_limit':30})
 print('integer diagnostic',r.status,r.message,flush=True)
