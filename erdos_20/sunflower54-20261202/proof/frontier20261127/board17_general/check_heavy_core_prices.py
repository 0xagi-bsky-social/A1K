"""Independent exact arithmetic checker for the ten three-heavy-cell exclusion prices."""
import json
from pathlib import Path
from itertools import combinations
P=Path(__file__).resolve().parent
def sites(m):return frozenset(i for i in range(16) if m&(1<<i))
def mask(s):return sum(1<<i for i in s)
def coeff(q,t):
 if q[0]=='subset':return sites(q[1])<=t
 if q[0]=='fiber':return t&sites(q[1])==sites(q[2])
 if q[0]=='hits_point':return bool(t&sites(q[2])) and all(t&sites(j) for j in q[1])
 raise ValueError(q)
def quota(q):
 if q[0]=='subset':return {1:20,2:6,3:2}[len(sites(q[1]))]
 if q[0]=='fiber':return {0:20,1:10,2:3,3:1}[len(sites(q[2]))]
 if q[0]=='hits_point':return 20-len(q[1])
 raise ValueError(q)
def verify():
 design=next(tuple(map(int,l.split()[1:])) for l in (P/'independent_intersecting_bank.txt').open() if l.startswith('10 '))
 # Transitivity of block omissions, used for the marked first and third systems.
 from itertools import permutations
 im=lambda m,p:sum(1<<p[i] for i in range(6) if m>>i&1)
 orbit={im(design[0],p) for p in permutations(range(6)) if {im(m,p) for m in design}==set(design)}
 assert orbit==set(design)
 for i in range(10):
  d=json.loads((P/f'heavy_price_{i}.json').read_text())
  expected={15<<12}|{(1<<12)|t for j,t in enumerate(design) if j!=0}|{(1<<13)|t for j,t in enumerate(design) if j!=i}|{(1<<14)|(t<<6) for j,t in enumerate(design) if j!=0}
  assert set(d['fixed'])==expected and len(expected)==28
  fixed=set(map(sites,expected));potential={}
  for k in range(5):
   for p in combinations(range(16),k):
    t=frozenset(p)
    if t in fixed or any(x&y==x&t==y&t for x,y in combinations(fixed,2)):continue
    # A single trace is also bounded by its subset degree.
    upper={0:55,1:20,2:6,3:2,4:1}[k]
    if k:upper-=sum(t<=x for x in fixed)
    if upper>0:potential[mask(t)]=upper
  assert dict(zip(d['traces'],d['uppers']))==potential
  total=0;terms=d['nonzero_constraints']
  for q,w in terms:
   assert type(w) is int and w>0
   # The intersecting group of a hit-point inequality contains the fixed collection too.
   left=fixed-({sites(z) for z in q[1]} if q[0]=='hits_point' else set())
   if q[0]=='hits_point':
    G=set(map(sites,q[1]));assert G<=fixed and all(x&y for x,y in combinations(G,2))
   quota_remaining=quota(q)-sum(coeff(q,x) for x in left)
   assert quota_remaining>=0;total+=w*quota_remaining
  uncovered=0
  for m,cap in potential.items():
   t=sites(m);covered=sum(w*coeff(q,t) for q,w in terms)
   uncovered+=cap*max(d['denominator']-covered,0)
  assert total+uncovered==d['integer_cost'] and len(fixed)+(total+uncovered)//d['denominator']==d['bound_including_base']
  print('omitted block',i,'legal traces',len(potential),'positive group prices',len(terms),'fixed plus certified extension',d['bound_including_base'],flush=True)
if __name__=='__main__':verify()
