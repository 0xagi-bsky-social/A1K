"""Universal raw-link check of the disjoint three-high degree sector over all support sizes."""
import hashlib,json
from itertools import combinations,combinations_with_replacement
from collections import Counter
from pathlib import Path
p=Path(__file__).resolve().parent
source=p.parents[1]/'frontier20261120_push/next/all_links.txt'
boards={n:{d:0 for d in range(9,15)} for n in range(17,24)}
coarse={n:{d:0 for d in range(9,15)} for n in boards};witness={}
for line in source.open():
 d,*masks=map(int,line.split())
 if not 9<=d<=14:continue
 A=[frozenset(j for j in range(x.bit_length()) if x>>j&1) for x in masks]
 universe=set.union(set(),*A);span=len(universe)
 # The contribution of two rows sharing s other points to the root score is 6−3s+2 binomial(s,2).
 v=[sum((len(y&x) for x in A if x!=y)) for y in A]
 K={0:6,1:3,2:2,3:3};W=sum(K[len(x&y)] for x in A for y in A)
 if d==14:
  if max(v)>14:continue
  for n in boards:
   if span+3<=n:boards[n][14]=max(boards[n][14],W);coarse[n][14]=max(coarse[n][14],W)
  continue
 limit=2*d-14
 critical=[Y for Y,c in zip(A,v) if c==limit+1]
 if max(v)>limit+1:continue
 candidates=[]
 for n in boards:
  if span+1<=n:coarse[n][d]=max(W,coarse[n][d])
  if span+1<=n and W>boards[n][d]:candidates.append(n)
 if not candidates:continue
 # Find the largest possible number of internally placed high sites. The
 # remaining marked sites can occupy fresh coordinates up to the stated board.
 for k in range(3,-1,-1):
  possible=False
  for chosen in combinations(universe,k):
   H=frozenset(chosen)
   if all(len(Y&H)<=1 for Y in A) and all(not Y.isdisjoint(H) for Y in critical):possible=True;break
  if possible:
   for n in candidates:
    if span+1+3-k<=n:boards[n][d]=W;witness[n,d]=(tuple(masks),chosen)
   break
results={}
for n,caps in boards.items():
 allprofiles=[ds for ds in combinations_with_replacement(range(9,14),n-3) if sum(ds)==182]
 total=max((3*caps[14]+sum(caps[x] for x in ds) for ds in allprofiles),default=0)
 coarsetotal=max((3*coarse[n][14]+sum(coarse[n][x] for x in ds) for ds in allprofiles),default=0)
 results[n]={'profiles':len(allprofiles),'max_weights':caps,'coarse_weights':coarse[n],'upper':total,'coarse_upper':coarsetotal}
assert results[18]['upper']==12438
out={'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'target':12480,'boards':results}
(p/'h62/three_high_projection.json').write_text(json.dumps(out,indent=2)+'\n');print([(n,r['profiles'],r['upper'],r['coarse_upper']) for n,r in results.items()])
