from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
p=Path(__file__).resolve().parent
K=[list(map(int,l.split()[1:])) for l in (p.parents[1]/'frontier20261120_push/next/all_links.txt').open() if l.startswith('16 ')]
prices=defaultdict(list);mx=Counter()
for l in (p/'rooted_star_tokens.txt').open():
 z=list(map(int,l.split()[:3]));mx[z[1]]=max(mx[z[1]],z[2])
for l in (p/'seven_sorted_prices.txt').open():
 link,root,v,*z=map(int,l.split());counts=z[:5];score=z[5];n=[0]*10;n[0]=1;n[5:]=counts;prices[root].append((v,link,n,score))
for i in [11,17,20,21,23,24,31,32,33,34,35]:
 before=0;survive=0;kept=[]
 for l in (p/f'spectra_reciprocal_{i}.txt').open():
  H=list(map(int,l.split()[:10]));
  if H[0]==0:continue
  before+=1;sites=set()
  for v,link,n,score in prices[i]:
   if all(x<=y for x,y in zip(n,H)) and score+sum((y-x)*mx[7+j] for j,(x,y) in enumerate(zip(n,H)))>=12228:sites.add(v)
  for g in combinations(sorted(sites),H[0]):
   m=sum(1<<v for v in g)
   if all((m&r).bit_count()<=1 for r in K[i]):
    kept.append((H,g));survive+=1
 print(i,'entering',before,'number of physical sevens placements',survive,'histograms live',len({tuple(z[0])for z in kept}),flush=True)
 with (p/f'seven_tail_{i}.txt').open('w') as out:
  for H,g in kept:print(*H,'|',*g,file=out)
