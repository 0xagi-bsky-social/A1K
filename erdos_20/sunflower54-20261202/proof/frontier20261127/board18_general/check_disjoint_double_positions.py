from itertools import combinations
from pathlib import Path
from collections import Counter
p=Path(__file__).resolve().parent
dist=Counter();total=0
for line in (p/'all_links.txt').open():
 d,*f=map(int,line.split())
 if d!=15:continue
 eligible=[]
 for i in range(max(f).bit_length()):
  through=[r for r in f if r&(1<<i)]
  if len(through)==2 and through[0]&through[1]==(1<<i):eligible.append(set(through))
 cap=0
 for k in range(1,len(eligible)+1):
  if any(len(set().union(*c))==2*k for c in combinations(eligible,k)):cap=k
  else:break
 dist[cap]+=1;total+=1
print('raw fifteen-stars',total,'distribution of maximum number of disjoint two-row positions',sorted(dist.items()))
assert total==67 and max(dist)==2
