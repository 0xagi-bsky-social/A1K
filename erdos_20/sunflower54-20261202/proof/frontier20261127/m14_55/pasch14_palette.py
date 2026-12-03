from pathlib import Path
from collections import Counter
from itertools import combinations
p=Path(__file__).resolve().parent
counts=Counter();ids=[];j=-1
for l in (p.parents[1]/'frontier20261120_push/next/all_links.txt').open():
 d,*E=map(int,l.split())
 if d!=14:continue
 j+=1;U=[sum(not (x&y) for y in E) for x in E];A=[sum((x&y).bit_count()==2 for y in E) for x in E];W=sum(3*(d+u)-a for u,a in zip(U,A));pts=[]
 for v in range(max(E).bit_length()):
  pp=1<<v;ii=[k for k,x in enumerate(E) if pp&x]
  if len(ii)!=2 or E[ii[0]]&E[ii[1]]!=pp or any(U[i]!=6 or A[i]!=0 or any(y!=E[i] and (E[i]^pp)&y==E[i]^pp for y in E) for i in ii):continue
  pts.append(v)
 if pts:ids.append((j,W,pts));counts[W]+=1
print('number physical',len(ids),'by weight',dict(counts),'indices',ids,flush=True)
