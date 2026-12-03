from fiber_templates import catalogues
from functools import lru_cache
from itertools import combinations
from check_link import exceptional
from collections import Counter

@lru_cache(maxsize=None)
def lists(k):
 from itertools import permutations
 I=[a for a in catalogues(k,3) if sum(a)==8]
 E=exceptional();ex=set()
 for coords in permutations(range(10+k),k):
  v=[0]*(1<<k)
  for row in E:v[sum(((row>>j)&1)<<i for i,j in enumerate(coords))]+=1
  ex.add(tuple(v))
 return I,set(I),ex
@lru_cache(maxsize=None)
def admits(obs):
 dim=(len(obs)-1).bit_length();I,S,E=lists(dim)
 if obs in E:return True
 for a in I:
  if all(x<=y for x,y in zip(a,obs)) and tuple(y-x for x,y in zip(a,obs)) in S:return True
 return False
def check(H,ts,W,v):
 edges=H+[t for t,num in zip(ts,W) for _ in range(num)]
 for p in range(v):
  f=[u for u in edges if u>>p&1]
  if len(f)!=16:continue
  others=[j for j in range(v)if j!=p and any(u>>j&1 for u in f)]
  k=min(4,len(others))
  for coords in combinations(others,k):
   obs=[0]*(1<<k)
   for u in f:obs[sum(((u>>j)&1)<<i for i,j in enumerate(coords))]+=1
   if not admits(tuple(obs)):return False
 return True
