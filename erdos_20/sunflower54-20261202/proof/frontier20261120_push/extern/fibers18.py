from pathlib import Path
from itertools import combinations,permutations
from functools import reduce
from operator import or_
def sf(a,b,c):return a&b==a&c==b&c
def all_families():
 triples=[sum(1<<i for i in a) for a in combinations(range(6),3)]
 def search(F,pool):
  if len(F)>=2:yield tuple(sorted(F))
  if len(F)==8:return
  for i,t in enumerate(pool):
   ys=[r for r in pool[i+1:] if r&t and not any(sf(r,t,h) for h in F)]
   yield from search(F+[t],ys)
 return list(search([],triples))
def maps(t,m):return sum(1<<m[i] for i in range(len(m)) if t>>i&1)
def extend(F):
 h=F[0];K=[i for i in range(9) if h>>i&1]
 rest=[i for i in range(9) if i not in K]
 allgs=all_families()
 for j in K:
  sym=[]
  # Permutations preserve site j and the ordered existing masks individually.
  for perm in permutations(range(6)):
   transform=tuple(range(9))
   P=list(transform)
   for a,b in enumerate(perm):P[rest[a]]=rest[b]
   # Other two K-sites may be swapped.
   others=[x for x in K if x!=j]
   ok=False
   for flip in (False,True):
    if flip:P[others[0]],P[others[1]]=others[::-1]
    if all(maps(t,P)==t for t in F):ok=True
   if ok:sym.append({t:maps(t,perm) for t in range(64)})
  seen=set()
  for G in allgs:
   if G in seen:continue
   seen.update(tuple(sorted(g[t] for t in G)) for g in sym)
   init=[t|512 for t in F]+[maps(t,rest)|(1<<j) for t in G]
   if any(not (x&y) for x,y in combinations(init,2)) or any(sf(*tr) for tr in combinations(init,3)):continue
   print(len(init),1<<j,h|512,*init)
for f in [(7,),(7,11),(7,25)]:extend(f)
