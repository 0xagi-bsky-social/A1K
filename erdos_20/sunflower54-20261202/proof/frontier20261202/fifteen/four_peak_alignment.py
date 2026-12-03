"""Match the full corner requirements at every paired edge of the four-peak graph at once."""
from itertools import permutations, product
from pathlib import Path
from collections import Counter
from functools import cache
p=Path(__file__).resolve().parent
exec((p/'four_peaks_if_one.py').read_text().split('marked=[(i,y)')[0])
def solve(n):
 edges=[(a,b)for a in range(4)for b in range(a+1,4)if n==6 or (a,b)!=(2,3)]
 V=set(range(4));opts=[]
 for at in range(4):
  other=sorted(v for v in V-{at}if tuple(sorted((v,at)))in edges)
  choices={}
  for i,k in enumerate(K):
   low=[z for z in range(max(k).bit_length())if sum(bool(r>>z&1)for r in k)==1]
   for a in permutations(low,len(other)):
    rows=tuple(next(r for r in k if r>>j&1)for j in a)
    if len(set(rows))!=len(rows):continue
    sig=tuple((slices(k,z)[0],slices(k,z)[1])for z in a)
    dist=tuple(tuple(j for j in range(r.bit_length())if j!=z and r>>j&1) for r,z in zip(rows,a))
    # Canonicalize unnamed satellite identifications in the current vertex's projected rows.
    rename={u:g for g,u in enumerate(dict.fromkeys(t for ds in dist for t in ds))}
    canon=tuple(tuple(rename[t]for t in ds) for ds in dist)
    key=(sig,canon);choices.setdefault(key,(i,a))
  opts.append([(dict(zip(other,sig)),dict(zip(other,tr)),ia)for (sig,tr),ia in choices.items()])
 print('edges',n,'projected vertex domain',list(map(len,opts)),flush=True)
 def agree(a,b,x,y):
  return any((p,q) in valid for p in a[x] for q in b[y])
 def ac(dom):
  while True:
   changed=False
   for a,b in edges:
    for u,v in ((a,b),(b,a)):
     ok={t for s,_,_ in dom[v]for t in s[u]}; pool=[r for r in dom[u]if any((s,q)in valid for s in r[0][v]for q in ok)]
     if not pool:return None
     changed|=len(pool)!=len(dom[u]);dom[u]=pool
   if not changed:return dom
 dom=ac(opts)
 if dom is None:print('empty by arc consistency',flush=True);return
 print('after arc consistency',list(map(len,dom)),flush=True)
 nodes=0
 def go(placed):
  nonlocal nodes
  nodes+=1
  if len(placed)==4:
   # Unify the satellite names of all double-peak edges and check local injectivity.
   for orientations in product(range(2),repeat=len(edges)):
    parent=list(range(24))
    def root(a):
     while a!=parent[a]:a=parent[a]
     return a
    ok=True
    for (a,b),o in zip(edges,orientations):
     if (placed[a][0][b][0],placed[b][0][a][o])not in valid:ok=False;break
     for j in range(2):parent[root(6*a+placed[a][1][b][j])]=root(6*b+placed[b][1][a][j^o])
    if ok and all(len({root(j+6*a)for j in range(6)})==6 for a in range(4)):return placed,orientations
   return None
  u=len(placed)
  for r in dom[u]:
   if any(not agree(r[0],t[0],v,u)for v,t in enumerate(placed)if (v,u)in edges):continue
   g=go(placed+[r])
   if g:return g
  return None
 x=go([]);print('full marked alignment locally possible',bool(x),'search nodes',nodes,'witness',([r[2]for r in x[0]],x[1])if x else None,flush=True)
for n in (5,6):solve(n)
