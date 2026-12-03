"""Reconstruct every mark of every fourteen-star with actual (unhashed) pair graphs."""
from pathlib import Path
from itertools import permutations,combinations,product
from collections import Counter,defaultdict
from sweep import physical
p=Path(__file__).resolve().parent
def sites(m):return tuple(j for j in range(m.bit_length()) if m>>j&1)
def pg(link,partner,low,other,level):
 g=[set(sites(t))-{partner} for t in link if t>>partner&1];g=[frozenset(v) for v in g];assert all(len(v)==2 for v in g)
 if level==0:return len(g)
 if level==1:return (len(g),tuple(sorted(Counter(x for edge in g for x in edge).values())))
 # Construct canonical marked path/cycle components using actual edge sets and ordered marks.
 seen=set();out=[];V={j for edge in g for j in edge}|{low,other}
 adj={j:{next(iter(e-{j})) for e in g if j in e} for j in V}
 for x in V:
  if x in seen:continue
  comp={x};old=set()
  while comp!=old:old=comp.copy();comp|={k for j in old for k in adj[j]}
  seen|=comp;cyc=all(len(adj[j])==2 for j in comp);bins=[]
  for r in comp:
   if not cyc and len(adj[r])>1:continue
   for nxt in (adj[r] or {None}):
    q=[r]
    if nxt is not None:q.append(nxt)
    while len(q)<len(comp):
     opts=adj[q[-1]]-{q[-2]};assert len(opts)==1;q.append(next(iter(opts)))
    bins.append(tuple((j==low)+2*(j==other) for j in q))
  out.append((bool(cyc),min(bins)))
 return tuple(sorted(out))
links=physical(14);assert len(links)==200
for level in range(3):
 halves=set();keys=defaultdict(set)
 for i,f in enumerate(links):
  for j in range(max(f).bit_length()):
   pbit=1<<j;inc=[r for r in f if r&pbit]
   if len(inc)!=2 or inc[0]&inc[1]!=pbit:continue
   if any(any(t!=r and t&(r^pbit)==(r^pbit) for t in f) for r in inc):continue
   for r in inc:
    others=r^pbit
    if any(t!=r and t&others==others for t in f):continue
    u=sum(not(r&t) for t in f)
    for y,z in permutations(sites(others)):
     tag=(u,pg(f,y,j,z,level),pg(f,z,j,y,level));halves.add(tag);keys[tag].add(i)
 if level==0:print('all arithmetic half roles',sorted(halves),flush=True)
 feasible=Counter()
 for x,y,z in product(halves,repeat=3):
  if x[1]==y[1] and x[2]==z[1] and y[2]==z[2]:
   feasible[tuple(sorted((x[0],y[0],z[0]),reverse=True))]+=1
 aimed={k:n for k,n in feasible.items() if sum(k)==22 and k in [(10,6,6),(9,7,6),(8,8,6),(8,7,7)]}
 print('level',level,'ordered half roles',len(halves),'sum22 feasible among four target profiles',aimed,flush=True)
 if level==2:
  assert not aimed
  print('all sum22 geometrically compatible profiles before other exclusions',{k:n for k,n in feasible.items() if sum(k)==22},flush=True)
