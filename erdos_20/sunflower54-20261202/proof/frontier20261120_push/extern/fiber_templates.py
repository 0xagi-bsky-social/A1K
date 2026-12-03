"""Exterior projections of each exact nonempty fibre at a known four-set."""
from itertools import permutations
from functools import lru_cache
from pathlib import Path
P=Path(__file__).resolve().parent
catalog=P.parents[1]/'frontier20261107/research/target56/low_moments/independent_models.txt'

@lru_cache(maxsize=None)
def catalogues(dim,rank):
 if rank==3:
  models=[tuple(u[1:]) for line in catalog.read_text().splitlines() if (u:=list(map(int,line.split())))[0]<=8]
 elif rank==2:models=[(3,),(3,5),(3,5,6)]
 elif rank==1:models=[(1,)]
 else:raise ValueError(rank)
 out={(0,)*(1<<dim)}
 for F in models:
  width=max(F).bit_length()
  for coords in permutations(range(width+dim),dim):
   counts=[0]*(1<<dim)
   for row in F:counts[sum(((row>>j)&1)<<i for i,j in enumerate(coords))]+=1
   out.add(tuple(counts))
 return out

def surface_tables(v,H,ts):
 all_tables=[]
 for h in H:
  sites=[j for j in range(v) if not h>>j&1]
  def mask(z):return sum(((z>>j)&1)<<i for i,j in enumerate(sites))
  for u in range(1,h):
   if u&h!=u:continue
   fixed=[0]*(1<<len(sites))
   for g in H:
    if h&g==u:fixed[mask(g)]+=1
   inds=tuple(i for i,t in enumerate(ts) if h&t==u)
   un=[mask(ts[i]) for i in inds]
   pool=catalogues(len(sites),4-u.bit_count())
   allowed=[]
   for q in pool:
    if all(x>=b for x,b in zip(q,fixed)) and all(q[i]==fixed[i] for i in range(len(q)) if i not in un):
     allowed.append(tuple(q[k]-fixed[k] for k in un))
   if not allowed:return None
   if inds:all_tables.append((inds,allowed))
 return all_tables
