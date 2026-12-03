from itertools import combinations,permutations,combinations_with_replacement
from functools import lru_cache

def graph_templates():
    # Each component of a simple graph of maximum degree two is a path or cycle.
    pieces=[(n,k) for n in range(2,7) for k in ([0,1] if n>=3 else [0]) if n//2<=2]
    models={i:[] for i in range(7)}
    for l in range(3):
        for arr in combinations_with_replacement(pieces,l):
            if sum(n//2 for n,k in arr)>2:continue
            edges=[];start=0
            for n,k in arr:
                edges.extend((start+i,start+i+1) for i in range(n-1))
                if k:edges.append((start,start+n-1))
                start+=n
            degree=[sum(i in e for e in edges) for i in range(start)]
            models[len(edges)].append((degree,set(edges)))
    return models
models=graph_templates()
@lru_cache(maxsize=None)
def admits(m,degree,edges):
 for D,E in models[m]:
  if len(D)<len(degree):continue
  for v in permutations(range(len(D)),len(degree)):
   if any(D[t]!=a for t,a in zip(v,degree)):continue
   if all(tuple(sorted((v[i],v[j]))) in E if (i,j) in edges else tuple(sorted((v[i],v[j]))) not in E for i,j in combinations(range(len(v)),2)):return True
 return False

def check_surface(W,v):
 sites=[1<<i for i in range(v)]
 for p,q in combinations(sites,2):
  marks=[s for s in W if s&(p|q)==p|q]
  if not marks:continue
  use=[a for a in sites if a not in (p,q) and any(a&s for s in marks)]
  degree=tuple(sum(bool(s&a) for s in marks) for a in use)
  edges=tuple((i,j) for i,j in combinations(range(len(use)),2) if any(s&use[i] and s&use[j] for s in marks))
  if not admits(len(marks),degree,edges):return False
 return True
if __name__=='__main__':
 import json
 from pathlib import Path
 from collections import Counter
 P=Path(__file__).resolve().parent
 data=json.loads((P/'narrow8_vectors.json').read_text())
 good=[]
 for H,ts,n in data:
  W=H+[s for s,z in zip(ts,n) for _ in range(z)]
  if check_surface(W,7):good.append((H,ts,n))
 print('input',len(data),'survive exact pair models',len(good))
 (P/'narrow8_pair_vectors.json').write_text(json.dumps(good,separators=(',',':'))+'\n')
