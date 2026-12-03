"""Cross-check root triples by tabulating all possible literal third ordinary triangles."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
p=Path(__file__).resolve().parent;tag=sys.argv[1];P=p/('four_9-9-9-9-'+tag)
if len(sys.argv)>2:P=P/sys.argv[2]
board=[14]*10+list(map(int,tag.split('-')));codes={}
for l in (P/'models.txt').open():
 i,_,n,*v=map(int,l.split());ambient=[]
 for j,d in enumerate(v[:n]):ambient.append([t for t in range(14) if board[t]==d][v[:j].count(d)])
 codes[i]=[tuple(ambient[t] for t in range(n) if mask>>t&1) for mask in v[n:]]
angles=[sum(1<<v for v in tr) for tr in combinations(range(14),3)];idx={t:1<<i for i,t in enumerate(angles)}
@lru_cache(None)
def incompatible(x,y):
 mask=x&y;un=x|y
 return sum(idx[z] for z in angles if z&un==mask)
def maprows(t,m):return tuple(sorted(sum(1<<m[v] for v in q) for q in codes[t]))
def inverse(p):return tuple(p.index(x) for x in range(14))
pair=defaultdict(set);embedding=defaultdict(lambda:defaultdict(list));identity=tuple(range(14))
for l in (P/'maps.txt').open():
 a,b,*r=map(int,l.split());r=tuple(r);pair[a,b].add(r);pair[b,a].add(inverse(r))
for (a,b),maps in pair.items():
 if a>b:continue
 for v in maps:embedding[a][(b,maprows(b,v))].append(v)
nimages=nclasses=nflower=nloose=actual_map_tests=full_maps=0
zero=0
for a in sorted(codes):
 A=maprows(a,identity);imgs=[]
 for (b,B),maps in embedding[a].items():
  mask=sum(idx[z] for z in B);forbidden=0
  for y in B:
   for x in A:forbidden|=incompatible(x,y)
  imgs.append((b,B,maps,mask,forbidden))
 nimages+=len(imgs)
 for i,(b,B,fb,bi,bad) in enumerate(imgs):
  for c,C,fc,ci,_ in imgs[i:]:
   nclasses+=1
   if ci&bad:nflower+=1;continue
   nloose+=1;T=pair[b,c]
   if not T:continue
   for v in fb:
    back=inverse(v)
    for w in fc:
     actual_map_tests+=1
     if tuple(back[t] for t in w) in T:full_maps+=1
 print('anchor',a,'images',len(imgs),'cumulative candidate triples',nclasses,'literal blockers',nflower,'without literal blocker',nloose,'unquotiented relative maps tested',actual_map_tests,'flower-free compatible',full_maps,flush=True)
print('FINAL models',len(codes),'images',nimages,'anchored pairs of images',nclasses,'literal blockers',nflower,'without literal blocker',nloose,'unquotiented remaining permutation tests',actual_map_tests,'compatible flower-free',full_maps,flush=True)
assert full_maps==0
