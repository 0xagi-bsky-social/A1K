"""Reconstruct the degree-seven configurations and every eligible corner at a Pasch neighbor."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
p=Path(__file__).resolve().parent
source=p.parents[1]/'frontier20261120_push/next/all_links.txt'
N=Counter();shape=[];roles=set();n6=0
for l in source.open():
 d,*E=map(int,l.split());index=N[d];N[d]+=1
 if d==6:n6+=max(sum((y&z).bit_count() for z in E if z!=y) for y in E)<=1
 if d==7:
  if max(sum((y&z).bit_count() for z in E if z!=y) for y in E)>3:continue
  for pack in combinations(E,4):
   occ=Counter(b for y in pack for b in range(y.bit_length()) if y>>b&1)
   if len(occ)!=6 or set(occ.values())!={2}:continue
   if any((a&b).bit_count()!=1 for a,b in combinations(pack,2)):continue
   if any(a&b for a in pack for b in set(E)-set(pack)):continue
   shape.append((index,list(pack)));break
  else:raise AssertionError(index)
 if d==14:
  for b in range(max(E).bit_length()):
   x=1<<b;pair=[y for y in E if y&x]
   if len(pair)!=2 or pair[0]&pair[1]!=x:continue
   if any(any(z!=y and ((y^x)&z)==y^x for z in E) for y in pair):continue
   for y in pair:
    others=[1<<j for j in range(y.bit_length()) if 1<<j!=x and (y>>j)&1]
    degrees=sorted(sum(bool(z&t) for z in E) for t in others)
    roles.add((sum(not y&z for z in E),*degrees))
assert N[6]==858 and N[7]==3157 and N[14]==200 and not n6
assert [i for i,_ in shape]==[78,469,2347]
assert roles=={(6,4,4),(8,3,3),(9,2,3),(10,1,3),(10,2,2)}
result={'family_size':55,'maximum_degree':14,'minimum_degree':8,'raw_degrees':{i:N[i] for i in (6,7,14)},'degree6_candidates':n6,'seven_pasches':shape,'sorted_corner_roles':sorted(roles)}
(p/'minimum_eight.json').write_text(json.dumps(result)+'\n');print(result)
