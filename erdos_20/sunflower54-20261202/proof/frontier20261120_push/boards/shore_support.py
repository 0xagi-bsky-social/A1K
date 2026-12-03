"""Point-support intersections of the two shores for every admissible distinguished triple."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from functools import reduce
from operator import or_
D=Path(__file__).resolve().parent.parent/'stars'
for d in (15,16):
 out=Counter();positive={}
 for m,line in enumerate((D/f'eligible_{d}.txt').read_text().splitlines()):
  f=tuple(map(int,line.split()));here=set()
  for witness in f:
   A=[z for z in f if not z&witness]
   if len(A)!=8:continue
   B=[z for z in f if z not in A]
   assert len(B)==d-8 and witness in B and all(a&b for a,b in combinations(A,2)) and all(a&b for a,b in combinations(B,2))
   both=reduce(or_,A)&reduce(or_,B)
   for b in range(both.bit_length()):
    if both>>b&1:assert sum(z>>b&1 for z in A)==1
   q=both.bit_count();here.add(q);out[q]+=1
  if any(here):positive[m]=sorted(here)
 assert out==({0:168,1:17,2:5} if d==15 else {0:96,1:14,2:12})
 print(d,'witnesses by support intersection',dict(sorted(out.items())),'positive by model',positive)
