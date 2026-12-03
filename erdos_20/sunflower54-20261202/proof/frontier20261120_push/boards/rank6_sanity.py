"""Finite local premises of the marked-six split search."""
import json
from rank_six import *
def check():
 for deg in (15,16):
  rows=[list(map(int,l.split())) for l in (HERE.parent/'stars'/f'eligible_{deg}.txt').read_text().splitlines()]
  covered=set();witness=0
  for i,f in enumerate(rows):
   for w in f:
    A=[z for z in f if not(z&w)]
    if len(A)!=8:continue
    covered.add(i);witness+=1;B=[z for z in f if z not in A]
    assert all(a&b for a,b in combinations(A,2)) and all(a&b for a,b in combinations(B,2))
    assert len({j for q in A for j in range(18) if q>>j&1})<=7
    forbidden={j for j in range(18) if sum(a>>j&1 for a in A)>1}
    assert all(not(z>>j&1) for z in B for j in forbidden)
  assert set(range(len(rows)))-covered==({24,29} if deg==15 else {8})
  print(deg,'distinct rows with eight disjoint mates',witness,'covered link types',len(covered))
check()
