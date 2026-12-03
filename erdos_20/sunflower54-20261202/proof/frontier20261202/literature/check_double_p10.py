"""Literal controls on the base six-site system and the two-color obstruction."""
from itertools import combinations
from pathlib import Path
Z=set(range(5));edges=[{i,(i+1)%5}for i in Z];covers=[set(o)for o in combinations(Z,3)if all(set(o)&e for e in edges)]
P=[{5}|e for e in edges]+covers
assert len(covers)==5 and len({frozenset(t)for t in P})==10
assert all(a&b for a,b in combinations(P,2))
assert all(sum(set(q)<=h for h in P)==2 for q in combinations(range(6),2))
for x in range(6):
 L=[h-{x}for h in P if x in h]
 assert len(L)==5 and all(sum(y in a for a in L)==2 for y in set(range(6))-{x})
 adj=[(i,j)for i,j in combinations(range(5),2)if not L[i]&L[j]]
 assert all(sum(i in e for e in adj)==2 for i in range(5))
for m in range(3):
 C=set(range(m));cols=[set(P)for P in combinations(range(6),2)]
 for a,b in combinations(cols,2):
  ok=any((i==j and i in C)or(i!=j and i not in C and j not in C)for i in a for j in b)
  bad=m==2 and ((a==C and not b&C)or(b==C and not a&C)or(len(a&C)==len(b&C)==1 and not a&b&C and a-C==b-C))
  assert ok!=bad
print('five three-site cycle covers; ten projected triples; all 15 pairs doubled; six links and six residual disjointness graphs are 5-cycles; complete compatibility table verified for 0, 1 and 2 trace colors.')
