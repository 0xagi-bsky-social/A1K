"""Conditional role calculation; requiring every degree-14 site to lie in keep is an extra hypothesis."""
from itertools import combinations
from collections import Counter,defaultdict
from coverage import physical,coverage,HERE
from pathlib import Path
import json,re
p=Path(__file__).resolve().parent
# This fixed superset includes root 44, which has since been separately checked.
keep=set(range(35,45))|{50,52,55,56,59,64,67,68}
required,closed=coverage(56,14)
other={i for i,lo,hi,r in map(json.loads,(p/'prefix17_inferences.jsonl').open()) if not r['open'] and lo<=7 and hi>=12}
assert required-closed-other<=keep
def total(u):return sum(v.bit_count() for v in u)
low=[]
for i,f in enumerate(physical(7)):
 excess={r:sum((r&s).bit_count() for s in f if s!=r) for r in f}
 if max(excess.values())>3:continue
 found=[]
 for C in combinations(f,4):
  if any(excess[z]!=3 for z in C):continue
  if not all((z&w).bit_count()==1 for z,w in combinations(C,2)):continue
  points=Counter(j for z in C for j in range(z.bit_length()) if z>>j&1)
  if not all(d==2 for d in points.values()):continue
  if any(z&(sum(1<<j for j in points)) for z in f if z not in C):continue
  found.append(C)
 assert found;low.append(i)
print('CONDITIONAL on all degree-14 sites using the restricted index set, beyond the maximum-weight anchor census',flush=True)
print('degree-seven physical roots with maximum total overlap at most three:',low,flush=True)
assert low==[78,469,2347]
pairs=defaultdict(set)
for i in keep:
 f=physical(14)[i]
 for j in range(max(f).bit_length()):
  marked=[r for r in f if r>>j&1]
  if len(marked)!=2 or (marked[0]&marked[1])!=1<<j:continue
  counts=tuple(sorted(sum(not r&t for t in f) for r in marked));pairs[counts].add(i)
assert set(pairs)=={(5,7),(8,8)}
print('complete pairs across the two appearances at the common low point:',{r:sorted(v) for r,v in pairs.items()},flush=True)
# At equality 62, g<16 cannot attain total 62 since 3-cell total ≤30. Check all g=16..19 profiles.
checks={};
for g in range(16,20):
 for a in range(11):
  for b in range(a+1):
   c=62-2*g-a-b
   if not 0<=c<=b:continue
   key='_'.join(map(str,(a,b,c,g)))
   candidates=[p/f'{q}_global_{key}.log' for q in ['orbits','groups','pruned','biclique','mult']]
   matching=[v.name for v in candidates if v.is_file() and 'relaxed neighborhoods 0 ' in v.read_text()]
   assert matching,key;checks[key]=matching[0]
print('smaller-neighborhood equality profiles excluded by',checks,flush=True)
print('at 20 neighbors the sum must be 22, so all entries in the component are at least 6; only (8,8) then remains, giving 24 on every row',flush=True)
