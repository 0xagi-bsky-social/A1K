from pathlib import Path
from itertools import combinations, permutations
from functools import reduce
from operator import or_
here=Path(__file__).resolve().parent
import sys
w=8 if len(sys.argv)>1 and sys.argv[1]=="ten" else 7
def masks(k):return [sum(1<<i for i in a) for a in combinations(range(w),k)]
def flower(a,b,c):return a&b==b&c==c&a
pairs=masks(2)
pair_families=[()]+[(x,) for x in pairs]+[tuple(a) for a in combinations(pairs,2) if a[0]&a[1]]+[tuple(sorted((a|b,b|c,c|a))) for a,b,c in combinations(masks(1),3)]
for l in ['0'] + Path(sys.argv[-1]).read_text().splitlines():
 n,*fs=map(int,l.split())
 if n>8 or max(fs,default=0)>=(1<<w):continue
 lookup={r:tuple(j for j in range(w) if r>>j&1) for r in pairs+fs}
 sym=[]
 for q in permutations(range(w)):
  def trans(r):return sum(1<<q[j] for j in lookup[r])
  if {trans(r) for r in fs}==set(fs):sym.append({r:trans(r) for r in pairs})
 seen=set()
 for g in pair_families:
  if n+len(g)==0 or tuple(sorted(g)) in seen:continue
  seen.update(tuple(sorted(f[r] for r in g)) for f in sym)
  h=sorted([r|(2<<w) for r in fs]+[r|(3<<w) for r in g])
  if any(flower(*a) for a in combinations(h,3)):continue
  print(len(h),*h)
