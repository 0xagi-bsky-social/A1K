"""Check pair orbit coverage via independently enumerated partial bijections of two six-point patterns."""
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import sys
p=Path(__file__).resolve().parent
def sites(m):return tuple(j for j in range(m.bit_length()) if m>>j&1)
def image(f,index):
 return frozenset(sum(1<<index[x] for x in sites(e)) for e in f)
def maps(f,src):
 support=sorted({j for t in f for j in sites(t)});assert len(support)==6
 for q in permutations(range(6)):
  d=dict(zip(support,q))
  if image(f,d)==src:yield d
def run(a,b):
 base={int(v[0]):frozenset(map(int,v[1:])) for l in (p/'independent_intersecting_bank.txt').read_text().splitlines() for v in [l.split()] if int(v[0]) in (9,10)}
 raw={tuple(zip(left,right)) for k in range(7) for left in combinations(range(6),k) for right in permutations(range(6),k)}
 covered={};hist=Counter()
 for i,line in enumerate((p/f'pair_portfolio_{a}_{b}.txt').read_text().splitlines()):
  data=list(map(int,line.split()));k=data.index(-1);A=data[:k];B=data[k+1:]
  ma=list(maps(A,base[a]));mb=list(maps(B,base[b]));assert ma and mb
  overlap=set(ma[0])&set(mb[0]);here=set()
  for f in ma:
   for g in mb:
    v=tuple(sorted((f[x],g[x]) for x in overlap));here.add(v)
    if a==b:here.add(tuple(sorted((j,k) for k,j in v)))
  for q in here:
   assert q not in covered;covered[q]=i
  hist[len(overlap)]+=1
 assert set(covered)==raw
 print('cell sizes',a,b,'all actual partial bijections',len(raw),'disjoint orbits by #common sites',dict(sorted(hist.items())),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
