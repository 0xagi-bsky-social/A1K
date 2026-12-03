"""Validate all two-color matching domains for systems using six or seven sites."""
from collections import Counter,defaultdict
from pathlib import Path
from itertools import product,permutations,combinations
from functools import lru_cache
import sys
p=Path(__file__).resolve().parent
def sites(x):return tuple(j for j in range(x.bit_length()) if x>>j&1)
@lru_cache(maxsize=None)
def isos(rows,template):
 actual=[[j for j in sites(r)] for r in rows];d=Counter(x for r in actual for x in r);ref=Counter(j for r in template for j in sites(r))
 if sorted(d.values())!=sorted(ref.values()):return []
 parts=sorted(set(d.values()));domains=[[x for x in sorted(d) if d[x]==g] for g in parts];ranges=[[x for x in ref if ref[x]==g] for g in parts]
 dom=sum(domains,[]);target=set(template);out=[]
 for choice in product(*(permutations(q) for q in ranges)):
  images=sum((list(q) for q in choice),[]);f=dict(zip(dom,images))
  if all(sum(1<<f[j] for j in r) in target for r in actual):out.append(f)
 return out
def run(a,b):
 bank=defaultdict(list)
 for ln in (p/'independent_intersecting_bank.txt').read_text().splitlines():
  d,*f=map(int,ln.split());bank[d].append(tuple(f))
 cover=defaultdict(set);orbits=Counter();by_overlap=Counter()
 for i,l in enumerate((p/f'pair_portfolio_{a}_{b}.txt').read_text().splitlines()):
  rs=list(map(int,l.split()));k=rs.index(-1);A=tuple(sorted(rs[:k]));B=tuple(sorted(rs[k+1:]))
  al=[(u,isos(A,q)) for u,q in enumerate(bank[a]) if isos(A,q)];bl=[(v,isos(B,q)) for v,q in enumerate(bank[b]) if isos(B,q)]
  assert len(al)==len(bl)==1;(u,ma),(v,mb)=al[0],bl[0];pair=(u,v);same=a==b
  joint=set(ma[0])&set(mb[0]);here=set()
  for f in ma:
   for g in mb:
    q=tuple(sorted((f[j],g[j]) for j in joint))
    if same and u>v:q=tuple(sorted((y,x) for x,y in q))
    here.add(q)
    if same and u==v:here.add(tuple(sorted((y,x) for x,y in q)))
  if same:pair=tuple(sorted(pair))
  assert not here&cover[pair];cover[pair]|=here;orbits[pair]+=1;by_overlap[len(joint)]+=1
 for u,A in enumerate(bank[a]):
  for v,B in enumerate(bank[b]):
   if a==b and u>v:continue
   m=max(A).bit_length();n=max(B).bit_length()
   expected={tuple(zip(i,j)) for k in range(min(m,n)+1) for i in combinations(range(m),k) for j in permutations(range(n),k)}
   assert expected==cover[u,v],(u,v,len(expected),len(cover[u,v]))
 print('cell sizes',a,b,'coverage by physical type',[(i,orbits[i],len(cover[i])) for i in sorted(orbits)],'orbits by support overlap',sorted(by_overlap.items()),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
