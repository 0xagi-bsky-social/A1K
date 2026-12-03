"""Reconcile both required degree-seven physical stars on the same labeled ground set."""
from collections import Counter,defaultdict
from itertools import permutations,combinations
from pathlib import Path
p=Path(__file__).resolve().parent;six=p.parent/'sixteen';src=p.parents[1]/'frontier20261120_push/next/all_links.txt';low=[];peak=[]
for l in src.open():
 d,*k=map(int,l.split());
 if d==7:low.append(k)
 if d==16:peak.append(k)
K=sorted(peak[32]);P=1<<17
assert sorted(e^3 if e&3 in(1,2)else e for e in K)==K
fixed=[P|r for r in K];spectra=[tuple(map(int,l.split('|')[0].split()))for l in(six/'seven_tail_32.txt').open()];data=defaultdict(set);raw=Counter()
for l in (p/'word_lift16_all.live').open():
 i,L,j,u,*m=map(int,l.split());assert i in (16,17)and L&3==3 and m[u]==17
 star=tuple(sorted(sum(1<<m[z]for z in range(len(m))if e>>z&1)for e in low[j]));data[i,L].add(star);raw[i]+=1

def is_sf(a,b,c):return a&b==a&c==b&c
with (p/'two_low16_fixed.txt').open('w')as out:
 for (i,L),A in sorted(data.items()):
  ext=[j for j in range(12,17)if not(L>>j&1)];B=set();bits=sum(1<<z for z in ext)
  for Pm in permutations(ext):
   for star in A:B.add(tuple(sorted((e&~bits)|sum(1<<t for z,t in zip(ext,Pm)if e>>z&1)for e in star)))
  checks=Counter();uniq=set()
  for f in A:
   a=[1|e for e in f if not(e&P)]
   for g in B:
    b=[2|e for e in g if not(e&P)];checks['pairs']+=1
    if any(is_sf(x,y,z)for x in a for y in b for z in fixed):continue
    if any(is_sf(x,y,z)for x,y in combinations(a,2)for z in b)or any(is_sf(x,y,z)for x,y in combinations(b,2)for z in a):continue
    allrows=tuple(sorted(fixed+a+b));assert len(set(allrows))==26;checks['flower free']+=1
    if allrows not in uniq:print(i,L,*allrows,file=out);uniq.add(allrows)
  print(i,L,'seven shapes',len(A),'second shapes',len(B),'pairs',checks['pairs'],'flower free',checks['flower free'],'distinct',len(uniq),flush=True)
