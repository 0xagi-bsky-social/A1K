"""Brute-force the two possible middle sites in each of the five eight-point cards."""
from pathlib import Path
from itertools import product
base=Path(__file__).resolve().parent
domain=set()
for l in (base/'ordered_all_three_degrees.txt').open():
 code,loss=map(int,l.split())
 if code//512==8:domain.add((code%512,loss))
links=[list(map(int,l.split()[1:]))for l in (base/'all_links.txt').open() if l.split()[0]=='8']
for j in (12,13):
 print('constraint: ten fifteens, at most one eleven and one',j,'in the eight-star')
 for idx in (563,587,1294,1602,6940):
  f=links[idx];span=max(f).bit_length();words=[]
  for r in f:
   pos=[v for v in range(span) if r>>v&1];code=0
   for v in pos:
    common=[r&u for u in f if u!=r]
    x=common.count(1<<v)+4*common.count(r^(1<<v));code=8*code+x
   words.append((pos,code))
  tried=success=0
  for a,b in product(range(-1,span),repeat=2):
   if a>=0 and a==b:continue
   ds=[11 if i==a else j if i==b else 15 for i in range(span)]
   if ds.count(15)>10:continue
   tried+=1
   if all((c,sum(9**(2-i)*(15-ds[x])for i,x in enumerate(p)))in domain for p,c in words):success+=1
  print('root',idx,'positions',span,'color choices',tried,'valid',success)
  assert not success
