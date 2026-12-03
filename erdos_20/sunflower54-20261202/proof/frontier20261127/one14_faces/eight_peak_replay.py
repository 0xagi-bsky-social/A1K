"""Rebuild the 2K2-coordinate capacity bound at every degree for the exactly-eight-maximum sector."""
import json
from itertools import combinations
from collections import Counter
from pathlib import Path
p=Path(__file__).resolve().parent;src=p.parents[1]/'frontier20261120_push/next/all_links.txt';tab={}
for line in src.open():
 d,*a=map(int,line.split())
 if not 8<=d<=14:continue
 ss=[frozenset(i for i in range(x.bit_length()) if x>>i&1) for x in a];n=len(set().union(*ss))
 if n>17:continue
 fq=Counter(i for s in ss for i in s);qq=Counter(tuple(sorted(e)) for s in ss for e in combinations(s,2));W=6*d*d-3*sum(f*f for f in fq.values())+2*sum(f*f for f in qq.values())
 if d==14 and W>854:continue
 good=[]
 if d>=13:
  for x,q in fq.items():
   if q!=2:continue
   i,j=(t for t,y in enumerate(ss) if x in y)
   if ss[i]&ss[j]=={x}:good.append({i,j})
 for cnt in range(0,min(len(good),5)+1):
  if cnt and not any(len(set().union(*v))==2*cnt for v in combinations(good,cnt)):continue
  for l in range(1,6):
   need=l-(d==8)
   if cnt>need or need-cnt>17-n or (d==14 and cnt!=need):continue
   key=l,d,cnt;tab[key]=max(tab.get(key,0),W)
for l in (p/'eight_peak_shapes.log').read_text().splitlines():
 lev,d,*ws=map(int,l.split());assert ws==[tab.get((lev,d,k),0) for k in range(7)]
ids=json.loads((p/'h62/max14_portfolio_status.json').read_text())['8'];elim={}
for x in ids:
 ds=x['ds'];lo=ds.count(8);u=ds.count(13)
 if not lo or x['scalar']<12492:continue
 def rec(left,n):
  if n==0:return 0 if left==0 else -10**8
  return max((tab[lo,13,k]+rec(left-k,n-1) for k in range(min(lo,left)+1) if (lo,13,k) in tab),default=-10**8)
 from functools import lru_cache
 rec=lru_cache(None)(rec)
 top=8*tab.get((lo,14,lo),0)+288*lo+sum(tab.get((lo,d,0),0) for d in ds if 9<=d<=12)+rec(4*lo,u)
 if top<12492:elim[x['i']]=top
out={'rows_in_agreement':35,'high_caps_by_number_of_eights':{k:tab.get((k,14,k),0) for k in range(1,6)},'extra_exclusions':elim};(p/'h62/eight_peak_caps_verified.json').write_text(json.dumps(out)+'\n');print(out,flush=True)
