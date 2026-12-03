"""Enumerate compatible numbers of degree-labelled 2K2 marks across all small sites."""
from collections import defaultdict,Counter
from functools import lru_cache
from pathlib import Path
import json
p=Path(__file__).resolve().parent
src=json.loads((p.parent/'low4/hereditary56_15_histograms.json').read_text());allh=[tuple(v[:8])for peak,v,n in src['6940'] if not peak and not v[8]]
basis=[tuple(map(int,l.split()))for l in (p/'independent_two_marks.txt').open()]
@lru_cache(None)
def cap(d,span,k):return max((w for e,s,w,m in basis if e==d and s<=span and m>=k),default=-1000000)
d8=6940;K=[list(map(int,l.split()[1:]))for l in open(p/'all_links.txt')if l.split()[0]=='8'][d8]
w8=sum(3*(8+sum(not(r&t) for t in K))-sum((r&t).bit_count()==2 for t in K)for r in K)
@lru_cache(None)
def host(d,number,small,used):
 field={0:0}
 for _ in range(number):
  nxt={}
  for a,v in field.items():
   for k in range(small+1):
    w=cap(d,17-small+k,k)
    if w>=0 and a+k<=used:nxt[a+k]=max(nxt.get(a+k,-10**9),v+w)
  field=nxt
 return field.get(used,-10**9)
for h in range(1,11):
 words=[]
 def inv(d,n,total,q):
  if d==15:
   if not n and not total:words.append((*q,h))
   return
  for j in range(n+1):
   if j*d>total or d<=9 and j+sum(q)>5:break
   inv(d+1,n-j,total-j*d,(*q,j))
 inv(8,18-h,224-15*h,())
 selected=[];receipt=[]
 for i,kinds in json.loads((p/f'eight_inventory_h{h}.json').read_text())['stars']:
  if kinds!=[6940]:selected.append(i);continue
  q=words[i];low=q[0];choices=set(a[4:]for a in allh if all(x<=y for x,y in zip(a,q)))
  states={(0,0,0,0)};inc=[min(low,max((k for e,s,w,k in basis if e==d),default=0))*q[d-8]for d in range(12,16)]
  for rep in range(low):states={tuple(x+y for x,y in zip(a,b))for a in states for b in choices if all(x+y<=v for x,y,v in zip(a,b,inc))}
  offset=w8*low+sum(q[d-8]*cap(d,17-low,0)for d in range(9,12))
  best=max((offset+sum(host(d,q[d-8],low,a[d-12])for d in range(12,16))for a in states),default=-10**9)
  if best>=12492:selected.append(i)
  receipt.append((i,len(choices),len(states),best))
 (p/f'double_marks_h{h}.json').write_text(json.dumps(dict(remaining=selected,details=receipt))+'\n')
 print('h',h,'sole-6940 cases',len(receipt),'closed',sum(w<12492 for _,_,_,w in receipt),'full remaining',len(selected),flush=True)
