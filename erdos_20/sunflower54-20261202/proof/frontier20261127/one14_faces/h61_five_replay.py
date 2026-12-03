"""Inspect all candidate 8-links by literal subsets and optimize all scalar degree histograms at size 56."""
from itertools import combinations,combinations_with_replacement
from pathlib import Path
from collections import Counter
import json,hashlib
p=Path(__file__).resolve().parent;src=p.parents[1]/'frontier20261120_push/next/all_links.txt'
raw=Counter();wc={};idx=Counter();eight=Counter();loc={}
for line in src.open():
 d,*v=map(int,line.split())
 if d<6 or d>14:continue
 j=idx[d];idx[d]+=1;T=[frozenset(i for i in range(z.bit_length()) if z>>i&1) for z in v]
 site=Counter(a for e in T for a in e);pairs=Counter(v for e in T for v in combinations(sorted(e),2))
 w=6*d*d-3*sum(x*x for x in site.values())+2*sum(x*x for x in pairs.values());wc[d]=max(wc.get(d,0),w)
 if d>8:continue
 c=[sum(len(e&t) for t in T if t!=e) for e in T];need=[x-2*d+15 for x in c]
 if max(need)>3:continue
 raw[d]+=1;board=sorted(site);small=False
 for k in range(min(len(board),7)+1):
  for t in combinations(board,k):
   H=set(t)
   if all(len(e&H)>=v for e,v in zip(T,need)):small=True;break
  if small:break
 assert not small
 if d==8:
  for k in range(8,len(board)+1):
   if any(all(len(e&h)>=v for e,v in zip(T,need)) for h in map(set,combinations(board,k))):break
  eight[k]+=1;loc[j]=k
expected={9:359,10:442,11:533,12:636,13:741,14:858}
assert all(wc[d]==v for d,v in expected.items()) and dict(raw)=={8:19} and min(eight)==8
summary={}
for h in range(1,8):
 # For 1 and 2 high points, using 9 as a minimum is a harmless relaxation.
 ds=[x for x in combinations_with_replacement(range(9,14),18-h) if sum(x)==224-14*h]
 ws={x:h*wc[14]+sum(wc[d] for d in x) for x in ds}
 summary[h]={'count':len(ds),'maximum':max(ws.values()),'survives':[list(x) for x,w in ws.items() if w>=12480]}
print('raw 6,7,8', [idx[j] for j in [6,7,8]],'cost-admissible',raw,'min high on all 19 eights',eight)
for h,k in summary.items():print(h,k)
out={'catalogue_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'max_W':wc,'tested':dict(idx),'candidate_8_ID_to_minimum_high':loc,'maximum_outside_one_by_order':summary}
(p/'h62/h61_five_verified.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
