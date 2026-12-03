from itertools import combinations
from pathlib import Path
from collections import Counter
import json
P=Path(__file__).resolve().parent
ws={min(tuple(w[(a+s*j)%8] for j in range(8)) for a in range(8) for s in (-1,1)) for w,d,T in json.loads((P/'wagner.json').read_text())}
def layouts():
 def go(a,k):
  if len(a)==7:yield a+[k];return
  for j in range(k+1):yield from go(a+[j],k-j)
 yield from go([],8)
def exterior(k):
 E=[0]*8;p=0
 for j,c in enumerate(k):
  for z in range(c):
   for t in range(3):E[(j+t)%8]|=1<<p
   p+=1
 return E
def cand(w,E):
 ans=[]
 for pts in combinations(range(8),4):
  h=sum(1<<p for p in pts)
  a=Counter()
  for i,u in enumerate(E):
   hit=h&u
   if not hit: break
   if hit.bit_count()==1 or u.bit_count()==2:a[hit]+=w[i]
  else:
   if all(t<=(8 if hit.bit_count()==1 else 3) for hit,t in a.items()):ans.append(h)
 return ans
if __name__=='__main__':
 from collections import Counter
 result=[];by={}
 for w in ws:
  sym=[(a,s) for a in range(8) for s in (-1,1) if tuple(w[(a+s*j)%8] for j in range(8))==w]
  for k in layouts():
   # A bag-index reflection reverses the starts of assigned length-three intervals.
   if any(tuple(k[(a+s*j+(-2 if s==-1 else 0))%8] for j in range(8))<tuple(k) for a,s in sym):continue
   E=exterior(k)
   if min(x.bit_count() for x in E)<2:continue
   H=cand(w,E);by[len(H)]=by.get(len(H),0)+1
   if len(H)>=9:result.append([w,k,E,H])
 print('unrooted weights',len(ws),'prelayout counts',sorted(by.items()),'with nine choices',len(result))
 (P/'exterior_boards.jsonl').write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in result))
