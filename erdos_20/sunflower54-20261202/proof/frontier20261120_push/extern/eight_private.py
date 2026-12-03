from itertools import combinations
from pathlib import Path
import json,sys
from functools import reduce
from operator import or_
from price10 import sf,find,replay
P=Path(__file__).resolve().parent
source=P.parents[1]/'frontier20261107/research/target56/low_moments/independent_models.txt'
K=next((int(a) for a in sys.argv[1:] if a.isdigit()),8)
models=[r[1:] for l in source.read_text().splitlines() if (r:=list(map(int,l.split())))[0]==K and max(r[1:])<128]

def instance(H):
 ts=[t for t in range(1,256) if t.bit_count()<=3 and all(t&h for h in H) and not any(sf(t,a,b) for a,b in combinations(H,2))]
 cut={}
 def add(I,b):
  if I:
   t=tuple(I);cut[t]=min(cut.get(t,100),b)
 for p in range(1,256):
  k=p.bit_count()
  if k>3:continue
  I=[i for i,t in enumerate(ts) if p&t==p]
  add(I,min(20-K,[0,16,6,2][k]-sum((h&p)==p for h in H)))
 for h in H:
  for u in sorted({t&h for t in ts}):
   I=[i for i,t in enumerate(ts) if t&h==u]
   add(I,[20,8,3,1][u.bit_count()]-sum(h!=x and h&x==u for x in H))
 # All mutually intersecting trace types form an intersecting subgroup with H.
 adj=[sum(1<<j for j,v in enumerate(ts) if j!=i and t&v) for i,t in enumerate(ts)]
 def BK(R,F,X):
  if not(F|X):
   add([i for i in range(len(ts)) if R>>i&1],20-K);return
  U=F|X;v=max((i for i in range(len(ts)) if U>>i&1),key=lambda i:(F&adj[i]).bit_count())
  cand=F&~adj[v]
  while cand:
   bit=cand&-cand;i=bit.bit_length()-1
   BK(R|bit,F&adj[i],X&adj[i]);F^=bit;X|=bit;cand^=bit
 BK(0,(1<<len(ts))-1,0)
 return ts,sorted((list(I),b) for I,b in cut.items())

if __name__=='__main__':
 old=json.loads((P/('private_'+str(K)+'_prices.json')).read_text()) if 'check' in sys.argv else None
 result=[]
 for j,h in enumerate(models):
  H=[128|t for t in h]
  ts,cs=instance(H)
  if old:d,w=old[j][:2]
  else:d,w=find(len(ts),cs)
  v=replay(len(ts),cs,d,w);result.append([d,w,v])
  print('model',h,'traces',len(ts),'constraints',len(cs),'upper O',v/d,'required',37-K)
 if old:assert result==old
 else:(P/('private_'+str(K)+'_prices.json')).write_text(json.dumps(result)+'\n')
