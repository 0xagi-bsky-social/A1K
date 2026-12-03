from pathlib import Path
from itertools import combinations
import json,sys
from functools import lru_cache
from price10 import sf,find,replay
from canonical_short import canonical
P=Path(__file__).resolve().parent

def system(v,T,k,allow_one):
 ts=[u for u in range(1,1<<v) if (1 if allow_one else 2)<=u.bit_count()<=3 and all(u&h for h in T) and not any(sf(u,h,j) for h,j in combinations(T,2))]
 c={}
 def add(A,b):
  A=tuple(sorted(A))
  if A:c[A]=min(b,c.get(A,999))
 for u in range(1,1<<v):
  r=u.bit_count()
  if r<=3:
   add([i for i,a in enumerate(ts)if a&u==u],min(20-k,[0,16,6,2][r]-sum((h&u)==u for h in T)))
 for h in T:
  for u in {a&h for a in ts}:
   add([i for i,a in enumerate(ts) if a&h==u],[20,8,3,1][u.bit_count()]-sum(g!=h and (g&h)==u for g in T))
 adj=[sum(1<<j for j,v in enumerate(ts)if j!=i and u&v)for i,u in enumerate(ts)]
 def bk(R,A,B):
  if not(A|B):
   add([i for i in range(len(ts))if R>>i&1],20-k);return
  ix=max((i for i in range(len(ts)) if (A|B)>>i&1),key=lambda i:(adj[i]&A).bit_count())
  pos=A&~adj[ix]
  while pos:
   bit=pos&-pos;i=bit.bit_length()-1
   bk(R|bit,adj[i]&A,adj[i]&B);A^=bit;B|=bit;pos^=bit
 bk(0,(1<<len(ts))-1,0)
 return ts,sorted((list(J),b) for J,b in c.items())

def run():
 target=int(sys.argv[1]);diff={20:37,19:36,18:34}[target]
 name=P/f'narrow{target}_prices.jsonl'
 prev={(v,k,tuple(h)):p for v,k,h,p in map(json.loads,name.read_text().splitlines())} if name.exists() else {}
 K=lru_cache(maxsize=None)(canonical);levels={}
 for path in sorted(P.glob(('narrow_*' if target==20 else f'h{target}_*')+'_surv.txt')):
  for l in path.read_text().splitlines():
   v,k,*h=map(int,l.split());H=K(tuple(h))
   levels.setdefault((v,k),set()).add(H)
 for (v,k),Hs in sorted(levels.items()):
  for H in sorted(Hs):
   if 'check' not in sys.argv and (v,k,H) in prev:continue
   ts,cs=system(v,H,k,k<=(5 if target==20 else 6))
   if 'check' in sys.argv:d,w,b=prev[v,k,H];assert b==replay(len(ts),cs,d,w)
   else:
    d,w=find(len(ts),cs);b=replay(len(ts),cs,d,w);prev[v,k,H]=[d,w,b]
    with name.open('a') as f:f.write(json.dumps([v,k,H,[d,w,b]],separators=(',',':'))+'\n')
  vals=[prev[v,k,H][2]/prev[v,k,H][0] for H in Hs]
  print(v,k,len(Hs),sum(x>=diff-k for x in vals),max(vals),diff-k,flush=True)
if __name__=='__main__':run()
