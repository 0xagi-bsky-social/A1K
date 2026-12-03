"""Independent literal row join and integer upper bounds on a raw rebuilt point catalogue."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product
import sys,json,hashlib
p=Path(__file__).resolve().parent;data=p/'h62'
def load(path):
 return [tuple(map(int,l.split())) for l in path.open()]
def canonical():
 tk=[{tuple(v):ID for ID,*v in load(data/f'exact_{s}.txt')} for s in 'OT']
 remap=[{ID:tk[i][tuple(v)] for ID,*v in load(data/f'exact_{s}_rebuilt.txt')} for i,s in enumerate('OT')]
 def table(f,trans=None):
  r=set()
  for side,d,w,k,*q in load(data/f):
   tags=q[k:]
   if trans:tags=sorted(trans[side][t] for t in tags)
   r.add((side,d,w,tuple(q[:k]),tuple(tags)))
  return r
 A=table('exact_ports_rebuilt.txt',remap);assert A==table('exact_ports.txt')
 O={ID:key for key,ID in tk[0].items()};T={ID:key for key,ID in tk[1].items()};return A,O,T
def join(O,T,n,cap):
 B=defaultdict(list)
 for idx,(beta,g) in O.items():B[g].append((beta,idx))
 rows=set()
 # Fix two ordinary ports and the actual disjoint count. The last necessary
 # score is then determined, and exact marked graph plus score identifies its port.
 third={(b,g):t for t,(b,g) in O.items()}
 for tt,(b,g0,g1,g2) in T.items():
  for (bx,x),(by,y) in product(B[g0],B[g1]):
   u=b+bx+by
   for g in range(cap+1):
    z=third.get((6*(n+1-g)-u,g2))
    if z is not None:rows.add((tt,*sorted((x,y,z))))
 return rows
def refine(A,R,h):
 A={a for a in A if a[1]<=h}
 while True:
  L=(len(A),len(R));O=set();T=set()
  for s,d,w,c,ts in A:(T if s else O).update(ts)
  R={r for r in R if r[0] in T and all(t in O for t in r[1:])}
  goodO={t for r in R for t in r[1:]};goodT={r[0] for r in R}
  A={a for a in A if all(t in (goodT if a[0] else goodO) for t in a[4])}
  if L==(len(A),len(R)):return A,R
def bydegree(c,m):
 v={0:0}
 for d,w in sorted(c.items()):
  a=dict(v)
  for k,u in v.items():
   for j in range(1,(m-k)//d+1):
    z=k+j*d;a[z]=max(a.get(z,-10**80),u+w*j)
  v=a
 return v.get(m,-10**80)
def run(n,cap):
 A,O,T=canonical();R=join(O,T,n,cap);out={}
 print('unrestricted bank',n,len(A),len(R),flush=True)
 for h in range(1,21):
  SS,RR=refine(A,R,h);q=p/f'exact_rows/{n}_{h}_{cap}.json'
  if not SS or all(not s or d!=h for s,d,w,c,ts in SS):out[h]={'complete':True,'absent':True};continue
  if not q.exists():out[h]={'complete':False,'raw_stars':len(SS),'rows':len(RR)};continue
  z=json.loads(q.read_text());assert len(SS)==z['stars'] and len(RR)==z['rows']
  pi={(s,t):v for s,t,v in z['prices']};base=z['graph'];scale=z['scale'];tops=[{},{}]
  for s,d,w,c,tags in SS:
   wgt=scale*w+(2*s-1)*sum(base[g] for g in c)+sum(pi[s,t] for t in tags);tops[s][d]=max(tops[s].get(d,-10**80),wgt)
  least=min(pi[1,r[0]]+sum(pi[0,z] for z in r[1:]) for r in RR)
  up=bydegree(tops[0],3*n)+tops[1][h]+bydegree(tops[1],n-h)-n*least;require=scale*(6*n*(n+1)-12*(n*cap//2))
  assert least==z['lo'] and up==z['upper'] and require==z['required'] and (up<require)==z['closed']
  out[h]={'complete':True,'absent':False,'stars':len(SS),'rows':len(RR),'upper':up,'required':require,'closed':up<require,'T_degrees':sorted(tops[1])}
  print(n,h,len(SS),len(RR),up,require,flush=True)
 (data/f'exact_rows_{n}_{cap}_verified.json').write_text(json.dumps({'physical':len(A),'rows':len(R),'peaks':out},indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
