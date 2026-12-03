"""Rebuild unordered rooted systems and two-occurrence rows from literal triples, using coarser pair fields."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from pathlib import Path
import json,sys
from functools import lru_cache
h=int(sys.argv[1]);symbols={}
def sym(x):return symbols.setdefault(x,len(symbols))
p=Path(__file__).resolve().parent;src=p.parents[1]/'frontier20261120_push/next/all_links.txt'
roles=defaultdict(set);mates=set();low={};idx=Counter();marks=[]
def quartet(K,idx,order):
 e=K[idx];out=[]
 for a in order:
  o=[t for t in order if t!=a]
  edges=[z-{a} for z in K if a in z];freq=Counter(i for q in edges for i in q)
  adj=defaultdict(set)
  for e in edges:
   u,v=sorted(e);adj[u].add(v);adj[v].add(u)
  x,y=o;seen={x,y};queue=[x,y]
  for t in queue:
   for n in adj[t]-seen:seen.add(n);queue.append(n)
  if all(freq[t]==2 for t in seen):component=(1,len(seen),0)
  else:
   def outside(t,prev):
    k=0
    while adj[t]-{prev}:prev,t=t,next(iter(adj[t]-{prev}));k+=1
    return k
   component=(0,outside(x,y),outside(y,x))
  rest=set(freq)-seen;ext=[]
  while rest:
   todo=[min(rest)];blob=set(todo)
   for t in todo:
    for n in adj[t]-blob:blob.add(n);todo.append(n)
   rest-=blob;ext.append((int(all(freq[t]==2 for t in blob)),len(blob)))
  out.append((component,tuple(sorted(ext))))
 return tuple(sym(x) for x in out)
raw={};lo={};point_opts=defaultdict(set);joint=set()
for line in src.open():
 dt,*E=map(int,line.split());jj=idx[dt];idx[dt]+=1
 if dt!=8 and dt<11 or dt>14:continue
 K=[{a for a in range(e.bit_length()) if e>>a&1} for e in E];pts=sorted(set().union(*K))
 if len(pts)>17:continue
 if dt==8:
  cost=[sum(len(y&z) for z in K if y!=z) for y in K]
  if max(cost)>5:continue
  if any(len(S0:=set().union(*qq))==6 and all(len(a&b)==1 for a,b in combinations(qq,2)) and all(not y&S0 for y in K if y not in qq) for qq in combinations(K,4)):continue
  ms=[]
  for k in range(h+1):
   for co in combinations(pts,k):
    H=set(co);res=[2+len(Y&H)-v for Y,v in zip(K,cost)]
    if min(res)>=0:ms.append(co)
  if not ms:continue
  raw[jj]=(K,cost,ms);lo[jj]=[]
 words=defaultdict(list)
 for i,e in enumerate(K):
  u=sum(y.isdisjoint(e) for y in K)
  b=6*dt-3*sum(sum(v in y for y in K) for v in e)+2*sum(sum(set(o)<=y for y in K) for o in combinations(e,2))
  if dt==8:lo[jj].append((b,u,quartet(K,i,sorted(e))));continue
  for a,x,y in permutations(sorted(e)):
   t=sum(z!={a,x,y} and {x,y}<=z for z in K)
   ca,cx,cy=quartet(K,i,[a,x,y]);point_opts[dt,ca].add((cx,cy,b,u,t));words[a].append((i,(ca,cx,cy,b,u,t)))
 if dt!=8:
  for ions in words.values():
   for (i,v),(j,w) in combinations(ions,2):
    if i!=j:joint.add((dt,len(ions)//2,min(v,w),max(v,w)))
rules=[tuple(map(int,l.split()[:4])) for l in (p.parent/'structure/opposite_pair_cases.txt').open()]
@lru_cache(None)
def row(b0,u0,colors,ds,margin):
 s0,s1,s2=[point_opts[d,c] for d,c in zip(ds,colors)]
 # Join second and third donor first. Obtain the remaining weight and singleton count from the exact row identities.
 ans=[]
 for u,v,b1,ua,t1 in s1:
  if t1>margin:continue
  for x,y,b2,ub,t2 in s2:
   if y!=v or t2!=t1:continue
   for g in range(20,-1,-1):
    uc=60-margin+t1-2*g-ua-ub
    b3=6*(56-g)-b0-b1-b2
    if (u,x,b3,uc,t1) not in s0:continue
    cells=sorted([u0,ua,ub,uc],reverse=True)
    if cells[1]>=8 or cells[0]>=10 and cells[1]>=7 or sum(cells[:3])+2*g>(60 if g==20 else 59):continue
    if any(g==gg and cells[0]>=a and cells[1]>=b and cells[2]>=c for a,b,c,gg in rules):continue
    ans.append(((colors[0],u,x,b3,uc,t1),(colors[1],u,v,b1,ua,t1),(colors[2],x,v,b2,ub,t2)))
 return tuple(ans)
def compatible(K,vec,choices):
 incidences={a:[(i,sorted(e).index(a)) for i,e in enumerate(K) if a in e] for a in set().union(*K)}
 pairs={(i,j):[(a,k,l) for a,v in incidences.items() for ii,k in v for jj,l in v if ii==i and jj==j] for i in range(8) for j in range(8) if i!=j}
 def possible(i,a,j,b):
  return all((vec[t],len(incidences[t]),min(a[u],b[v]),max(a[u],b[v])) in joint for t,u,v in pairs[i,j])
 def visit(live):
  if not live:return True
  if any(not vals for vals in live.values()):return False
  i=min(live,key=lambda j:len(live[j]))
  for a in live[i]:
   more={j:([b for b in vs if possible(i,a,j,b)] if pairs[i,j] else vs) for j,vs in live.items() if i!=j}
   if visit(more):return True
  return False
 return visit({i:q for i,q in enumerate(choices)})
stats=[];start=0;tot=0;marked=0;row_live=0;whole_live=0
for jj,(K,cost,ms) in raw.items():
 n=len(set().union(*K));poss=[]
 for co in ms:
  marked+=1;H=set(co);r=[2+len(e&H)-c for e,c in zip(K,cost)]
  grades=[([14] if a in H else list(range(max(11,13-min(v for e,v in zip(K,r) if a in e)),14))) for a in range(n)]
  for vector in product(*grades):
   possible=any(8+sum(vector)+8*(b-n-1)+6*o<=220<=8+sum(vector)+13*(b-n-1)+o for b in (17,18) for o in range(b-n))
   if not possible:continue
   tot+=1;rr=[]
   for i,Y in enumerate(K):
    m=2*8+sum(vector[a] for a in Y)-53-cost[i];b,u,cols=lo[jj][i]
    rr.append(() if m<0 else row(b,u,cols,tuple(vector[a] for a in sorted(Y)),m))
   if all(rr):
    row_live+=1
    if jj!=6940 and compatible(K,vector,rr):poss.append((co,vector,list(map(len,rr))));whole_live+=1
 stats.append((jj,poss))
print('h',h,'physical shape marks',marked,'colored marks',tot,'rowwise',row_live,'non6940 paired',whole_live,[(j,len(v)) for j,v in stats if v],flush=True)
(p/'independent_eight_all.json').write_text(json.dumps(dict(h=h,marks=marked,colored=tot,rowwise=row_live,non6940=whole_live,surviving=stats),separators=(',',':'))+'\n')
