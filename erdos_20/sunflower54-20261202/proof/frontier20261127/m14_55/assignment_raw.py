"""Rebuild unordered rooted systems and two-occurrence rows from literal triples, using coarser pair fields."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from pathlib import Path
import json,sys
from functools import lru_cache
h=14;symbols={}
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

I={552,562,563};raw={};rootargs={};full14=[];P=defaultdict(set)
def shape(edges):
 rem=list(map(set,edges));parts=[]
 while rem:
  pkt=rem.pop();sites=set(pkt);ne=1
  while any(e&sites for e in rem):
   e=next(e for e in rem if e&sites);rem.remove(e);sites.update(e);ne+=1
  parts.append((ne,len(sites)))
 return tuple(sorted(parts))
for l in src.open():
 d,*bits=map(int,l.split());j=idx[d];idx[d]+=1
 if d!=14 and not(d==8 and j in I):continue
 K=[{v for v in range(y.bit_length()) if y>>v&1} for y in bits];V=sorted(set().union(*K))
 if len(V)>16:continue
 U=[sum(not e&z for z in K) for e in K];B=[sum((6,3,2,3)[len(e&z)] for z in K) for e in K]
 if d==8:
  raw[j]=K;rootargs[j]=[(b,u,quartet(K,i,sorted(e))) for i,(e,b,u) in enumerate(zip(K,B,U))];continue
 full14.append((j,K,V,U,B))
 for i,e in enumerate(K):
  for a,x,y in permutations(sorted(e)):
   t=sum(z!=e and {x,y}<=z for z in K)
   c,g,v=quartet(K,i,(a,x,y));P[c].add((g,v,B[i],U[i],t))
rule=[tuple(map(int,l.split()[:4])) for l in (p.parent/'structure/opposite_pair_cases.txt').open()]
words=defaultdict(set)
for j,K in raw.items():
 ports=defaultdict(list)
 for i,Y in enumerate(K):
  b,u,col=rootargs[j][i];c=sum(len(Y&z) for z in K if z!=Y);sl=16+42-53-c
  rr=[set(),set(),set()]
  for edgeBA,edgeBC,w1,u1,t1 in P[col[1]]:
   if t1>sl:continue
   for edgeCA,edgeCB,w2,u2,t2 in P[col[2]]:
    if edgeBC!=edgeCB or t1!=t2:continue
    for g in range(21):
     w0=6*(56-g)-b-w1-w2;u0=60-sl+t1-2*g-u1-u2
     if (edgeBA,edgeCA,w0,u0,t1) not in P[col[0]]:continue
     sortu=sorted([u,u0,u1,u2],reverse=True);a,bb,c0,_=sortu
     if bb>=8 or a==10 and bb>=7 or a+bb+c0+2*g>(60 if g==20 else 59):continue
     if any(g==gg and a>=aa and bb>=bb0 and c0>=cc for aa,bb0,cc,gg in rule):continue
     for q,w,z in zip(rr,(w0,w1,w2),(u0,u1,u2)):q.add((w,z,t1))
  for q,v in zip(rr,sorted(Y)):ports[v].append(q)
 for v,pts in ports.items():
  g=shape([e-{v} for e in K if v in e])
  for seq in product(*pts):words[g,tuple(sorted(seq))].add((j,v))
choices=[]
for j,K,V,U,B in full14:
 labels=[]
 for v in V:
  pp=[i for i,Y in enumerate(K) if v in Y];local=[]
  for i in pp:
   edge=K[i]-{v};t=sum(z!=K[i] and edge<=z for z in K);local.append((B[i],U[i],t))
  keyed=words.get((shape([K[i]-{v} for i in pp]),tuple(sorted(local))))
  if keyed:labels.append((set(pp),keyed))
 for A,Q,C in combinations(labels,3):
  if not(A[0]&Q[0] or A[0]&C[0] or Q[0]&C[0]):choices.append([A[1],Q[1],C[1]])
hard={2,5,8,9,12,13};result={}
for tri in __import__('itertools').combinations_with_replacement(sorted(I),3):
 allowed=set()
 for opts in choices:
  for o in permutations(opts):
   ss=[[v for a,v in values if a==b] for b,values in zip(tri,o)]
   allowed.update(product(*ss))
 missing=[sorted(set(range(14))-{v[k] for v in allowed}) for k in range(3)]
 hardest=max(sum(v in hard for v in r) for r in allowed) if tri==(563,)*3 else None
 assert any(missing) if tri!=(563,)*3 else hardest==1
 result['-'.join(map(str,tri))]=dict(allowed=len(allowed),missing=missing,max_hard=hardest)
 print(tri,len(allowed),missing,hardest,flush=True)
print('physical high triples',len(choices),flush=True)
(p/'assignment_raw_checked.json').write_text(json.dumps(dict(high=len(choices),cases=result),separators=(',',':'))+'\n')
