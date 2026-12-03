"""Rebuild unordered rooted systems and two-occurrence rows from literal triples, using coarser pair fields."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from pathlib import Path
import json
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
 return tuple(out)
for l in src.open():
 d,*bits=map(int,l.split());j=idx[d];idx[d]+=1
 if d not in (8,13,14):continue
 K=[{v for v in range(y.bit_length()) if y>>v&1} for y in bits];points=sorted(set().union(*K))
 if len(points)>17:continue
 us=[sum(not x&y for y in K) for x in K];ws=[sum((6,3,2,3)[len(x&y)] for y in K) for x in K]
 if d==8:
  needs=[sum(len(x&z) for z in K if z!=x)-2 for x in K]
  if max(needs)>3:continue
  for k in range(5):
   for hh in combinations(points,k):
    H=set(hh)
    if all(len(H&e)>=a for e,a in zip(K,needs)):
     assert all(len(H&e)==a for e,a in zip(K,needs))
     marks.append((j,hh))
  if any(k==j for k,h in marks):low[j]=[(tuple(sorted(e)),ws[i],us[i],quartet(K,i,sorted(e))) for i,e in enumerate(K)]
  continue
 for v in points:
  ids=[i for i,x in enumerate(K) if v in x];parts=[]
  for i in ids:
   rem=K[i]-{v}
   if any(j!=i and rem<=z for j,z in enumerate(K)):parts.append([]);continue
   tmp=[]
   for a,b in permutations(sorted(rem)):
    q=quartet(K,i,(v,a,b));s=(q,ws[i],us[i]);roles[d,q[0]].add((q[1],q[2],ws[i],us[i]));tmp.append(s)
   parts.append(tmp)
  if len(ids)==2 and len(K[ids[0]]&K[ids[1]])==1:
   for q,z in product(*parts):mates.update(((d,q,z),(d,z,q)))
def alternatives(corner,deg):
 label,B,u,g=corner;A,Q,C=[roles[d,c] for d,c in zip(deg,g)];c2=defaultdict(set)
 for ac,bc,b,w in C:c2[ac,bc].add((b,w))
 out=[]
 for ab,ac,aw,au in A:
  for ba,bc,bw,bu in Q:
   if ab!=ba:continue
   cw,cu=216-B-aw-bw,20-au-bu
   so=sorted([u,au,bu,cu],reverse=True)
   if (cw,cu) not in c2[ac,bc] or so[1]>=8 or so[0]==10 and so[1]>=7:continue
   out.append((((g[0],ab,ac),aw,au),((g[1],ab,bc),bw,bu),((g[2],ac,bc),cw,cu)))
 return out
summary=[]
for j,hi in marks:
 H=set(hi);K=low[j];g=[]
 for corner in K:g.append(alternatives(corner,[14 if v in H else 13 for v in corner[0]]))
 counts=list(map(len,g));left=list(range(len(K)));cc=[]
 if all(counts):
  while left:
   group={left[0]}
   while True:
    xyz=set(t for i in group for t in K[i][0]);old=set(group);group.update(i for i in left if xyz&set(K[i][0]))
    if old==group:break
   order=sorted(group);left=[i for i in left if i not in group];sol=0
   for vals in product(*(g[i] for i in order)):
    by=defaultdict(list)
    for i,choice in zip(order,vals):
     for v,o in zip(K[i][0],choice):by[v].append(o)
    if all(len(q)!=2 or len(set.intersection(*(set(K[i][0]) for i in order if v in K[i][0])))!=1 or (14 if v in H else 13,*q) in mates for v,q in by.items()):sol+=1
   cc.append(sol)
 print(j,hi,counts,cc,flush=True);summary.append((j,hi,counts,cc))
assert len(marks)==13 and all(0 in rows or 0 in c for j,h,rows,c in summary)
(p/'independent_graph_check.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
