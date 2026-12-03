"""Independent seven-point projection from literal triples, with marked graphs compared as colored words."""
from itertools import combinations,permutations,product
from pathlib import Path
from collections import Counter,defaultdict
import json,sys
p=Path(__file__).resolve().parent;src=p.parents[1]/'frontier20261120_push/next/all_links.txt'
grade=tuple(int(t)+10 for t in sys.argv[1]);assert len(grade)==6;H={i for i,d in enumerate(grade) if d==14};X=[frozenset(x) for x in [(0,1,3),(0,2,4),(1,2,5),(3,4,5)]]
ds=grade;K8=X+[frozenset(t+6 for t in x) for x in X]
roles=defaultdict(set);links=[];rowpos=[[i for i,Y in enumerate(X) if x in Y] for x in range(6)]
for l in src.open():
 d,*ee=map(int,l.split())
 if d not in ds:continue
 E=tuple(frozenset(i for i in range(e.bit_length()) if e>>i&1) for e in ee);V=set().union(*E)
 if len(V)>17:continue
 for pt in V:
  rr=[e for e in E if pt in e]
  if len(rr)!=2 or rr[0]&rr[1]!={pt}:continue
  r=[]
  for y in rr:
   out=y-{pt};u=sum(z.isdisjoint(y) for z in E);a=sum(len(z&y)==2 for z in E);b=3*(d+u)-a;t=sum(out<=z for z in E)-1
   r.append((b,u,t));roles[d].add(r[-1])
  links.append((d,E,V,pt,rr,r))
rule=[tuple(map(int,l.split()[:4])) for l in (p.parent/'structure/opposite_pair_cases.txt').open()]
row_opts=[];allowed={}
for i,Y in enumerate(X):
 order=sorted(Y);sl=sum(ds[t] for t in Y)-38;u0=5;b0=42;ok=set()
 for rr in product(*(roles[ds[x]] for x in order)):
  w=sum(r[0] for r in rr)+b0;t=rr[0][2];uu=[z[1] for z in rr]
  if w%6 or t>sl or any(z[2]!=t for z in rr):continue
  g=56-w//6;a,b,c,_=sorted(uu+[u0],reverse=True)
  if not 0<=g<=20 or sum(uu)+2*g!=60-sl+t or a+b+c+2*g>(60 if g==20 else 59) or b>=8 or a==10 and b>=7:continue
  if any(g==gg and a>=aa and b>=bb and c>=cc for aa,bb,cc,gg in rule):continue
  ok.add(rr)
 row_opts.append(ok)
 for k,x in enumerate(order):allowed[i,x]={r[k] for r in ok}
def canonical(graph,lab):
 todo=set(graph);result=[]
 while todo:
  q=next(iter(todo));walk=[q];seen={q}
  for v in walk:
   for a in graph[v]-seen:seen.add(a);walk.append(a)
  todo-=seen;cy=all(len(graph[s])==2 for s in seen)
  if cy:
   a,b=next(iter(seen)),None;path=[]
   while a not in path:
    path.append(a);opts=graph[a]-{b};b,a=a,min(opts)
   word=tuple(lab.get(v,0) for v in path)
   token=min(tuple(o[k:]+o[:k]) for o in [word,word[::-1]] for k in range(len(o)))
  else:
   a=next(s for s in seen if len(graph[s])==1);b=None;path=[]
   while True:
    path.append(a);opts=graph[a]-{b}
    if not opts:break
    b,a=a,next(iter(opts))
   w=tuple(lab.get(v,0) for v in path);token=min(w,w[::-1])
  result.append((cy,token))
 return tuple(sorted(result))
def mark_graph(E,site):
 g=defaultdict(set)
 for y in E:
  if site not in y:continue
  a,b=sorted(y-{site});g[a].add(b);g[b].add(a)
 return g
interner={};pool=[set() for _ in range(6)]
for d,E,V,pt,rr,rs in links:
 graphs={v:mark_graph(E,v) for v in V}
 for x in range(6):
  if ds[x]!=d:continue
  f,s=rowpos[x];F=sorted(X[f]-{x});S=sorted(X[s]-{x});op,=set(range(6))-{x,*F,*S}
  for z0,z1 in ((0,1),(1,0)):
   if rs[z0] not in allowed[f,x] or rs[z1] not in allowed[s,x]:continue
   for a in permutations(rr[z0]-{pt}):
    for b in permutations(rr[z1]-{pt}):
     table={6:pt,**dict(zip(F,a)),**dict(zip(S,b))}
     for opp in [None,*sorted(V-set(table.values()))]:
      t={**table,op:opp};labels={u:k+1 for k,u in t.items() if u is not None}
      vals=tuple(-1 if y==x else interner.setdefault(canonical(graphs.get(t[y],{}),labels),len(interner)) for y in range(6))
      pool[x].add((rs[z0],rs[z1],*vals))
print('raw',list(map(len,pool)),list(map(len,row_opts)),flush=True)
while True:
 old=list(map(len,pool))+list(map(len,row_opts))
 for i,Y in enumerate(X):
  avail=[{s[rowpos[x].index(i)] for s in pool[x]} for x in sorted(Y)]
  row_opts[i]={r for r in row_opts[i] if all(v in a for v,a in zip(r,avail))}
 need={(i,x):{r[sorted(X[i]).index(x)] for r in row_opts[i]} for x in range(6) for i in rowpos[x]}
 adj={(x,y):{v[2+y] for v in pool[x]} for x in range(6) for y in range(6) if x!=y}
 pool=[{s for s in pv if all(s[2+y] in adj[y,x] for y in range(6) if y!=x) and all(s[k] in need[i,x] for k,i in enumerate(rowpos[x]))} for x,pv in enumerate(pool)]
 now=list(map(len,pool))+list(map(len,row_opts));print('pruned',now,flush=True)
 if now==old or not all(pool):break
def count_solutions():
 ordered=[sorted(v) for v in pool];nodes=0;witness=[];total=0
 def visit(assigned):
  nonlocal nodes,total
  if len(assigned)==6:
   total+=1
   if len(witness)<10:witness.append(dict(assigned))
   return
  choose={}
  for x,opts in enumerate(ordered):
   if x in assigned:continue
   allowed=[]
   for s in opts:
    if any(s[2+y]!=a[2+x] for y,a in assigned.items()):continue
    v={**assigned,x:s}
    if all(any(all(r[k]==v[t][rowpos[t].index(i)] for k,t in enumerate(sorted(X[i])) if t in v) for r in row_opts[i]) for i in rowpos[x]):allowed.append(s)
   if not allowed:return
   choose[x]=allowed
  x=min(choose,key=lambda k:len(choose[k]))
  for s in choose[x]:nodes+=1;visit({**assigned,x:s})
 if all(pool):visit({})
 return nodes,total,witness
nodes,num,wit=count_solutions();print('literal six-site closure',nodes,num,flush=True)
(p/('nine_pasch_solution_'+sys.argv[1]+'.json')).write_text(json.dumps({'degree':grade,'domains':now,'nodes':nodes,'solutions':num,'witnesses':wit})+'\n')
