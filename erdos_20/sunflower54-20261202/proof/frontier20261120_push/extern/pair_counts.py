"""Feasibility of integer exterior multiplicities with exact two-site residual graphs."""
from itertools import combinations,product
import json,sys
from pathlib import Path
from pair_template import admits
from narrow_price import system,P

def search(v,H,ts,cuts,goal,all_solutions=False,accept=None,with_fibers=False,export=None):
 n=len(ts);cap=[16 if t.bit_count()==1 else 6 if t.bit_count()==2 else 2 for t in ts]
 for J,b in cuts:
  if len(J)==1:cap[J[0]]=min(cap[J[0]],b)
 tables=[];degree=[0]*n;points=[1<<i for i in range(v)]
 for p,q in combinations(points,2):
  m=p|q;sel=tuple(i for i,t in enumerate(ts) if t&m==m)
  base=[h for h in H if h&m==m]
  opts=[]
  for vals in product(*(range(cap[i]+1) for i in sel)):
   if len(base)+sum(vals)>6:continue
   rows=base+[ts[i] for i,k in zip(sel,vals) for _ in range(k)]
   sites=[z for z in points if z not in (p,q) and any(z&t for t in rows)]
   d=tuple(sum(bool(t&z) for t in rows) for z in sites)
   e=tuple((i,j) for i,j in combinations(range(len(sites)),2) if any(t&sites[i] and t&sites[j] for t in rows))
   if admits(len(rows),d,e):opts.append(vals)
  if not opts:return (0,0,None)
  if sel:
   tables.append((sel,opts))
   for i in sel:degree[i]+=3
 if with_fibers:
  from fiber_templates import surface_tables
  groups=surface_tables(v,H,ts)
  if groups is None:return 0,0,None
  tables.extend(groups)
 for J,b in cuts:
  for i in J:degree[i]+=1
 if export is not None:
  def row(*a):export.write(' '.join(map(str,a))+'\n')
  row(n,goal,len(cuts),len(tables));row(*cap)
  for J,b in cuts:row(len(J),b,*J)
  for key,opt in tables:
   opt=[a for a in opt if all(x<=cap[i] for x,i in zip(a,key))]
   row(len(key),len(opt),*key)
   for a in opt:row(*a)
  return None
 fast=[]
 for key,opt in tables:
  masks=[[0]*(cap[j]+1) for j in key]
  for a,row in enumerate(opt):
   for j,value in enumerate(row):
    if value<=cap[key[j]]:masks[j][value]|=1<<a
  fast.append((key,masks,(1<<len(opt))-1))
 nodes=count=0;first=None
 def solve(lo,hi):
  nonlocal nodes,count,first
  nodes+=1
  while True:
   change=False
   for J,b in cuts:
    residual=b-sum(lo[i] for i in J)
    if residual<0:return False
    for i in J:
     u=lo[i]+residual
     if hi[i]>u:hi[i]=u;change=True
   L=sum(lo);U=sum(hi)
   if U<goal or L>goal:return False
   for i in range(n):
    x=max(lo[i],hi[i]+goal-U);y=min(hi[i],lo[i]+goal-L)
    if x>y:return False
    if x!=lo[i] or y!=hi[i]:lo[i]=x;hi[i]=y;change=True
   for key,masks,allrows in fast:
    avail=allrows
    for j,i in enumerate(key):
     active=0
     for z in range(lo[i],hi[i]+1):active|=masks[j][z]
     avail&=active
     if not avail:return False
    for j,i in enumerate(key):
     x=lo[i];y=hi[i]
     while not (masks[j][x]&avail):x+=1
     while not (masks[j][y]&avail):y-=1
     if x>lo[i] or y<hi[i]:lo[i]=x;hi[i]=y;change=True
   if not change:break
  if lo==hi:
   if accept is not None and not accept(lo):return False
   count+=1
   if first is None:first=lo[:]
   return not all_solutions
  i=max((j for j in range(n) if lo[j]!=hi[j]),key=lambda j:(degree[j],lo[j]-hi[j]))
  for z in range(lo[i],hi[i]+1):
   a=lo[:];b=hi[:];a[i]=b[i]=z
   if solve(a,b):return True
  return False
 solve([0]*n,cap)
 return (nodes,count,first)

if __name__=='__main__':
 s,v,low,high=map(int,sys.argv[1:5]);base={20:37,19:36,18:34}[s]
 out=P/f'pairs_{s}_{v}_{low}_{high}.jsonl'
 with out.open('w') as f:
  for v0,k,H,(d,w,up) in map(json.loads,(P/f'narrow{s}_prices.jsonl').read_text().splitlines()):
   if v!=v0 or not low<=k<=high or up<(base-k)*d:continue
   ts,cuts=system(v,H,k,k<=(5 if s==20 else 6))
   n,num,one=search(v,H,ts,cuts,base-k)
   print(k,n,bool(one),flush=True)
   f.write(json.dumps([k,H,n,one],separators=(',',':'))+'\n');f.flush()
