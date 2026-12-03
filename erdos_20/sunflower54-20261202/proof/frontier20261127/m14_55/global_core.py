"""Literal coloring of all nontrivial pair links projected to a four-row component."""
from pathlib import Path
import sys,json
from itertools import combinations,permutations,product
from collections import defaultdict,Counter
from functools import lru_cache
from core_shapes import parts,normalize,vector,is_pasch
p=Path(__file__).resolve().parent
src=(p/'all_eight.py').read_text().split('def isolated_pasch')[0]
state={'__file__':str(p/'general_core.py')};exec(src,state)
quarter=state['quartet'];packs=state['pack'];roles_file=state['flags']
def word(Y):return [a for a in range(Y.bit_length()) if Y>>a&1]
# When the other component has four triples disjoint from these four, their precise shape does not enter the corner score.
def tokens(E):
 root=[]
 for e in E:
  coords=word(e);col=[]
  for a in coords:
   resid=[y^(1<<a) for y in E if y>>a&1]
   # Recover the common color from an independent literal copy of this component in the source full link, below.
  u=4+sum(not(e&z) for z in E);w=3*(8+u)-sum((e&z).bit_count()==2 for z in E);root.append((w,u))
 return root
def go(label,E,ds,flags,data,board=18,real=None,active=None):
 V=range(len(ds));sites=list(map(word,E));indices=[[i for i,Y in enumerate(sites) if x in Y] for x in V]
 rt=tokens(E) if real is None else real;qrows=[]
 for i,Y in enumerate(sites):
  b,u=rt[i];r=3*(8+u)-b;c=7-u+r
  sl=2*8+sum(ds[t] for t in Y)-53-c
  qrows.append(quarter(*rt[i],flags[i],tuple(ds[t] for t in Y),sl))
 if any(not v for v in qrows):return dict(label=label,early=True,closed=True)
 centers=[x for x in V if len(indices[x])>=2 and (active is None or x in active)];pool={x:set() for x in centers};names={};allowed={(i,x):{r[sites[i].index(x)] for r in qrows[i]} for x in centers for i in indices[x]}
 for x in centers:
  ix=indices[x];nrows=len(ix);X=[tuple(z for z in sites[i] if z!=x) for i in ix]
  for d,n,F,pt,inc,roles in data[ds[x],nrows]:
   if n>=board:continue
   cand=[]
   for i in ix:
    cand.append([(j,a,b,v) for j in inc for a,b,v in roles[j] if v in allowed[i,x]])
   if any(not c for c in cand):continue
   def fix(k,img,used,used_rows,rr):
    if k<len(ix):
     y,z=X[k]
     for j,a,b,r in cand[k]:
      if j in used_rows or y in img and img[y]!=a or z in img and img[z]!=b or y not in img and a in used or z not in img and b in used:continue
      fix(k+1,{**img,y:a,z:b},used|{a,b},used_rows|{j},rr+(r,))
     return
    left=[a for a in V if a!=x and a not in img];free=set(range(n))-used
    # For unoccupied named coordinates, every distinct fresh board name represents the same absent coordinate in this donor.
    def rest(k,mp,free,omitted):
     if k<len(left):
      y=left[k]
      if omitted<board-1-n:rest(k+1,mp,free,omitted+1)
      for b in free:rest(k+1,{**mp,y:b},free-{b},omitted)
      return
     rev={b:1<<a for a,b in mp.items()};tris=[]
     for j,e in enumerate(F):
      if j in used_rows:continue
      tris.append(1<<x|sum(rev.get(a,0) for a in word(e)))
     tt=tuple(names.setdefault(tuple(sorted(q for q in tris if q>>a&1)),len(names)) if a!=x else -1 for a in centers)
     pool[x].add((rr,tt))
    rest(0,img,free,0)
   fix(0,{},set([pt]),set(),())
 raw=list(map(lambda x:len(pool[x]),centers));R=[set(v) for v in qrows]
 while True:
  before=sum(map(len,pool.values()))+sum(map(len,R))
  cA={(i,x):{s[0][ix.index(i)] for s in pool[x]} for x in centers for ix in [indices[x]] for i in ix}
  R=[{r for r in Q if all(r[k] in cA[i,x] for k,x in enumerate(sites[i]) if x in centers)} for i,Q in enumerate(R)]
  need={(i,x):{r[sites[i].index(x)] for r in R[i]} for x in centers for i in indices[x]}
  proj={(x,y):{s[1][j] for s in pool[x]} for x in centers for j,y in enumerate(centers) if x!=y}
  for j,x in enumerate(centers):
   pool[x]={s for s in pool[x] if all(s[0][k] in need[i,x] for k,i in enumerate(indices[x])) and all(s[1][k] in proj[y,x] for k,y in enumerate(centers) if x!=y)}
  if before==sum(map(len,pool.values()))+sum(map(len,R)) or not all(pool.values()) or not all(R):break
 sol=0;nodes=0
 def dfs(v):
  nonlocal sol,nodes
  if len(v)==len(centers):sol+=1;return True
  dom={}
  for x in centers:
   if x in v:continue
   opts=[]
   for s in pool[x]:
    nodes+=1
    if any(s[1][centers.index(y)]!=o[1][centers.index(x)] for y,o in v.items()):continue
    v2={**v,x:s}
    if all(any(all(r[k]==v2[t][0][indices[t].index(i)] for k,t in enumerate(sites[i]) if t in v2) for r in R[i]) for i in indices[x]):opts.append(s)
   if not opts:return False
   dom[x]=opts
  xx=min(dom,key=lambda x:len(dom[x]));return any(dfs({**v,xx:s}) for s in dom[xx])
 if all(pool.values()) and all(R):dfs({})
 return dict(label=label,centers=centers,raw=raw,remaining=[len(pool[x]) for x in centers],rows=list(map(len,R)),nodes=nodes,closed=not sol)
def main():
 h=14;q=json.loads((p/'all_eight_survivors.json').read_text())['open'];c=json.loads((p/'all_eight_marks.json').read_text());req={};lookup={}
 for use,(j,idx,boardset,ds,counts,prior) in enumerate(q):
  E=c[idx]['edges'];pieces=parts(E)
  if len(pieces)==2:
   for S in pieces:
    key=normalize(S,ds);req.setdefault(key,(j,E,S,ds,None));lookup.setdefault(key,set()).add(use)
  else:
   choices=[]
   for k in (3,4,5):
    for S in combinations(E,k):
     names=sorted(set(x for e in S for x in word(e)))
     if len(names)>7:continue
     centers=[x for x in names if sum((e>>x)&1 for e in S)>=2 and all(e in S or not(e>>x&1) for e in E)]
     if len(centers)<2:continue
     matches=sum(any(e>>x&1 and e>>y&1 for e in S) for x,y in combinations(centers,2))
     if not matches:continue
     cost=sum(max(0,len(names)-1-len(set(t for e in S if e>>x&1 for t in word(e) if x!=t))) for x in centers)
     rank=(-len(centers),cost,-matches,-k)
     choices.append((rank,S,centers))
   for rank,S,centers in sorted(choices)[:6]:
    names=sorted(set(a for e in S for a in word(e)))
    key=tuple([(-j, len(S)),*[(e,-1) for e in sorted(S)],*[(a,ds[a]) for a in names]])
    req.setdefault(key,(j,E,S,ds,centers));lookup.setdefault(key,set()).add(use)
 data=defaultdict(list)
 needed={d for j,E,S,ds,centers in req.values() for d in ds}
 for l in roles_file.open():
  if int(l.split(' ',1)[0]) not in needed:continue
  d,j,w,n,*a=map(int,l.split());F=a[::20];u=[sum(not e&z for e in F) for z in F];B=a[1::20];add=defaultdict(lambda:defaultdict(list))
  for i,e in enumerate(F):
   for k,(z,v,b) in enumerate(permutations(word(e))):
    m=(1<<v)|(1<<b);t=sum(y!=e and y&m==m for y in F)
    f=packs(*a[20*i+2+3*k:20*i+5+3*k],B[i],u[i],t)
    add[z][i].append((v,b,f))
  for pt,roles in add.items():
   inc=sorted(roles)
   if len(inc)>=2:data[d,len(inc)].append((d,n,F,pt,inc,roles))
 path=p/'core_tests_all.jsonl';done={}
 if path.exists():
  for l in path.open():
   r=json.loads(l);done[r['label']]=r
 print('cases',len(req),'physical marks',[len(v) for v in data.values()],flush=True)
 rawflags=state['lo']
 closed=set()
 for key,(j,old,S,ds,center0) in sorted(req.items(),key=lambda g:(g[1][-1] is not None,-len(lookup[g[0]]))):
  if lookup[key]<=closed:continue
  label='_'.join(f'{a}-{d}' for a,d in key)
  if label in done:
   if done[label]['closed']:closed.update(lookup[key])
   continue
  names=sorted({a for x in S for a in word(x)});edges=[sum(1<<names.index(a) for a in word(x)) for x in S]
  degrees=[ds[a] for a in names];sf=[rawflags[j][old.index(x)][2] for x in S]
  rt=[rawflags[j][old.index(x)][:2] for x in S]
  cx=None if center0 is None else [names.index(a) for a in center0]
  r=go(label,edges,degrees,sf,data,18,rt,cx);r['cases']=sorted(lookup[key]);done[label]=r
  if r['closed']:closed.update(lookup[key])
  with path.open('a') as f:f.write(json.dumps(r,separators=(',',':'))+'\n')
  print('key',label,'raw',r.get('raw'),'fixed',r.get('remaining'),'closed',r['closed'],flush=True)
 print('covered indices',len(closed),'remaining',sorted(set(range(len(q)))-closed),flush=True)
if __name__=='__main__':main()
