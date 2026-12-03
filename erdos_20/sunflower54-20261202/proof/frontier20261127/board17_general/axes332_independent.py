"""Replay the 43 residual cases with a separate set-incidence computation and nine outside representatives."""
from itertools import combinations
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json
p=Path(__file__).resolve().parent/'direct7_7';family=(p/'pair_portfolio_7_7.txt').read_text().splitlines()
general={i for i,_ in json.loads((p/'actual19_7_7_6_20_evidence.json').read_text())}
remain=sorted(set(range(len(family)))-general)
def mask(points):return sum(1<<i for i in points)
def bits(x):
 while x:
  v=x&-x;yield v.bit_length()-1;x^=v
def sf(a,b,c):return a&b==a&c==b&c
base=range(15);edges=[mask(q) for q in combinations(base,2)];pairs=list(combinations(range(3),2));R=15<<15
three=[mask(t) for t in combinations(base,3)];H=[mask(t) for t in combinations(base,4)]
axes=[tuple(mask(e) for e in combinations(t,2)) for t in combinations(base,3)]
axes+=[u for z in axes for u in combinations(z,2)]
@lru_cache(maxsize=50000)
def options(A):
 valid={z for z in edges if not any(sf(a,b,z) for a,b in combinations(A,2))}
 return tuple(q for q in axes if set(q)<=valid)
def coexist(X,Y,A):return not any(sf(x,y,a) for x in X for y in Y for a in A)
class Incidence:
 def __init__(self,records):
  self.records=records;self.all=(1<<len(records))-1
  self.contains=[sum(1<<i for i,r in enumerate(records) if r>>j&1) for j in range(19)]
 @lru_cache(maxsize=25000)
 def forbid(self,x,y):
  hit=self.all
  for i in bits(x&y):hit&=self.contains[i]
  for i in bits(x^y):hit&=~self.contains[i]
  return hit
 def allowed(self,mark):
  mask=self.all
  for a,b in combinations(mark,2):mask&=~self.forbid(a,b)
  return mask
cc=Incidence([x|(4<<15) for x in three]);hh=Incidence(H)
def countHK(fixed,candidates,stats):
 rows=[H[x] for x in bits(candidates)];n=len(rows)
 if n<20:return False
 idx=Incidence(rows);allset=idx.all;graph=[allset^(1<<i) for i in range(n)]
 for i,r in enumerate(rows):
  for f in fixed:graph[i]&=~idx.forbid(r,f)
  if fixed[0]!=R:raise ValueError('root')
  graph[i]&=~idx.forbid(r,R)
 # Every fixed row must meet enough of H and miss at least one of H.
 demand=[];groups=[]
 for f in fixed[1:]:
  hit=sum(1<<i for i,r in enumerate(rows) if r&f);miss=sum(not r&f for r in fixed)
  groups.extend([hit,allset^hit]);demand.extend([miss,1])
 for v in range(15):groups.append(allset^idx.contains[v]);demand.append(9)
 chosen=[]
 def step(active,nleft):
  stats['Hcalls']+=1
  if len(chosen)>20:raise AssertionError
  if active.bit_count()<nleft:return False
  if any(d>0 and (d>nleft or (active&g).bit_count()<d) for g,d in zip(groups,demand)):return False
  if not nleft:return True
  # Color the current graph using neighbors forbidden by already chosen ordinary rows.
  graphNow={};vis=list(bits(active))
  for j in vis:
   neighbors=graph[j]
   for g in chosen:neighbors&=~idx.forbid(rows[j],g)
   graphNow[j]=neighbors
  work=active;colors=[]
  while work:
   use=work;cl=0
   while use:
    bit=use&-use;j=bit.bit_length()-1;cl|=bit;use &= ~(bit|graphNow[j])
   work^=cl;colors.append(cl)
  for ci in range(len(colors)-1,nleft-2,-1):
   for j in bits(colors[ci]):
    v=1<<j;active^=v;new=active&graphNow[j]
    if new.bit_count()+1<nleft:continue
    changed=[i for i,g in enumerate(groups) if g&v]
    for i in changed:demand[i]-=1
    chosen.append(rows[j]);found=step(new,nleft-1);chosen.pop()
    for i in changed:demand[i]+=1
    if found:return True
  return False
 ans=step(allset,20);idx.forbid.cache_clear();return ans
def extend(fixed,stats):
 domainC=cc.allowed(fixed);domainH=hh.allowed(fixed)
 if domainH.bit_count()<20:return False
 C=cc.records;more=[]
 def choose(pool,hpool,left):
  stats['Ccalls']+=1
  if hpool.bit_count()<20 or pool.bit_count()<left:return False
  if not left:
   stats['Cterm']+=1
   return countHK(fixed+tuple(more),hpool,stats)
  while pool.bit_count()>=left:
   v=pool&-pool;j=v.bit_length()-1;pool^=v;row=C[j]
   cn=pool;hn=hpool
   for old in (*fixed,*more):
    hn&=~hh.forbid(row,old);cn&=~cc.forbid(row,old)
   more.append(row);r=choose(cn,hn,left-1);more.pop()
   if r:return True
  return False
 return choose(domainC,domainH,6)
tot=Counter()
for i in remain:
 line=list(map(int,family[i].split()));k=line.index(-1);A=tuple(line[:k]);B=tuple(line[k+1:]);support=0
 for y in (*A,*B):support|=y
 assert support.bit_count()==6
 outside=tuple(x for x in base if not (support>>x&1));first=mask(outside[:3]);opA=options(A);opB=options(B);common=set(opA)&set(opB)
 reps={};count=0
 for X in common:
  # Whenever all common-row systems avoid this marked singleton family, cross-intersection
  # of their two-edges is necessary and is included in the direct test below.
  ac=[q for q in opA if coexist(X,q,A)];bc=[q for q in opB if coexist(X,q,B)]
  for Y in ac:
   for Z in bc:
    if len(X)+len(Y)+len(Z)!=8:continue
    sites=0
    for row in X+Y+Z:sites|=row
    assert sites.bit_count()==3 and not support&sites
    count+=1
    if sites==first:reps[X,Y,Z]=None
 assert count==756 and len(reps)==9
 stats=Counter()
 for X,Y,Z in reps:
  fixed=(R,*(q|(1<<15) for q in A),*(q|(2<<15) for q in B),*(q|(3<<15) for q in X),*(q|(5<<15) for q in Y),*(q|(6<<15) for q in Z))
  assert not extend(fixed,stats)
 print('placement',i,'axes',count,'outside representatives',len(reps),'counts',dict(stats),flush=True)
 tot.update(stats)
print('physical pair placements',len(family),'previously closed',len(general),'new direct exclusions',len(remain),'total',len(general)+len(remain),'counts',dict(tot),flush=True)
