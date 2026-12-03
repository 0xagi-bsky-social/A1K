"""Reprice colored-pair extension certificates using ordinary sets and integer arithmetic."""
from itertools import combinations,permutations
from pathlib import Path
from collections import Counter
import json,sys
P=Path(__file__).resolve().parent
from functools import lru_cache
@lru_cache(maxsize=200000)
def sites(n):return frozenset(i for i in range(n.bit_length()) if (n>>i)&1)
def labels(s):return sum(1<<i for i in s)
def test(path,expected,board):
 d=json.loads(path.read_text());fixed=set(map(sites,d['fixed']))
 assert set(d['fixed'])==set(expected) and len(fixed)==len(expected)
 if 'fixed_intersecting_clique' in d:
  G=set(map(sites,d['fixed_intersecting_clique']));assert G<=fixed and len(G)>20 and all(x&y for x,y in combinations(G,2))
  return 0
 pairs=[(x,y,x&y) for x,y in combinations(fixed,2)];potential={}
 for k in range(5):
  for p in combinations(range(board),k):
   t=frozenset(p)
   if t in fixed or any(z==x&t==y&t for x,y,z in pairs):continue
   cap={0:d.get('target',55),1:(d.get('point_bound',18 if d.get('target')==56 else 20)),2:6,3:2,4:1}[k]
   if k:cap-=sum(t<=x for x in fixed)
   if 'actual_site_cap' in d:
    from math import comb
    n=d['actual_site_cap']-board;cap=min(cap,comb(n,4-k) if 4-k<=n else 0)
   if cap>0:potential[labels(t)]=cap
 assert potential==dict(zip(d['traces'],d['uppers']))
 total=0;weight=Counter();den=d['denominator']
 for q,w in d['nonzero_constraints']:
  assert type(w) is int and w>0;l=fixed
  if q[0]=='subset':
   group=sites(q[1]);cap={1:(d.get('point_bound',18 if d.get('target')==56 else 20)),2:6,3:2}[len(group)];f=lambda t:int(group<=t)
  elif q[0]=='fiber':
   row,sub=map(sites,q[1:]);assert row in fixed and sub<=row
   cap={0:20,1:10,2:3,3:1}[len(sub)];f=lambda t:int(t&row==sub)
  elif q[0]=='anchor_g':
   row=sites(q[1]);g=q[2];assert q[1]==d['anchor_row'] and row in fixed and g==d['anchor_g'] and 0<=g<=20
   meet=q[3];assert meet in (0,1);cap=55-g if meet else g
   f=lambda t:int(bool(t&row)==bool(meet))
  elif q[0]=='correction11':
   row,point=map(sites,q[1:]);assert q[1]==d['anchor_row'] and d['anchor_g']>=19 and len(point)==1
   cap=11;f=lambda t:int(not t&row and bool(t&point))
  elif q[0]=='outer':
   assert q[1]==board and q[2]==d['actual_site_cap']==21
   cap=15*(21-board)+2;f=lambda t:4-len(t)
  elif q[0]=='cell_sum':
   row,which=map(sites,q[1:]);assert row in fixed and which<=row
   cap=8*len(which)+2;f=lambda t:int(len(t&row)==1 and bool(t&which))
  elif q[0]=='other_cell':
   row,heavy,light=map(sites,q[1:]);assert row in fixed and heavy!=light and len(heavy)==len(light)==1 and heavy|light<=row and sum(x&row==heavy for x in fixed)>=9
   cap=8;f=lambda t:int(t&row==light)
  elif q[0]=='together':
   pair=sites(q[1]);assert len(pair)==2 and any(pair<=x for x in fixed)
   cap=95;f=lambda t:2-len(t&pair)
  elif q[0]=='site_budget':
   points=sites(q[1]);cap=15*len(points)+2;f=lambda t:len(t&points)
  elif q[0]=='shore':
   row,point=map(sites,q[1:]);assert row in fixed and len(point)==1
   cap=162;f=lambda t:0 if t&row else 7+2*int(bool(t&point))
  elif q[0]=='clique':
   marked=set(map(sites,q[1]));candidates=set(map(sites,q[2]))
   assert marked<=fixed and all(labels(t) in potential for t in candidates)
   allrows=marked|candidates;assert all(t or any(not t&z for z in fixed) for t in candidates)
   assert all(x&y or any(not(x&z or y&z) for z in fixed) for x,y in combinations(allrows,2))
   cap=20-len(marked);l=set();f=lambda t:int(t in candidates)
  elif q[0]=='three':
   row,omit=map(sites,q[1:]);assert row in fixed and omit<=row and len(omit)==1
   cap=d.get('three_bound',62 if d.get('target')==56 else 64);f=lambda t:2 if not t&row else int(len(t&row)==1 and t&row!=omit)
  else:
   group=set(map(sites,q[1]));l=fixed-group
   assert group<=fixed and all(x&y for x,y in combinations(group,2))
   cap=20-len(group)
   if q[0]=='hits_point':
    point=sites(q[2]);assert len(point)==1;f=lambda t:int(bool(t&point) and all(t&h for h in group))
   elif q[0]=='hits_miss':
    row=sites(q[2]);assert row in fixed;f=lambda t:int(not t&row and all(t&h for h in group))
   elif q[0]=='ramsey':
    cap=[0,2,5,8,13,19][cap];f=lambda t:int(all(t&h for h in group))
   else:raise ValueError(q[0])
  remaining=cap-sum(f(t) for t in l);assert remaining>=0;total+=remaining*w
  for z in potential:weight[z]+=w*f(sites(z))
 total+=sum(max(0,den-weight[z])*u for z,u in potential.items())
 assert total==d['integer_cost'] and len(fixed)+total//den==d['bound_including_base']
 return d['bound_including_base']
def shared():
 D=next(tuple(map(int,l.split()[1:])) for l in (P/'independent_intersecting_bank.txt').open() if l.startswith('10 '))
 def im(m,p):return sum(1<<p[j] for j in range(6) if m>>j&1)
 autos=[p for p in permutations(range(6)) if {im(t,p) for t in D}==set(D)]
 assert {im(D[0],p) for p in autos}==set(D)
 stab=[p for p in autos if im(D[0],p)==D[0]]
 reps={min(D.index(im(t,p)) for p in stab) for t in D};assert reps=={0,1,3}
 for i in sorted(reps):
  fixed=[15<<7,*[(1<<7)|r for r in D if r!=D[0]],*[(1<<8)|r for r in D if r!=D[i]]]
  n=test(P/f'separated_price_{i}_0_0.json',fixed,11)
  print('common-design missing block orbit',i,'all trace cardinality bound',n,flush=True);assert n==49
def batch(a,b,target=55):
 bounds=Counter()
 for i,line in enumerate((P/f'pair_portfolio_{a}_{b}.txt').read_text().splitlines()):
  f=list(map(int,line.split()));s=f.index(-1);assert s==a and len(f)-1-s==b
  n=max(f).bit_length();expected=[15<<n,*[(1<<n)|r for r in f[:s]],*[(1<<(n+1))|r for r in f[s+1:]]]
  p=P/f'pair_prices/{a}_{b}_{i}.json'
  better=P/f'pair_prices56/{a}_{b}_{i}.json'
  if target==56 and better.is_file():p=better
  better=P/f'pair_prices55max17/{a}_{b}_{i}.json'
  if target in (17,21) and better.is_file():p=better
  more=P/f'pair_prices55_extra/{a}_{b}_{i}.json'
  if target==21 and more.is_file():p=more
  if not p.is_file():continue
  bounds[test(p,expected,n+4)]+=1
 print('full pair portfolio',a,b,'bounds',sorted(bounds.items()),'checked count',sum(bounds.values()),flush=True)
if __name__=='__main__':
 if len(sys.argv)==1:shared()
 else:batch(*map(int,sys.argv[1:]))
