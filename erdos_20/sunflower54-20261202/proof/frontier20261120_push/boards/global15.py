"""Padded or actual trace projections for a complete fifteen-link without an eight-side."""
from itertools import combinations
from collections import Counter,defaultdict
from math import comb
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'dense'))
from extension import opt
sys.path.insert(0,str(HERE.parent/'stars'))
from star_autos import autos
def sf(a,b,c):return a&b==a&c==b&c
def submasks(x):
 t=x
 while t:yield t;t=(t-1)&x
def model(c,n,extra=(),forbidden=frozenset(),actual=False,empty_points=0):
 star=list(map(int,(HERE.parent/'stars/eligible_15.txt').read_text().splitlines()[c].split()))
 p=1<<max(star).bit_length();fixed=[p|r for r in star]+list(extra)
 span=max(fixed).bit_length(); named=(1<<span)-1;tail=n-span
 hist=Counter();
 excluded_centres=p|empty_points
 tests=[(a|b,a&b) for a,b in combinations(fixed,2) if not((a&b)&excluded_centres)]
 for u in combinations(range(n),4):
  y=sum(1<<j for j in u)
  if y&excluded_centres or y in fixed or (y&(p-1)) in forbidden:continue
  t=y&named
  if t in hist:hist[t]+=1;continue
  if any((y&union)==common for union,common in tests):continue
  hist[t]=1
 tr=sorted(hist);fcount=Counter();pos=defaultdict(list);ib={r:defaultdict(list) for r in fixed}
 for z in fixed:
  for u in submasks(z):fcount[u]+=1
 for j,t in enumerate(tr):
  for u in submasks(t):pos[u].append(j)
  for r,b in ib.items():b[r&t].append(j)
 rows={}
 def put(a,b):
  vs=tuple(sorted((i,w) for i,w in Counter(a).items() if w))
  rows[vs]=min(rows.get(vs,b),b)
 def lower(g,b):put({i:-w for i,w in Counter(g).items()},-b)
 for x in set(fcount)|set(pos):
  k=x.bit_count()
  if k>3:continue
  put(pos[x],(0,16,6,2)[k]-fcount[x])
  if k==1 and fcount[x]:lower(pos[x],6-fcount[x])
 for r,b in ib.items():
  base=Counter(r&x for x in fixed if x!=r)
  for t in sorted(set(base)|set(b)|{0}):
   cap=(20,8,3,1)[t.bit_count()];put(b[t],cap-base[t])
   if t==0:lower(b[t],13-base[t])
  near=[j for t,g in b.items() if t.bit_count()>=2 for j in g]
  put(near,14-sum((r&f).bit_count()>=2 for f in fixed))
  pts=[1<<j for j in range(span) if r>>j&1]
  for k in (2,3,4):
   for vs in combinations(pts,k):
    m=sum(vs);g=[j for t,l in b.items() if t&m for j in l]
    if k<=3:lower(g,(18 if k==2 else 29)-sum(bool(x&m) for x in fixed))
    d=[j for t,l in b.items() for j in l for _ in range((m&t).bit_count())]
    put(d,15*k+1-sum((x&m).bit_count() for x in fixed))
 for t in [0,*sorted({u for u in pos if u.bit_count()<=2})]:
  k=t.bit_count()
  for j in range(1,min(3-k,tail)+1):
   aa={i:comb(4-y.bit_count(),j) for i,y in enumerate(tr) if t&y==t and 4-y.bit_count()>=j}
   put(aa,(0,16,6,2)[j+k]*comb(tail,j))
 if actual and tail:lower({i:4-t.bit_count() for i,t in enumerate(tr)},6*tail)
 caps=[hist[t] for t in tr]
 return fixed,tr,sorted(rows.items()),caps
def run(c,n,extra=(),ban=frozenset(),proof=None,actual=False):
 f,t,cs,cap=model(c,n,extra,ban,actual)
 u,cert,primal=opt(t,cs,cap,proof)
 return len(f)+u,cert
def orbit_trace(c,n):
 star=list(map(int,(HERE.parent/'stars/eligible_15.txt').read_text().splitlines()[c].split()))
 k=max(star).bit_length();groups=list(autos(star));out=[];rest=set()
 for t in range(1<<k):
  if 0<=4-t.bit_count()<=n-k-1:rest.add(t)
 while rest:
  a=min(rest);orb=sorted({sum(1<<p[j] for j in range(k) if a>>j&1) for p in groups});assert set(orb)<=rest;rest-=set(orb)
  z=a|sum(1<<j for j in range(k+1,k+5-a.bit_count()))
  out.append((orb,z))
 return out
def main(c,n,check,full):
 f=HERE/f'global15-{c}-{n}.json';old=json.loads(f.read_text()) if check else {}
 start,pr=run(c,n,proof=old.get('initial',[0,None])[1]);print('base',c,n,start,flush=True)
 if start<57:
  info=dict(initial=[start,pr],tests=[],final=[start,pr])
  if check:assert info==old
  else:f.write_text(json.dumps(info,separators=(',',':'))+'\n')
  return
 if not full:return
 entries=[];ban=set()
 for orb,x in orbit_trace(c,n):
  proof=old['tests'][len(entries)][2] if check else None
  u,y=run(c,n,(x,),proof=proof);entries.append([x,u,y])
  if u<57:ban.update(orb)
  print('external',c,n,x,u,len(ban),flush=True)
 val,y=run(c,n,ban=ban,proof=old.get('final',[0,None])[1]);info=dict(initial=[start,pr],tests=entries,final=[val,y])
 if check:assert info==old
 else:f.write_text(json.dumps(info,separators=(',',':'))+'\n')
 print('RESULT',c,n,'banned',len(ban),'upper',val,flush=True)
if __name__=='__main__':
 for c in map(int,sys.argv[2:]):main(c,18,sys.argv[1]=='check',sys.argv[1]!='base')
