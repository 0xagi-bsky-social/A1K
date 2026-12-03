"""Test every possible one-row deletion and every nonempty trace, up to tournament isomorphism."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
def regular(r):
 m=2*r+1;edges=list(combinations(range(m),2));L=len(edges);cnt=[0]*m;seen=set();all_count=0;reps=[]
 def go(k,M):
  nonlocal all_count
  if k==L:
   if cnt!=[r]*m:return
   all_count+=1
   if M in seen:return
   E=[(a,b) if M>>l&1 else (b,a) for l,(a,b) in enumerate(edges)]
   def image(pi):
    oriented={(pi[a],pi[b]) for a,b in E};return sum(2**j for j,e in enumerate(edges) if e in oriented)
   orb={image(pi) for pi in permutations(range(m))};seen.update(orb);reps.append((E,len(orb)));return
  a,b=edges[k]
  for i in (a,b):
   if cnt[i]>=r:continue
   cnt[i]+=1;go(k+1,M+((1<<k) if i==a else 0));cnt[i]-=1
 go(0,0);assert len(seen)==all_count;return reps,all_count
def check(r,E,mass):
 m=2*r+1;k=r+2;O=[{b for a,b in E if a==i} for i in range(m)]
 P=[(1<<(2*i))|(1<<(2*i+1)) for i in range(m)]
 H=[];expect={}
 for a,neighbors in enumerate(O):
  I=set(range(m))-{a}-neighbors
  sink=[j for j in neighbors if not O[j]&neighbors];source=[t for t in I if not(I-{t}-O[t])]
  for bits in product([0,1],repeat=r):
   h=P[a]+sum(1<<(2*j+b) for j,b in zip(sorted(neighbors),bits));idx=len(H);H.append(h)
   pred=[]
   if sink:
    T=h&~P[sink[0]];pred=[T]
    if source:pred += [T|1<<(2*source[0]+b) for b in range(2)]
   expect[idx]=set(pred)
 original=set(H);opened={i:set() for i in range(len(H))};pairs=[(x,y,H[x]&H[y]) for x,y in combinations(range(len(H)),2)]
 nontraces=0
 for t in range(1,1<<(2*m)):
  if t.bit_count()>k or t in original:continue
  nontraces+=1
  candidates=None;sub=[h&t for h in H]
  for x,y,C in pairs:
   if sub[x]==C==sub[y]:
    edge={x,y};candidates=edge if candidates is None else candidates&edge
    if not candidates:break
  assert candidates is not None
  for h in candidates:opened[h].add(t)
 assert all(opened[i]==expect[i] for i in opened)
 return {'vertices':m,'labelled_orbit':mass,'rows':len(H),'remaining_traces':nontraces,'options_by_deleted_row':dict(sorted(Counter(map(len,opened.values())).items()))}
for s in sys.argv[1:]:
 r=int(s);out,n=regular(r);tables=[check(r,E,k) for E,k in out]
 print('rank',r+2,'labelled tournaments',n,'classes',len(out),'matched',tables,flush=True)
 (here/f'replacements_r{r}.json').write_text(json.dumps(tables,separators=(',',':'))+'\n')
