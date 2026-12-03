"""Reconcile all 49 placements and independently exhibit a sunflower in every last pair."""
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations,permutations
from pathlib import Path
p=Path(__file__).resolve().parent;six=p.parent/'sixteen';cat=p.parents[1]/'frontier20261120_push/next/all_links.txt'
k7=[];k16=[]
for line in cat.open():
 n,*row=map(int,line.split())
 if n in (7,16):(k7 if n==7 else k16).append(tuple(row))
rows=k16[32];assert sorted(rows)==sorted((r&~3)|((r&1)<<1)|((r&2)>>1) for r in rows)
F={(r,i)for r in (23,24,32)for i,l in enumerate((six/f'seven_tail_{r}.txt').open())};assert len(F)==49
initial=[tuple(map(int,l.split()))for l in (p/'seven_relaxed16_cases.txt').open()];assert len(initial)==len(F) and {(r,i)for r,i,*_ in initial}==F
step1={(r,i)for r,i,status,n,c in initial if status};assert step1=={(32,i)for i in range(23)}
step2={(int(z[0]),int(z[1]))for l in (p/'low_color16.log').open()if(z:=l.split())[2]=='open'}&step1;assert len(step2)==9
counts=[tuple(map(int,l.split()))for l in(p/'word_lift16_all.counts').open()];assert {(32,k)for k,*_ in counts}==step2 and len(counts)==9
# Recover the older seven-prices table by forgetting the detailed coordinate labeling.
prices={};full=Counter()
for line in (p/'seven_words16.txt').open():
 a=list(map(int,line.split()));j,r,v,highest,span=a[:5];i=5;hist=Counter()
 for t in range(span):
  d=a[i];i+=1;end=a.index(0,i);w=a[i:end];assert w==sorted(w)and w and all(u//4096==d for u in w);hist[d]+=1;i=end+1
 assert i==len(a)-1 and hist[16]==1 and 0<=highest<span
 key=(j,r,v,*(hist[d]for d in range(12,17)));prices[key]=max(prices.get(key,-10**9),a[-1]);full[r]+=1
old={}
for line in (six/'seven_sorted_prices.txt').open():
 *key,score=map(int,line.split());
 if key[1]==32:old[tuple(key)]=score
assert prices==old
# Compare exact retained role-weight records, without the labels, to the independently checked two-mark catalogue.
standard=defaultdict(list)
for line in (six/'roles55.txt').open():
 mode,key,d,w,a,b=map(int,line.split());
 if mode==0:standard[key,d].append((w,a,b))
for line in (p/'word_marks16.txt').open():
 tag,key,d,w,a,b=map(int,line.split());assert any(w<=x and a<=y and b<=z for x,y,z in standard[key,d])
B=defaultdict(set);observed=Counter();lim=1<<17
for line in (p/'word_lift16_all.live').open():
 k,m,j,u,*image=map(int,line.split());assert (32,k)in step2 and m&3==3 and image[u]==17
 assert len(set(image))==len(image)and all(t==17 or not(m>>t&1)for t in image)
 edges=frozenset(frozenset(image[t] for t in range(len(image)) if e>>t&1)for e in k7[j]);assert len(edges)==7
 B[k,m].add(edges);observed[k]+=1
assert all(observed[k]==n for k,*middle,n in counts)
assert set(observed)=={16,17};base={frozenset([17,*[s for s in range(17)if e>>s&1]])for e in rows}
assert all(root==32 for root,k in step2);hits=Counter();digest=sha256();witnessCount=Counter();written=0
for (k,m),first in sorted(B.items()):
 free=[s for s in range(12,17)if not(m>>s&1)];second=set()
 for perm in permutations(free):
  move=dict(zip(free,perm));second.update(frozenset(frozenset(move.get(v,v)for v in e)for e in h)for h in first)
 assert len(first)==16 and len(second)==48
 def canon(h):return tuple(sorted(tuple(sorted(e))for e in h))
 for a in sorted(first,key=canon):
  for b in sorted(second,key=canon):
   f=base|{e|{0}for e in a}|{e|{1}for e in b};assert len(f)==26
   # A direct set-equality witness, found independently of the fast grouped predicate.
   def choose(h):
    for x in sorted(h,key=lambda e:tuple(sorted(e))):
     yield x
   # Try the independently dominant mixed pattern first, then all triples if necessary.
   witness=next(((x,y,z)for x in choose({e|{0}for e in a}-base)for y in choose({e|{1}for e in b}-base)for z in choose(base)if x&y==x&z==y&z),None)
   if witness is None:witness=next(((x,y,z)for x,y,z in combinations(choose(f),3)if x&y==x&z==y&z),None)
   assert witness and len(set(witness))==3
   x,y,z=witness;assert x&y==x&z and y&z==x&y;witnessCount[len(x&y)]+=1;hits[k,m]+=1
   digest.update(repr((k,m,canon(a),canon(b),canon(witness))).encode()+b'\n');written+=1
assert len(hits)==18 and set(hits.values())=={768} and written==13824
print('49 initial placements; 26 rejected by relaxed reciprocal rows; 14 by independent low-site capacity; 9 sent to complete marking')
print('Recovered all',len(old),'root-32 price maxima from',full[32],'detailed complete marked assignments')
print('Nine placement lifts',sum(x[2]for x in counts),'raw physical embeddings;',sum(observed.values()),'labeled embeddings surviving in two cases')
print('Direct three-sunflower witnesses',written,'in 26 mandatory sets; by core size',dict(sorted(witnessCount.items())),'stream SHA-256',digest.hexdigest())
