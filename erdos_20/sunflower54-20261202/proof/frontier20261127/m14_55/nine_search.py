"""All anchored eight-row stars with bounded maximum-degree multiplicity, matching paired donor corners."""
from collections import defaultdict
from itertools import combinations,permutations,product
from functools import lru_cache
from pathlib import Path
import json,sys
p=Path(__file__).resolve().parent
h=int(sys.argv[1]);cases=json.loads((p/f'nine_marks_{h}.json').read_text())
flags=p.parent/'one14_faces/row_flags.txt';roles=defaultdict(set);pairs=set();lo={};shape_ids={x['root'] for x in cases}
def pack(c0,c1,c2,b,u,t):return ((((c0*32+c1)*32+c2)*90+b)*11+u)*2+t
for l in flags.open():
 head=l.split(' ',2)
 if int(head[0])<9:continue
 d,j,w,n,*v=map(int,l.split())
 if d==9 and j not in shape_ids or 9<d<10:continue
 E=v[::20];U=[sum(not e&y for e in E) for y in E]
 if d==9:lo[j]=[(v[20*i+1],U[i],tuple(v[20*i+2:20*i+5])) for i in range(9)];continue
 sites=defaultdict(list)
 for i,e in enumerate(E):
  xyz=[k for k in range(n) if e>>k&1];bs=v[20*i:20*i+20]
  for k,(pt,a,b) in enumerate(permutations(xyz)):
   t=sum(z!=(e) and z&((1<<a)|(1<<b))==((1<<a)|(1<<b)) for z in E)
   c0,c1,c2=bs[2+k*3:5+k*3];B=bs[1];u=U[i];role=pack(c0,c1,c2,B,u,t)
   roles[d,c0].add((c1,c2,B,u,t,role));sites[pt].append((i,role))
 for pt,states in sites.items():
  c=len(states)//2
  for (i,a),(j,b) in combinations(states,2):
   if i!=j:pairs.add((d,c,min(a,b),max(a,b)))
rules=[tuple(map(int,l.split()[:4])) for l in (p.parent/'structure/opposite_pair_cases.txt').open()]
@lru_cache(None)
def quartet(B,u,colors,D,margin):
 A,Q,C=[roles[d,c] for d,c in zip(D,colors)];cs=defaultdict(list)
 for ac,bc,cw,cu,t,cid in C:cs[ac,bc,t].append((cw,cu,cid))
 out=[]
 for ab,ac,aw,au,t,aid in A:
  if t>margin:continue
  for ba,bc,bw,bu,t2,bid in Q:
   if ab!=ba or t!=t2:continue
   for cw,cu,cid in cs[ac,bc,t]:
    s=B+aw+bw+cw
    if s%6:continue
    g=56-s//6;z=sorted([u,au,bu,cu],reverse=True)
    if not 0<=g<=20 or sum(z[:3])+2*g>60 or g<=19 and sum(z[:3])+2*g>59:continue
    if au+bu+cu+2*g!=60-margin+t:continue
    if z[1]>=8 or z[0]==10 and z[1]>=7:continue
    if any(g==gg and z[0]>=a and z[1]>=b and z[2]>=c for a,b,c,gg in rules):continue
    out.append((aid,bid,cid))
 return tuple(out)
def solve(j,X,H,ns):
 E=X['edges'];n=X['use'];sites=[[t for t in range(n) if e>>t&1] for e in E];roles_at=[];freq={a:sum(a in e for e in sites) for a in range(n)}
 for i,coord in enumerate(sites):
  D=tuple(ns[t] for t in coord);sl=X['slacks'][i]-sum(13-ns[t] for t in coord if t not in H)
  if sl<0:return False,[0],0
  vals=quartet(*lo[j][i],D,sl);roles_at.append(vals)
 sizes=list(map(len,roles_at))
 if not all(sizes):return False,sizes,0
 order=sorted(range(9),key=lambda i:sizes[i]);stack=defaultdict(list);nodes=0
 def dfs(k):
  nonlocal nodes
  if k==9:return True
  i=order[k];vs=sites[i]
  for row in roles_at[i]:
   nodes+=1
   if all((ns[t],freq[t],min(v,w),max(v,w)) in pairs for t,v in zip(vs,row) for w in stack[t]):
    for t,v in zip(vs,row):stack[t].append(v)
    if dfs(k+1):return True
    for t in vs:stack[t].pop()
  return False
 return dfs(0),sizes,nodes
out=[];tests=0;passing=0
for ord,x in enumerate(cases):
 n=x['use'];H=set(x['high']);j=x['root'];high_missing=h-len(H)
 # Actual support at most eighteen and at least seventeen. Any unused labels can be represented as degree zero.
 for q in product(*[([14] if Hflag else list(range(max(10,13-sl),14))) for Hflag,c,sl in x['neighbors']]):
  possible=[b for b in [17,18] if b>n and 0<=high_missing<=b-n-1 and sum(q)+9+9*(b-1-n)+5*high_missing<=220<=sum(q)+9+13*(b-1-n)+high_missing]
  if not possible:continue
  ok,s,steps=solve(j,x,H,q);tests+=1;passing+=ok;out.append((j,ord,possible,q,ok,s,steps))
 print('case',ord,j,'total',tests,'open',passing,flush=True)
(p/f'nine_result_{h}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
