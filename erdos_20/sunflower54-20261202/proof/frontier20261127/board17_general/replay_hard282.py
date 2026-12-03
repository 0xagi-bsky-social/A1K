"""Replay the exceptional case with labeled sets, immutable Python integers, and fresh color orders."""
from itertools import combinations
from pathlib import Path
import sys,time
p=Path(__file__).resolve().parent
def search(a,b,index,v=21,size=55):
 line=(p/f'pair_portfolio_{a}_{b}.txt').read_text().splitlines()[index]
 l=list(map(int,line.split()));cut=l.index(-1);m=max(l).bit_length();assert cut==a and len(l)-cut-1==b
 def pts(x):return frozenset(j for j in range(m) if x>>j&1)
 root=frozenset(range(m,m+4));left,right=frozenset({m}),frozenset({m+1})
 fixed=[root,*[pts(n)|left for n in l[:cut]],*[pts(n)|right for n in l[cut+1:]]]
 def flower(x,y,z):return x&y==y&z==x&z
 assert not any(flower(x,y,z) for x,y,z in combinations(fixed,3))
 fixedpairs=[(x,y,x&y) for x,y in combinations(fixed,2)]
 possible=[]
 for t in combinations(range(v),4):
  z=frozenset(t)
  if z in fixed or z&root==left and a==10 or z&root==right and a>=9 and b==8:continue
  if not any(x&z==y&z==w for x,y,w in fixedpairs):possible.append(z)
 n=len(possible);by_pair=[[0]*n for i in range(n)];adj=[0]*n;triplecount=0;paircount=0
 for i,x in enumerate(possible):
  for j in range(i):
   y=possible[j];w=x&y
   if any(x&z==y&z==w for z in fixed):paircount+=1;continue
   adj[i]|=1<<j;adj[j]|=1<<i
 for i,x in enumerate(possible):
  for j in range(i):
   if not(adj[i]>>j&1):continue
   y=possible[j];w=x&y
   for k in indices(adj[i]&adj[j]&((1<<j)-1)):
    z=possible[k]
    if x&z!=w or y&z!=w:continue
    for l,r,q in ((i,j,k),(j,i,k),(i,k,j),(k,i,j),(k,j,i),(j,k,i)):by_pair[l][r]|=1<<q
    triplecount+=1
 need=size-len(fixed);visited=0
 def branch(live,edges,k):
  nonlocal visited
  visited+=1
  if k==0:return True
  if live.bit_count()<k:return False
  colors=[]
  while live:
   cell=live;s=0
   while cell:
    bit=1<<(cell.bit_length()-1);x=bit.bit_length()-1;s|=bit;live^=bit;cell=(cell^bit)&~edges[x]
   colors.append(s)
  if len(colors)<k:return False
  rest=sum(colors)
  for color in range(len(colors)-1,k-2,-1):
   cell=colors[color]
   while cell:
    bit=cell&-cell;x=bit.bit_length()-1;cell^=bit;rest^=bit;new=rest&edges[x]
    if new.bit_count()+1<k:continue
    child={j:edges[j]&~by_pair[j][x] for j in indices(new)}
    if branch(new,child,k-1):return True
  return False
 def iterate_set():return None
 start=time.monotonic();found=branch((1<<n)-1,dict(enumerate(adj)),need)
 print('pair',a,b,'orbit',index,'board',v,'fixed',len(fixed),'optional',n,'bad pairs',paircount,'additional bad triples',triplecount,'search nodes',visited,'target',size,'witness',found,'branch seconds',round(time.monotonic()-start,3),flush=True)
 return found
def indices(bits):
 while bits:
  b=bits&-bits;yield b.bit_length()-1;bits^=b
if __name__=='__main__':raise SystemExit(search(*map(int,sys.argv[1:])))
