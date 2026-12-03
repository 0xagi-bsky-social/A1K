"""55-vertex triangle-free saturation when at most one actual row has only eighteen neighbors."""
from pathlib import Path
from itertools import product
from collections import Counter
import sys,json
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parents[1]/'frontier20261127/cycle'))
from vega_models import graph,inverse
def solve(A,k):
 inv=inverse(A);M=[[int(x*k) for x in row] for row in inv]
 assert [[sum(a*b for a,b in zip(r,c)) for c in zip(*M)] for r in A]==[[k*int(i==j) for j in range(len(A))] for i in range(len(A))]
 w=list(map(sum,M));assert min(w)>0 and sum(w)==3*k-1
 ans=[]
 for low in [-1,*range(len(w))]:
  target=19-2*k+(w[low] if low>=0 else 0)
  if target<0:continue
  rhs=[19*x-(r[low] if low>=0 else 0) for x,r in zip(w,M)];ids=[j for j in range(len(w))if j!=low]
  def choose(start,S,rem):
   if rem==0:
    b=[(c+sum(r[j] for j in S))for c,r in zip(rhs,M)]
    if any(x<=0 or x%k for x in b):return
    b=[x//k for x in b]
    if low>=0 and b[low]!=1:return
    actual=[sum(x*y for x,y in zip(r,b)) for r in A]
    assert sum(b)==55 and actual==[19+int(j in S)-int(j==low) for j in range(len(w))]
    ans.append(b);return
   for i in range(start,len(ids)):
    j=ids[i]
    if w[j]<=rem:choose(i+1,S+[j],rem-w[j])
  choose(0,[],target)
 return ans
def dihedral(B):
 n=len(B);return min(tuple(B[(i+s*j)%n] for j in range(n)) for i in range(n) for s in (1,-1))
data=[]
for i in (2,3):
 for mu,nu in product(range(2),repeat=2):
  k=9*i-6-mu-nu
  if k>19:continue
  A=graph(i,mu,nu);L=solve(A,k)
  print('vega',i,mu,nu,'n',len(A),'k',k,'models',len(L),flush=True);data.append([[i,mu,nu],A,L])
(p/'models.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
