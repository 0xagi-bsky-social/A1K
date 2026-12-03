"""Verify every conditional Hungarian deletion maximum by a separate assignment solver."""
from pathlib import Path
from subprocess import check_output
import numpy as np
from scipy.optimize import linear_sum_assignment
p=Path(__file__).resolve().parent;rng=np.random.default_rng(62002);tasks=[];outputs=[]
for rep in range(120):
 k=1+rep%18;a=np.r_[np.arange(k),rng.integers(k,size=18-k)];d=rng.integers(10,size=18);mx=rng.integers(-120,1550,(k,10));mx[rng.random((k,10))<.34]=-100000;c=np.bincount(a,minlength=k);h=np.bincount(d,minlength=10);M=mx[a[:,None],d[None,:]]
 def opt(z):
  i,j=linear_sum_assignment(z,maximize=True);return int(z[i,j].sum())
 out=[opt(M)];
 for x in range(k):
  for y in range(10):
   if h[y]:out.append(opt(np.delete(np.delete(M,np.flatnonzero(a==x)[0],0),np.flatnonzero(d==y)[0],1)))
 tasks.append(' '.join(str(i)for i in [k,*c,*h,*mx.flatten()]));outputs.append(out)
r=check_output([p/'replay_assignment'],input='\n'.join(tasks)+'\n',text=True);assert [list(map(int,l.split())) for l in r.splitlines()]==outputs
print('independent integer-valued assignment comparisons',len(tasks),'conditional and unconditional optima',sum(map(len,outputs)))
