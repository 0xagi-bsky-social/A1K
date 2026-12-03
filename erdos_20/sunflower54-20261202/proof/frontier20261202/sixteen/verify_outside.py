"""Replay the dual arithmetic with Python integers and no numerical optimizer."""
from pathlib import Path
import sys
import numpy as np
from outside_lp import run
from row_consistency import here,load_root

def verify(root,cap,co):
    A,b,w,ub,base,S,k,u=run(root,True,cap=cap,co=co,return_model=True)
    proof=np.load(here/f'outside_proof_{root}_c{cap}_k{co}_0.npz')
    p=list(map(int,proof['price']));unit=int(proof['scale'])
    score=sum(a*v for a,v in zip(p,map(int,b)))+unit*base
    A=A.tocsc()
    for j,weight in enumerate(w):
        effect=0
        for t in range(A.indptr[j],A.indptr[j+1]):
            c=A.data[t];assert float(c).is_integer()
            effect+=int(c)*p[A.indices[t]]
        score+=int(ub[j])*max(0,int(weight)*unit-effect)
    assert score==int(proof['upper']) and score<18480*unit
    print(root,cap,co,'strictly below',18480*unit,'integer upper',score,flush=True)
    load_root.cache_clear()
if __name__=='__main__':
    for v in sys.argv[1:]:verify(int(v),11,3)
