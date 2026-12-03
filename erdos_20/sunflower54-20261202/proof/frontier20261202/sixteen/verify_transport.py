"""Integer verification of the exterior-pair certificate with arbitrary-precision scalar sums."""
import sys
import numpy as np
from mate_transport import run
from row_consistency import here,load_root

def replay(i,co=3):
    cap=11;mode='holes'
    E,b,U,rhs,w,ub,base=run(i,cap,co,mode,True)
    proof=np.load(here/f'mate_transport_{i}_c{cap}_k{co}_{mode}.npz')
    E=E.tocsc();U=U.tocsc();p=list(map(int,proof['p']));q=list(map(int,proof['q']))
    assert len(p)==E.shape[0] and len(q)==U.shape[0] and min(q)>=0
    unit=int(proof['scale']);score=unit*base+sum(x*int(y) for x,y in zip(p,b))+sum(x*int(y) for x,y in zip(q,rhs))
    for j,value in enumerate(w):
        adj=0
        for A,price in ((E,p),(U,q)):
            for t in range(A.indptr[j],A.indptr[j+1]):
                a=A.data[t];assert float(a).is_integer();adj+=price[A.indices[t]]*int(a)
        score+=int(ub[j])*max(0,unit*int(value)-adj)
    assert score==int(proof['upper']) and score<18480*unit
    print('replay',i,'upper',score,'scale',unit,'threshold',18480*unit,flush=True)
    load_root.cache_clear()
if __name__=='__main__':
    for x in sys.argv[1:]:replay(int(x))
