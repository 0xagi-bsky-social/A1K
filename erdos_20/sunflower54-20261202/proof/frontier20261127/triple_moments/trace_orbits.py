"""Couple all sixteen local trace cells to global row-triple and point-link orbits."""
from collections import Counter
from itertools import permutations,product
from pathlib import Path
import sys
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from johnson import setup
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'support26'))
from corner_support import T,build,d

def export(n,m,v):
    flag=56 if m==17 else 55
    _,rows=build(n,m,9,0,v,flag,True)
    low=8 if n==56 else (9 if m==14 else 6)
    rows=rows[d[rows].min(1)>=low]
    rows.astype('<u2').tofile(here/f'rows_{n}_{m}_{v}.bin')
    print('cartesian rows',len(rows),flush=True)

def profiles(n,m,v,keys):
    cells=np.fromfile(here/f'cells_{n}_{m}_{v}.bin',dtype='uint8').reshape(-1,16).astype('int32')
    assert (cells.sum(1)==n).all()
    # Given a center A, count all ordered B,C by a=|AB|, b=|AC|, h=|ABC|.
    cuts=sorted({(a.bit_count(),b.bit_count(),(a&b).bit_count()) for a,b in product(range(16),repeat=2) if a.bit_count()<=b.bit_count()})
    cols=[];target=np.zeros((len(cuts),len(keys)),dtype='int32')
    for j,(i,k,h) in enumerate(cuts):
        val=np.zeros(len(cells),dtype='int32')
        for a,b in product(range(16),repeat=2):
            if (a.bit_count(),b.bit_count(),(a&b).bit_count())==(i,k,h):val+=cells[:,a]*cells[:,b]
        cols.append(val)
        for z,(x,y,t,r) in enumerate(keys):
            target[j,z]=n*sum(u==i and v==k and r==h for u,v,_ in permutations((x,y,t)))
    # Feature equality: 6 * sum_A cells-products = n * sum_orbit m * U.
    vals=np.vstack(cols)
    _,sel=np.unique(vals.T,axis=0,return_index=True)
    return vals[:,sel],target,cells[sel,0]

def solve(n,m,v):
    base,b,C,h,bds,cost,psd,L,keys=setup(v,n,m,False)
    feat,target,g=profiles(n,m,v,keys);nfeat=feat.shape[0];nr=len(g)
    need=[k for k in keys if k[3]];inds=[keys.index(k) for k in need]
    byCode={(((p*5+q)*5+t)*5+r):i for i,(p,q,t,r) in enumerate(need)}
    # Whole physical link counts, with all three rows allowed to coincide.
    links=set();low=8 if n==56 else 9 if m==14 else 6
    for line in (here/'whole_stars.txt').open():
        k,s,z,*vects=map(int,line.split())
        if k<low or k>m or s>=v or (m==17 and (k==15 or k==16)):continue
        links.add((k,*vects))
    links=sorted(links);nl=len(links)
    q=len(need);M=L+nl+nr
    A=sparse.lil_matrix((base.shape[0]+q+nfeat+5+(m>=16),M))
    A[:base.shape[0],:L]=base;off=base.shape[0]
    for j,ix in enumerate(inds):A[off+j,ix]=n*keys[ix][3]
    ii=[];jj=[];ww=[]
    for j,entry in enumerate(links):
        for a,amt in zip(entry[1::2],entry[2::2]):ii.append(byCode[a]);jj.append(j);ww.append(-amt)
    A[off:off+q,L:L+nl]=sparse.coo_matrix((ww,(ii,jj)),shape=(q,nl));off+=q
    A[off:off+nfeat,:L]=target;A[off:off+nfeat,L+nl:]=-6*feat;off+=nfeat
    A[off,L:L+nl]=np.ones(nl);A[off+1,L:L+nl]=np.array([x[0] for x in links]);A[off+2,L+nl:]=np.ones(nr)
    A[off+3,:L]=2*cost[:L];A[off+3,L+nl:]=g
    # The distinguished low-degree disjoint-graph row is a cardinality lower bound below.
    if m>=16:A[off+5,L:L+nl]=np.array([x[0]==m for x in links],dtype='int32')
    b=[*b,*([0]*(q+nfeat)),v,4*n,n,0,0,*([1] if m>=16 else [])]
    A=A.tocsr()
    G=sparse.hstack([C,sparse.csr_matrix((C.shape[0],M-L))],format='csr')
    lb=6 if n==55 else 5
    # 2E <= 20*n - 2*lb. At least one graph vertex has degree at most 18.
    edge=sparse.csr_matrix(np.r_[-2*cost[:L],np.zeros(M-L)])
    small=sparse.csr_matrix(np.r_[np.zeros(L+nl),-(g<=18).astype(int)])
    G=sparse.vstack([G,edge,small],format='csr');h=[*h,20*n-2*lb,-1]
    obj=np.r_[cost,np.zeros(nl+nr)];bds=[*bds,*([(0,None)]*(nl+nr))]
    print('case',n,m,v,'point link orbits',nl,'row trace profiles',nr,'global orbits',L,'equations',A.shape[0],flush=True)
    for step in range(12):
        ans=linprog(obj,A_ub=G,b_ub=h,A_eq=A,b_eq=b,bounds=bds,method='highs-ds',options={'threads':1,'time_limit':120})
        print('step',step,'status',ans.status,'max edges',(-ans.fun if ans.success else ''),flush=True)
        if not ans.success:return
        u=ans.x[:L];added=[]
        for mat in psd:
            w,vec=np.linalg.eigh(mat@u)
            for j in np.flatnonzero(w< -1e-9):
                y=np.rint(vec[:,j]*1e5);new=-np.einsum('i,ijk,j->k',y,mat,y);norm=np.max(np.abs(new))
                if norm>0 and new@u>norm*1e-8:added.append(new/norm)
        if not added:return
        G=sparse.vstack([G,sparse.hstack([np.array(added),sparse.csr_matrix((len(added),M-L))])],format='csr')
        h.extend([0]*len(added))
if __name__=='__main__':
    (export if sys.argv[1]=='export' else solve)(*map(int,sys.argv[2:]))
