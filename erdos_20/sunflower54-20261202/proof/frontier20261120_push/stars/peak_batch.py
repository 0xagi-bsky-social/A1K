"""Compile, solve and independently recost each sparse scale-one separator on the exact matrix."""
from collections import Counter
from ctypes import CDLL,POINTER,c_int,c_int8,c_int32
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json,sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix,hstack
H=Path(__file__).resolve().parent
def reconstruct(lib,ds,f,tight=False,board=16,max_degree=16,shore=False,profile=None,dis_limit=None):
    ffi=np.ctypeslib.as_array;arg=c_int*len(f);degrees=c_int*4
    generator=lib.generateTight if tight else lib.generateN
    if profile is not None:
        rest=sorted(profile)
        assert len(rest)==board and sum(rest)==228 and max(rest)==max_degree
        for degree in ds:rest.remove(degree)
        maker=lib.generateDis18 if dis_limit==18 else lib.generateNo20Board if tight else lib.generateProfile
        n=maker(arg(*f),len(f),degrees(*ds),board,max_degree,(c_int*len(rest))(*rest),int(shore))
    elif dis_limit==18:
        assert board==17 and all(8<=d<=max_degree for d in ds)
        n=lib.generateDis18(arg(*f),len(f),degrees(*ds),board,max_degree,None,int(shore))
    elif tight and board!=16:
        assert board in (17,18) and all(d<=max_degree for d in ds)
        n=lib.generateNo20Board(arg(*f),len(f),degrees(*ds),board,max_degree,None,int(shore))
    elif shore:
        assert not tight and board in (17,18) and all(d<=max_degree for d in ds)
        n=lib.generateShore(arg(*f),len(f),degrees(*ds),board,max_degree)
    elif (board,max_degree)==(16,16):
        n=generator(arg(*f),len(f),degrees(*ds))
    else:
        assert not tight and all(d<=max_degree for d in ds)
        n=lib.generateBoard(arg(*f),len(f),degrees(*ds),board,max_degree)
    m=lib.nrows();assert n>=0
    A=csc_matrix(ffi(lib.coefficients(),shape=(m*n,)).reshape(m,n),dtype=np.int64)
    b=np.array(ffi(lib.bounds(),shape=(m,)),dtype=np.int64)
    caps=np.array(ffi(lib.ceilings(),shape=(n,)),dtype=np.int64)
    return A,b,caps
def find_price(A,b,caps):
    m,n=A.shape
    lp=hstack((A,csc_matrix((-b).reshape(-1,1))),format='csc')
    sol=linprog([0]*n+[-1],A_ub=lp,b_ub=np.zeros(m),bounds=np.column_stack((np.zeros(n+1),np.r_[caps,1])),method='highs-ds')
    if not sol.success or sol.x[-1]>.9:return None
    for scale in (10**6,10**8):
        y=np.maximum(0,np.rint(-sol.ineqlin.marginals*scale)).astype(np.int64)
        cert=[scale,[[int(t),int(y[t])] for t in np.flatnonzero(y)]]
        if check_price(A,b,caps,cert):return cert
    return None
def check_price(A,b,caps,c):
    scale,ij=c;m,n=A.shape
    assert scale>0 and all(0<=i<m and w>=0 for i,w in ij)
    # Certify that every vector product below is within signed 64-bit range.
    wsum=sum(w for _,w in ij);maxa=max(1,int(abs(A.data).max())) if A.nnz else 1
    assert (wsum*(maxa*sum(map(int,caps))+int(abs(b).max()))+scale)<2**62
    y=np.zeros(m,dtype=np.int64)
    for i,w in ij:y[i]+=w
    cost=int(np.maximum(-(A.T@y),0)@caps)+max(0,scale+int(b@y))
    return cost<scale
def drive(lo,hi,read):
    out=H/f'peak_batch_{lo}_{hi}.jsonl'
    prev={(i,j):cert for i,j,cert in map(json.loads,out.read_text().splitlines())} if out.is_file() else {}
    with TemporaryDirectory() as tmp:
        name=Path(tmp)/'matrix.so'
        run(['c++','-std=c++20','-O3','-shared','-fPIC',H/'peak_matrix.cpp','-o',name],check=True)
        lib=CDLL(str(name));lib.coefficients.restype=POINTER(c_int8);lib.bounds.restype=lib.ceilings.restype=POINTER(c_int32)
        opened=[];nt=0;keys=set()
        for line in (H/'site16_all_roots.txt').read_text().splitlines()[1:]:
            i,j,*data=map(int,line.split())
            if not lo<=i<hi:continue
            nt+=1;keys.add((i,j));ds=data[:4];f=data[9:]
            if (i,j) not in prev or read:
                A,b,caps=reconstruct(lib,ds,f)
                if read:
                    cert=prev[i,j]
                    if cert is not None:assert check_price(A,b,caps,cert)
                else:
                    cert=find_price(A,b,caps);prev[i,j]=cert
                    with out.open('a') as dest:dest.write(json.dumps([i,j,cert],separators=(',',':'))+'\n')
            if prev[i,j] is None:opened.append((i,j))
            if nt%250==0:print('through',i,j,'instances',nt,'uncertified',len(opened),flush=True)
        assert set(prev)==keys
        print('complete',lo,hi,nt,'uncertified',len(opened),opened[:12],flush=True)
if __name__=='__main__':drive(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]=='check')
