"""Evaluate physical-star Caro–Wei prices on the order-55 degree inventories."""
import sys
from pathlib import Path
import numpy as np
from collections import defaultdict,Counter
from itertools import combinations,product
here=Path(__file__).resolve().parent
source=here.parents[1]/'frontier20261120_push/next/all_links.txt'
cw=((12,6,4,3),(15,5,4,3),(15,5,5,0))

def census():
    data=defaultdict(set)
    with source.open() as inp:
        for l in inp:
            d,*K=map(int,l.split())
            if not 6<=d<=16:continue
            size=max(K).bit_length()
            if size>=18:continue
            t=[sum((f&e).bit_count()==2 for f in K) for e in K]
            if max(t)>3:raise AssertionError(K)
            dis=sum(not(e&f) for e,f in combinations(K,2))
            p=sum(t)//2;w=3*d*d+6*dis-2*p
            row=(w,*(sum(c[k] for k in t) for c in cw),-p)
            for v in range(max(17,size+1),19):data[v,d].add(row)
            assert sum(t)==2*p
    return {k:np.asarray(sorted(rows),dtype='int64') for k,rows in data.items()}

def histograms(v,m):
    def go(d,left,total,H):
        if d==m:
            if total==d*left and left>=1 and (d<16 or left==1):
                yield (*H,left)
            return
        for c in range(left+1):
            n=left-c;t=total-d*c
            if (d+1)*n<=t<=m*n:
                yield from go(d+1,n,t,(*H,c))
    yield from go(6,v,220,())

def run(tab,v,m):
    # Scale price multipliers by four; the zero combination recovers raw moment maximization.
    H=np.asarray(list(histograms(v,m)),dtype='int64')
    rhs=np.array([1560,1560,1560,-96],dtype='int64')
    choices=[(0,0,0,0)]
    for k in range(4):
        for a in (1,2,3,4,6,8,12,16,24,32,48,64):
            c=[0]*4;c[k]=a;choices.append(tuple(c))
    for i,j in combinations(range(4),2):
        for a,b in product((1,2,4,8,16),(1,2,4,8,16)):
            c=[0]*4;c[i]=a;c[j]=b;choices.append(tuple(c))
    prices=np.asarray(choices,dtype='int64');constant=prices@rhs
    group=[]
    for d in range(6,m+1):
        z=tab[v,d]
        group.append((4*z[:,0:1]-z[:,1:]@prices.T).max(axis=0))
    G=np.stack(group);best=[];indices=[]
    for i in range(0,len(H),4000):
        vls=H[i:i+4000]@G+constant
        best.extend(vls.min(axis=1));indices.extend(vls.argmin(axis=1))
    best=np.asarray(best);raw=H@G[:,0]
    def edge_floor(w):return (4*6*55*56-w+47)//48
    E=edge_floor(best);E0=edge_floor(raw)
    deg=np.arange(6,m+1,dtype='int64')
    plane=(4*55*56+4*32+H@(deg%2)-3*(H@(deg*deg))+7)//8
    improved=np.maximum(E,plane)
    with (here/f'caro_55_{v}_{m}.txt').open('w') as f:
        for h,e,e0,flat,i in zip(H,improved,E0,plane,indices):
            print(*h,'|',e0,e,flat,*choices[i],file=f)
    print('sites',v,'max',m,'histograms',len(H),'raw uniform upper strict',int((E0>544).sum()),
          'CW+triple upper strict',int((improved>544).sum()),'new versus raw',int(((improved>544)&(E0<=544)).sum()),
          'strictly better E floor',int((improved>E0).sum()),'global floors',int(E0.min()),int(improved.min()),flush=True)
if __name__=='__main__':
    t=census()
    for v,m in ((17,15),(18,15),(18,16)):run(t,v,m)
