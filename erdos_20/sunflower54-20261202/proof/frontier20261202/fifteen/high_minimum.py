"""Test the upper end of the possible minimum-degree range by whole-star/whole-row integer prices."""
from pathlib import Path
import inspect,json,itertools,sys
import numpy as np
from six_reciprocal_roles import rs,shapes,weight,here
sys.path.insert(0,str(here.parent/'fourteen'))
import prices as original
from scipy.sparse import coo_matrix,csr_matrix,hstack
from scipy.optimize import linprog
v=int(sys.argv[1]);low=int(sys.argv[2]);assert 8<=low<=12
G=16-low;pad=len(rs.T)

def data():
    stars=set()
    for d in range(low,16):
        for K in shapes[d]:
            if max(K).bit_length()>=v:continue
            t=tuple(sorted(t for t,_ in rs.marked(K)))
            stars.add((d,weight(K),*t,*([pad]*(15-d))))
    raw=here.parents[1]/'frontier20261127/triple_moments/cells_55_15_18.bin'
    cells=np.fromfile(raw,dtype=np.uint8).reshape(-1,16).astype(np.int32)
    D=np.stack([cells[:,[(m>>j)&1==1 for m in range(16)]].sum(1)for j in range(4)],axis=1)
    keep=(D>=low).all(1)
    for j in range(4):
        h=2*cells[:,0]+sum(cells[:,1<<u] for u in range(4)if u!=j);keep&=h<=60
        for a in range(j):
            mask=(1<<j)|(1<<a);co=cells[:,[(m&mask)==mask for m in range(16)]].sum(1)
            keep&=(D[:,j]+D[:,a]>=np.maximum(19,16+co))
    cells=cells[keep];D=D[keep];rr=[]
    for i in range(4):
        tags=np.sort(np.stack([cells[:,(1<<i)|(1<<a)]+4*cells[:,15^(1<<a)] for a in range(4)if a!=i],axis=1),axis=1)
        rr.append(np.array([rs.tid[(d,*t)]for d,t in zip(D[:,i],tags)],dtype=np.int32))
    tok=np.sort(np.stack(rr,axis=1),axis=1)
    r=np.unique(np.c_[20-cells[:,0],tok,*(np.sum(D==d,axis=1)for d in range(low,16))],axis=0)
    return pad,np.array(sorted(stars),dtype=np.int32),r.astype(np.int32)

def basis():
    env=dict(original.__dict__,here=here)
    a=inspect.getsource(original.domain).replace('gd-9','gd-'+str(low)).replace('gd[s]-9','gd[s]-'+str(low)).replace('range(9,15)',f'range({low},16)')
    b=inspect.getsource(original.make).replace('np.arange(ns),14','np.arange(ns),15').replace('14*ns','15*ns').replace('s[:,0]-9',f's[:,0]-{low}').replace('np.full(nr,6)',f'np.full(nr,{G})').replace('len(gr),7',f'len(gr),{G+1}')
    c=inspect.getsource(original.separate).replace('range(7)',f'range({G+1})').replace("]*7",f"]*{G+1}").replace('spectrum_prices','high_min_prices')
    exec(a+'\n'+b+'\n'+c,env);return env['domain'],env['separate']
def profiles():
    def go(deg,left,total,arr):
        if deg==15:
            if left>0 and 15*left==total:yield tuple(arr+[left])
            return
        for n in range(left+1):
            need=total-deg*n;remaining=left-n
            if (deg+1)*remaining<=need<=15*remaining:yield from go(deg+1,remaining,need,arr+[n])
    return go(low,v,220,[])
if __name__=='__main__':
    (here/'high_min_prices').mkdir(exist_ok=True);d=data();domain,separate=basis();print('whole stars',len(d[1]),'rows',len(d[2]),flush=True)
    raw=[]
    for h in profiles():
        ds=domain(d,h)
        if ds is None:result=['empty']
        else:result=separate(d,h,ds,v)
        raw.append([h,result]);print(h,result,flush=True)
    (here/f'high_min{v}_{low}.json').write_text(json.dumps(raw)+'\n')
