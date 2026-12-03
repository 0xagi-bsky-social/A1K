"""Bound support using the complete rows incident to small stars."""
from array import array
from ctypes import POINTER
from pathlib import Path
import json,sys
import numpy as np
from collections import Counter
from marked_support import data,O
from clp_price import create,destroy,load,log,solve,optimal,dual,D,I

def model(maxdegree):
    tok,stars,props=data();eligible={i for i,(d,c,B)in enumerate(props)if d<=maxdegree}
    low=sorted(i for i in eligible if props[i][0]<=6);hi=sorted(eligible-set(low))
    ids={t:i+1 for i,t in enumerate(low+hi)};neq=1+len(low);top=1+len(ids);priv,high,wt,nr=range(top,top+4);rhs=[224]+[0]*len(ids)+[2,1,-12432,56]
    ptr=array('i',[0]);ind=array('i');val=array('i');ub=array('i');obj=array('i')
    def col(terms,upper,profit):
        for a,b in terms:
            if b:ind.append(a);val.append(b)
        ptr.append(len(ind));obj.append(profit);ub.append(upper)
    for d,W,ts in stars:
        if d>maxdegree:continue
        counts=Counter(ts);sign=-1 if d>=7 else 1
        col([(0,d),(priv,int(d==1)),(high,int(d>=19)),(wt,-W)]+[(ids[t],sign*b)for t,b in counts.items()],min(224//d,2 if d==1 else 1 if d>=19 else 224),1)
    raw=np.fromfile(O/'low_56_20.bin',dtype='<u2').reshape(-1,4)
    deg=np.array([r[0]for r in props]);score=np.array([r[2]for r in props])
    raw=raw[deg[raw].max(axis=1)<=maxdegree]
    for r in raw.tolist():
        a,b,c,d=r
        assert max(props[i][0]for i in r)<=maxdegree and sum(props[i][0]<=6 for i in r)==1
        excess=sum(props[i][2]for i in r)-222;assert excess>=0 and excess%6==0
        col([(ids[t],(1 if props[t][0]>=7 else -1)*m)for t,m in Counter(r).items()]+[(wt,excess),(nr,1)],56,0)
    return tuple(np.frombuffer(x,dtype=np.int32)for x in (ptr,ind,val,ub,obj)),np.array(rhs,dtype=np.int64),neq,len(raw)

def runit(cap,check):
    data,rhs,neq,rrows=model(cap);ptr,ind,val,ub,obj=data;fn=O/f'low_bal_{cap}_price.json';n=len(rhs)
    if check:
        ans,den,y=json.loads(fn.read_text());y=dict(y);y=[y.get(i,0)for i in range(n)]
    else:
        m=create()
        try:
            lo=rhs.astype(float);lo[neq:]=-1e50;par=(ptr,ind,val.astype(float),np.zeros(len(ub)),ub.astype(float),-obj.astype(float),lo,rhs.astype(float));log(m,0);load(m,len(ub),n,*[u.ctypes.data_as(POINTER(I if i<2 else D))for i,u in enumerate(par)]);solve(m,0);assert optimal(m);a=dual(m);den=10**10;y=[round(-a[i]*den)if i<neq else max(0,round(-a[i]*den))for i in range(n)]
        finally:destroy(m)
    assert len(y)==n and min(y[neq:])>=0;right=sum(int(t)*q for t,q in zip(rhs,y));tail=0
    for k in range(len(ub)):
        price=sum(y[i]*int(v)for i,v in zip(ind[ptr[k]:ptr[k+1]],val[ptr[k]:ptr[k+1]]));tail+=int(ub[k])*max(0,int(obj[k])*den-price)
    row=[right+tail,den,[(j,t)for j,t in enumerate(y)if t]]
    if check:assert right+tail==ans
    else:fn.write_text(json.dumps(row,separators=(',',':'))+'\n')
    print('degree cap',cap,'low rows',rrows,'stars and rows',len(ub),'right',right,'residuals',tail,'bound',row[0],den,'floor',row[0]//den,flush=True)
if __name__=='__main__':runit(int(sys.argv[1]),len(sys.argv)>2)
