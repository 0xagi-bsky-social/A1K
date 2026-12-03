"""Transfer singleton-fibre credit and exact codegree incidences from low sites to high stars."""
from collections import Counter
from ctypes import POINTER
from pathlib import Path
import json,sys
O=Path(__file__).resolve().parent;Q=O.parent/'next';sys.path.insert(0,str(O.parent/'extern'))
from clp_price import create,destroy,load,log,optimal,solve,dual,D,I
import numpy as np

def data():
    tok=[tuple(map(int,r.split()))for r in (Q/'tokens.txt').read_text().splitlines()];stars=set()
    for l in (Q/'stars.txt').read_text().splitlines():
        d,span,w,*t=map(int,l.split());stars.add((d,w,tuple(t)))
    props=[]
    for d,*signature in tok:
        H=sum(v//4 for v in signature);E=sum(v%4 for v in signature);s=d-1-H-E;assert 0<=s<=10
        c=tuple(1+v%4+H-v//4 for v in signature);B=3*d+3*s-H;props.append((d,c,B))
    assert all(sum(props[v][2]for v in t)==w for d,w,t in stars)
    return tok,sorted(stars),props

def model(maxdegree):
    tok,stars,props=data();labels={}
    def key(*s):return labels.setdefault(s,len(labels))
    incid=key('all incidences');trans={(m,c):key('incidence',m,c)for m in range(1,7)for c in range(1,7)};eq=len(labels);private=key('private fibers');high=key('degree 19 or 20');moment=key('moment');credits={m:key('low row credit',m)for m in range(1,7)};supply={j:key('actual high token',j)for j,(d,c,B)in enumerate(props)if 7<=d<=maxdegree};cols=[];ubs=[];objective=[]
    def add(v,h,obj=0):cols.append(v);ubs.append(h);objective.append(obj)
    for d,w,t in stars:
        if d>maxdegree:continue
        v=[(incid,d),(private,int(d==1)),(high,int(d>=19)),(moment,-w)]
        if d<=6:
            q=Counter(c for j in t for c in props[j][1]);v.extend((trans[d,c],z)for c,z in q.items());v.append((credits[d],222*d-w))
        else:v.extend((supply[j],-k)for j,k in Counter(t).items())
        add(v,min(224//d,2 if d==1 else 1 if d>=19 else 224),1)
    peak={d:max(q for k,_,q in props if k<=d)for d in range(1,21)}
    lowpeak={(d,c):max((q for k,cs,q in props if k==d and c in cs),default=-999)for d in range(1,7)for c in range(1,7)}
    for j,(d,cs,B) in enumerate(props):
        if not(7<=d<=maxdegree):continue
        for m in range(1,7):
            for c in set(cs):
                if d>=19:other=2*peak[17]
                elif d==18:other=2*peak[18]
                elif maxdegree>=19:other=max(2*peak[18],peak[maxdegree]+peak[17])
                else:other=2*peak[maxdegree]
                if c<=m+d-13 and B+lowpeak[m,c]+other>=222:add([(supply[j],1),(trans[m,c],-1),(credits[m],-B)],d if d>=19 else 168)
    b=np.zeros(len(labels),dtype=np.int64);b[incid]=224;b[private]=2;b[high]=1;b[moment]=-12432
    return labels,cols,ubs,objective,b,eq

def main():
    maximum=int(sys.argv[1]);L,C,U,J,b,eq=model(maximum);pre=[0];ix=[];val=[]
    for col in C:
        for k,g in col:
            if g:ix.append(k);val.append(g)
        pre.append(len(ix))
    N=len(L);args=tuple(np.array(z,dtype=t)for z,t in[(pre,np.int32),(ix,np.int32),(val,float),([0.]*len(C),float),(U,float),([-v for v in J],float),(np.r_[b[:eq],np.full(N-eq,-1.e50)],float),(b,float)])
    M=create()
    try:
        log(M,0);load(M,len(C),N,*[a.ctypes.data_as(POINTER(I if j<2 else D))for j,a in enumerate(args)]);solve(M,0);assert optimal(M);raw=dual(M);d=10**10;y=[round(-raw[j]*d)if j<eq else max(0,round(-raw[j]*d))for j in range(N)]
    finally:destroy(M)
    cost=sum(int(q)*x for q,x in zip(b,y))+sum(h*max(0,o*d-sum(y[j]*v for j,v in c))for c,h,o in zip(C,U,J));p=O/f'marked_{maximum}_price.json';p.write_text(json.dumps([cost,d,[(j,c)for j,c in enumerate(y)if c]],separators=(',',':'))+'\n');print('equations/inequalities',N,'columns',len(C),'support upper',cost,d,cost/d,flush=True)
if __name__=='__main__':main()
