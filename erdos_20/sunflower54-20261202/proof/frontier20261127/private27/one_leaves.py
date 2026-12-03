"""Fix the actual mate column and use the disjoint-pair gain from privatizing that row."""
import json,sys
from collections import Counter
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from one_transport import p,systems
from one_matrix import matrix
from twin_transport import coords,code
def main(mode,only):
    jobs=systems();a=np.loadtxt(p/'one_ordinary.txt',dtype='int64');b=np.loadtxt(p/'one_mate.txt',dtype='int64');rows=np.vstack((a,b));tag=np.arange(len(rows))>=len(a)
    h=rows[:,:7];ports=[h[:,r]@np.array([1,32,1024])+32768*(rows[:,10+j]+tag.astype('int64')*(1<<35)) for j,r in enumerate(coords)]
    sources=sorted(p.glob('one_transport_*jsonl'))
    todo=sorted({i for src in sources for i,v in map(json.loads,src.open()) if v[0]=='open'})
    if only:todo=[int(z) for z in only]
    path=p/'single_leaf_records.jsonl';saved={tuple(k):v for k,v in map(json.loads,path.open())} if path.exists() else {};total=Counter()
    for i in todo:
        c,L=jobs[i];size={7:2};keep=rows[:,7]<=L
        for j,(_,w,vs) in enumerate(c):
            keep&=np.isin(ports[j],[0,*set(map(code,vs))])
            for t,g in enumerate(coords[j]):size[g]=sum(v[t] for v in vs)//(4-g.bit_count())
        size[0]=55-sum(size.values());keep&=(h<=np.array([size[j] for j in range(7)])).all(axis=1)
        if size[0]>=19:keep&=h[:,0]<=11
        md=max(s[0] for s in c)
        if md>=16:keep&=(h.sum(axis=1)+tag)<=(14 if md==18 else 15)
        r=rows[keep];t=tag[keep];ids=np.arange(len(rows))[keep]
        m=matrix(c,L,(r[:,:7],r[:,7],r[:,8],r[:,9],[z[keep] for z in ports]),single=t.astype('int64'),shore=r[:,13:16])
        if m is None or not t.any() or t.all():
            rec=['empty'];key=(i,-1)
            if mode=='check':assert saved[key]==rec
            elif key not in saved:
                with path.open('a') as out:print(json.dumps([key,rec],separators=(',',':')),file=out)
            print(i,'no admissible mate/ordinary columns',flush=True);continue
        A,rhs,e=m;assert len(A)==len(t)
        A[:,e+1]+=12*r[:,0]*t;rhs[e+1]-=12
        ordinary=A[~t];counts=Counter()
        for j in np.flatnonzero(t):
            key=(i,int(ids[j])-len(a));rec=['open'];y=None;sub=rhs-A[j]
            if mode=='check':
                if saved[key][0]=='strict':y=np.array(saved[key][1],dtype='int64')
            elif key in saved:
                counts[saved[key][0]]+=1;continue
            else:
                s=linprog(sub,A_ub=-csr_matrix(ordinary),b_ub=np.zeros(len(ordinary)),bounds=[(-1,1)]*e+[(0,1)]*(len(rhs)-e),method='highs-ds',options={'threads':1,'time_limit':12})
                if s.success and s.fun<-1e-6:y=np.rint(s.x*10**6).astype('int64')
            if y is not None:
                assert (y[e:]>=0).all() and np.max(abs(y))<=10**6
                gap=22*int((ordinary@y).min())-int(sub@y)
                if gap>0:rec=['strict',y.tolist(),gap]
            if mode=='check':assert rec==saved[key]
            else:
                with path.open('a') as out:print(json.dumps([key,rec],separators=(',',':')),file=out)
            counts[rec[0]]+=1
        total.update(counts);print('system',i,'central degrees',[x[0] for x in c],'ordinary columns',len(ordinary),'fixed mate cases',dict(counts),flush=True)
    print('finished open systems',len(todo),dict(total),flush=True)
if __name__=='__main__':main(sys.argv[1],sys.argv[2:])
