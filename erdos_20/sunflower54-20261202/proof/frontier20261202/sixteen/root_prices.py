"""Use actual compatible links at each neighbor of the marked sixteen-point."""
import argparse
import json
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog

from coverage import here,base


def root_score(rows,e):
    return 3*len(rows)+sum(3 if not t&e else -1 if (t&e).bit_count()==2 else 0 for t in rows)


def load(root,cap):
    rows=[list(map(int,l.split()[1:])) for l in (base/'all_links.txt').open() if l.startswith('16 ')][root]
    scores=[root_score(rows,e) for e in rows]
    # One separate inequality for each of the three neighbors' observations of
    # the maximum disjoint degree of a row. All use the same actual row score.
    neighbors=[[j for j in range(17) if row>>j&1] for row in rows]
    groups=[]
    with (here/f'options_{root}.txt').open() as f:
        for j in range(17):
            v,n,*indices,number=map(int,next(f).split());assert v==j and len(indices)==n
            table=np.array([[int(t) for t in next(f).split()] for _ in range(number)],dtype='int64')
            if n:table=table[table[:,0]<=cap]
            if not len(table):return [],None,scores
            w=table[:,1];features=np.zeros((len(table),49),dtype='int64')
            features[:,0]=table[:,0]
            for k,e in enumerate(indices):
                idx=1+3*e
                features[:,idx:idx+3]+=table[:,2+2*k,None]
                features[:,idx+neighbors[e].index(j)]-=6*table[:,3+2*k]
            groups.append((features,w))
        assert not f.read()
    target=np.array([204,*[216-s for s in scores for _ in range(3)]],dtype='int64')
    return groups,target,scores


def solve(root,cap,maxiters):
    groups,goal,scores=load(root,cap);W=sum(scores)
    if not groups:
        return {'root':root,'cap':cap,'empty':True}
    this=set();A=[];b=[]
    for j,(features,ws) in enumerate(groups):
        for i in {int(ws.argmax()),int(ws.argmin())}:
            this.add((j,i))
            a=np.zeros(66);a[:49]=features[i];a[49+j]=-1;A.append(a);b.append(-ws[i])
    objective=np.r_[-goal,np.ones(17)]
    best=None
    unit=10000
    for step in range(maxiters):
        result=linprog(objective,A_ub=A,b_ub=b,bounds=[(-200,200),*[(0,150)]*48,*[(None,None)]*17],method='highs')
        assert result.success,result
        exact=np.rint(unit*result.x[:49]).astype('int64')
        ub=unit*W-int(goal@exact)
        violated=[]
        for j,(features,w) in enumerate(groups):
            values=unit*w+features@exact
            ub+=int(values.max())
            if not np.any(values>unit*result.x[49+j]+2*unit/10**6):continue
            for i in np.argsort(-values)[:6]:
                if (j,int(i)) not in this:violated.append((j,int(i)))
        if not best or ub<best['bound']:
            best={'root':root,'cap':cap,'bound':ub,'unit':unit,'prices':exact.tolist(),'round':step}
        if ub<unit*11952 or not violated:break
        for j,i in violated:
            if (j,i) in this:continue
            this.add((j,i));a=np.zeros(66);a[:49]=groups[j][0][i];a[49+j]=-1
            A.append(a);b.append(-groups[j][1][i])
    return best


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('cap',type=int);ap.add_argument('roots',type=int,nargs='*')
    ap.add_argument('--iterations',type=int,default=30)
    args=ap.parse_args()
    for i in args.roots or range(37):
        value=solve(i,args.cap,args.iterations)
        path=here/f'price55_{i}_cap{args.cap}.json';path.write_text(json.dumps(value)+'\n')
        print(i,args.cap,'empty' if 'empty' in value else (value['bound']/value['unit'],value['round']),flush=True)
