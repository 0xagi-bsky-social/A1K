"""Close compatible two-ended incidence systems by a signed integer inequality."""
import json
from collections import Counter,defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

here=Path(__file__).resolve().parent
rows=[]
for line in (here/'six_pairs.txt').open():
    d,h,w,*tags=map(int,line.split());rows.append((d,h,w,tags))

def groups(H):
    hh=H.count(14);out=defaultdict(dict)
    for d,h,w,tags in rows:
        if d not in H or h>=0 and h!=hh:continue
        if h==-1:
            vals=tuple(sorted(Counter((d,t) for t in tags).items()))
        else:
            vals=tuple(sorted(Counter([(14,t)for t in tags[:h]]+[(15,t)for t in tags[h:]]).items()))
        key=tuple(sorted((k,(v if h!=-1 else -v))for k,v in vals))
        block=out[d];block[key]=max(block.get(key,0),w)
    return out

def work(H,number):
    opts=groups(H);ds=sorted(set(H));names=sorted({k for d in ds for key in opts[d] for k,_ in key})
    if any(not opts[d] for d in ds):return {'empty':[d for d in ds if not opts[d]]}
    ids={x:i for i,x in enumerate(names)};L=len(names);I=[];J=[];V=[];W=[];blocks={};cnt=0
    for j,d in enumerate(ds):
        start=cnt
        for key,w in opts[d].items():
            for k,v in key:I.append(cnt);J.append(ids[k]);V.append(v)
            I.append(cnt);J.append(L+j);V.append(1);W.append(w);cnt+=1
        blocks[d]=slice(start,cnt)
    A=coo_matrix((V,(I,J)),shape=(cnt,L+len(ds))).tocsr();W=np.array(W,dtype='int64')
    target=np.r_[np.zeros(L),[H.count(d) for d in ds]]
    res=linprog(target,A_ub=-A,b_ub=-W,bounds=[(-10000,10000)]*len(target),method='highs')
    assert res.success,res.message
    p=np.rint(10**6*res.x[:L]).astype('int64')
    amounts=10**6*W-A[:,:L]@p
    bound=sum(H.count(d)*int(amounts[blocks[d]].max()) for d in ds)
    print('spectrum',number,H,'point weight numerator',bound,'threshold',11952*10**6,
          'closed',bound<11952*10**6,'point domains',{d:len(opts[d]) for d in ds},flush=True)
    return {'scale':10**6,'H':H,'bound':bound,'prices':[[*k,int(v)]for k,v in zip(names,p) if v]}
if __name__=='__main__':
    records=[work(list(map(int,l.split())),i) for i,l in enumerate((here/'six_18.txt').open())]
    (here/'six_prices.json').write_text(json.dumps(records)+'\n')
