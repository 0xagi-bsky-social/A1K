"""Integer dual bounds for the discrete three-view consistency of every p-row."""
import json
import sys
from itertools import accumulate
import numpy as np
from scipy import sparse
from scipy.optimize._highspy import _core
from row_consistency import trial,all_roots,weight,here

def build(root,cap):
    result=trial(root,cap,True)
    if len(result)!=3:
        print(root,cap,result,flush=True);return
    sites,rows,edgecols=result
    groups=sites+rows;counts=list(map(len,groups))
    offsets=np.array([0,*accumulate(counts)],dtype='int64')
    total=offsets[-1];group_count=len(groups)
    # Column zero prices the fixed aggregate of 204 ordinary point degrees.
    # The other columns apply opposite signs to a site's observation and
    # the row that must realize exactly the same projection.
    I=[np.arange(offsets[17])];J=[np.zeros(offsets[17],dtype='int32')]
    V=[np.concatenate([s[:,0] for s in sites])]
    next_id=1;lookup=[]
    for e,views in enumerate(edgecols):
        for idx,(v,x,y,col) in enumerate(views):
            codes=np.unique(rows[e][:,idx])
            a=np.searchsorted(codes,sites[v][:,col]);b=np.searchsorted(codes,rows[e][:,idx])
            assert np.array_equal(codes[a],sites[v][:,col]) and np.array_equal(codes[b],rows[e][:,idx])
            I.extend([np.arange(offsets[v],offsets[v+1]),np.arange(offsets[17+e],offsets[18+e])])
            J.extend([a+next_id,b+next_id]);V.extend([np.ones(len(a),dtype='int32'),-np.ones(len(b),dtype='int32')])
            lookup.extend((e,v,int(c)) for c in codes);next_id+=len(codes)
    I.append(np.arange(total));J.append(next_id+np.repeat(np.arange(group_count),counts));V.append(-np.ones(total,dtype='int32'))
    A=sparse.coo_matrix((np.concatenate(V),(np.concatenate(I),np.concatenate(J))),shape=(total,next_id+group_count)).tocsr()
    score=np.r_[np.concatenate([s[:,1] for s in sites]),np.zeros(total-offsets[17],dtype='int64')]
    return A,score,offsets,next_id,lookup

def run(root,cap,iters):
    inputs=build(root,cap)
    if not inputs:return
    A,w,off,K,keys=inputs;G=len(off)-1
    W=sum(weight(all_roots()[root],e) for e in all_roots()[root])
    obj=np.r_[-204,np.zeros(K-1),np.ones(G)]
    h=_core._Highs();h.setOptionValue('threads',1);h.setOptionValue('output_flag',False);h.setOptionValue('time_limit',75.0)
    h.setOptionValue('solver','simplex')
    assert h.addCols(K+G,obj,np.r_[ -180,-np.ones(K-1)*24,-np.ones(G)*1e5],
        np.r_[180,np.ones(K-1)*24,np.ones(G)*1e5],0,np.zeros(K+G+1,dtype='int32'),np.empty(0,'int32'),np.empty(0))==_core.HighsStatus.kOk
    chosen=set();unit=10000
    def add(indices):
        z=A[indices]
        assert h.addRows(len(indices),np.full(len(indices),-_core.kHighsInf),-w[indices].astype(float),
                         z.nnz,z.indptr,z.indices,z.data.astype(float))==_core.HighsStatus.kOk
        chosen.update(indices)
    init=[]
    for a,b in zip(off[:-1],off[1:]):
        init.extend(np.linspace(a,b-1,min(12,b-a),dtype='int32'))
        init.append(a+np.argmax(w[a:b]))
    add(sorted(set(init)));best=10**18
    print('root',root,'cap',cap,'profiles',len(w),'incidence symbols',K-1,flush=True)
    for step in range(iters):
        h.run();model=h.getModelStatus()
        if model!=_core.HighsModelStatus.kOptimal:
            print('solver status',model,'round',step,flush=True);break
        vals=np.array(h.getSolution().col_value);p=np.rint(unit*vals[:K]).astype('int64')
        scores=A@np.r_[p,np.zeros(G,dtype='int64')]+unit*w
        upper=unit*W-204*p[0]
        additions=set()
        for j,(a,b) in enumerate(zip(off[:-1],off[1:])):
            block=scores[a:b];upper+=int(block.max())
            num=min(10,b-a)
            if block.max()>unit*vals[K+j]-1:
                additions.update(map(int,a+np.argpartition(-block,num-1)[:num]))
        if upper<best:
            best=upper
            if best<11952*unit:
                rec={'root':root,'cap':cap,'unit':unit,'bound':int(best),'degree_price':int(p[0]),
                     'projections':[[*k,int(v)] for k,v in zip(keys,p[1:]) if v]}
                (here/f'transport_{root}_cap{cap}.json').write_text(json.dumps(rec)+'\n')
        if step%15==0 or best<11952*unit:print('round',step,'restricted',W+h.getObjectiveValue(),'best',best/unit,flush=True)
        additions.difference_update(chosen)
        if not additions or best<11952*unit or W+h.getObjectiveValue()>=11952-1e-7:break
        add(sorted(additions))
    print('decision',root,cap,best,'scale',unit,'strict',best<11952*unit,flush=True)
if __name__=='__main__':
    cap=int(sys.argv[1])
    for v in sys.argv[2:]:run(int(v),cap,100)
