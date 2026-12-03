"""Reprice the two-private board using the counts of intersecting pairs inside every trace cell."""
from collections import Counter,defaultdict
from pathlib import Path
from itertools import product
import json,sys
import numpy as np
from scipy.optimize import linprog
from scipy import sparse
from two_transport import systems,p
from two_named import candidates
from twin_transport import coords,code,matrix
from named_twins import physical
from marked_pair import flag

def role_weights():
    result=defaultdict(list)
    for t,h,k,d,idx,l,w,m in json.loads((p/'twin_centers_flags.json').read_text()):
        link=physical(d)[idx];freq=Counter(1<<v for r in link for v in range(r.bit_length()) if r>>v&1)
        groups=defaultdict(set);weight={}
        for r in link:
            for bit in freq:
                if r&bit and freq[bit]==1:groups[r^bit].add(r)
            hits=Counter(r&s for s in link if s!=r)
            weight[r]=3*(d+hits[0])-sum(hits[r^bit] for bit in freq if bit&r)
        assert sum(weight.values())==w
        for base,twins in groups.items():
            if len(twins)!=2:continue
            used=base
            for r in twins:used|=r
            one=base&-base;two=base^one
            for a,b in [(one,two),(two,one)]:
                if (freq[a],freq[b])!=(h,k):continue
                roles=[]
                for bit in freq:
                    if bit&used:continue
                    pairs=[r^bit for r in link if bit&r]
                    counts=Counter(int(bool(q&a))+2*int(bool(q&b)) for q in pairs)
                    roles.append((counts[0],counts[1],counts[2],flag(pairs,a,b)))
                roles=tuple(sorted(roles))
                if roles!=tuple(map(tuple,m)):continue
                bins=[0]*4
                for r in link:bins[int(bool(r&a))+2*int(bool(r&b))]+=weight[r]
                result[d,w,roles].append(bins)
    return {k:np.max(v,axis=0) for k,v in result.items()}

def main(mode):
    jobs=systems();original=candidates(jobs);info=role_weights()
    x=np.loadtxt(p/'outside_shore.txt',dtype='int64')
    cell=np.loadtxt(p/'cell_bounds.txt',dtype='int64')
    def key(row):return tuple(row[:7])+tuple(row[10:13])
    by={tuple(r[:10]):r[10:].reshape(5,7) for r in cell}
    aligned=np.asarray([by[key(r)] for r in x])
    assert (aligned[:,0,0]<=x[:,13]).all() and (aligned[:,1,0]>=x[:,14]).all()
    port=[x[:,q]@np.array([1,32,1024])+32768*x[:,10+j] for j,q in enumerate(coords)]
    ext=(x[:,:7],x[:,7],x[:,8],x[:,9],port)
    ids=sorted({j for j,s,l in original})
    path=p/'cell_transport_records.jsonl'
    stored=dict(map(json.loads,path.open())) if path.exists() else {}
    hist=Counter()
    for i in ids:
        if i in stored and mode=='solve':hist[stored[i][0]]+=1;continue
        centers,left=jobs[i]
        keep=x[:,7]<=left
        size={7:2};cw=np.zeros(8,dtype='int64')
        for j,(d,w,vs) in enumerate(centers):
            cw[7]+=info[centers[j]][3]
            allowed={code(v) for v in vs}|{0}
            keep &= np.isin(port[j],list(allowed))
            for k,g in enumerate(coords[j]):
                n=sum(v[k] for v in vs)//(4-g.bit_count())
                assert size.get(g,n)==n;size[g]=n;cw[g]+=info[centers[j]][k]
        size[0]=55-sum(size.values());sz=np.array([size[g] for g in range(8)])
        keep&=(x[:,:7]<=sz[:7]).all(axis=1)
        if sz[0]>=19:keep&=x[:,0]<=11
        if max(t[0] for t in centers)>=16:keep&=x[:,:7].sum(axis=1)<=15
        # Mirror the core transport's support test. Its rows retain source order.
        part=matrix(centers,left,ext,ordinary=22,sole16=True,shore=x[:,13:16])
        if part is None:rec=['empty']
        else:
            A,b,e=part;sel=aligned[keep];assert len(A)==len(sel)
            extra=[];bounds=[]
            for j in range(7):
                n=sz[j];q=3*n*(n-1)
                extra.extend([sel[:,0,j],-sel[:,1,j],-sel[:,3,j]])
                bounds.extend([q,-q,int(cw[j]-216*n)])
                disjoint=sum(sz[k] for k in range(7) if k!=j and not k&j)
                extra.append(-sel[:,4,j]);bounds.append(-6*n*max(0,int(disjoint)-20+(2 if j==0 else 0)))
            A=np.column_stack((A,*extra));b=np.r_[b,bounds];rec=['open'];y=None
            if mode=='check':
                if stored[i][0]=='strict':y=np.array(stored[i][1],dtype='int64')
            else:
                sol=linprog(b,A_ub=-sparse.csr_matrix(A),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*e+[(0,1)]*(len(b)-e),method='highs-ds',options={'threads':1,'time_limit':12})
                if sol.success and sol.fun<-1e-6:y=np.rint(sol.x*10**6).astype('int64')
            if y is not None:
                assert (y[e:]>=0).all() and np.max(abs(y))<=10**6
                gap=22*int((A@y).min())-int(b@y)
                if gap>0:rec=['strict',y.tolist(),gap]
        if mode=='check':assert rec==stored[i]
        else:
            with path.open('a') as out:print(json.dumps([i,rec],separators=(',',':')),file=out)
        hist[rec[0]]+=1
        if sum(hist.values())%20==0:print(i,dict(hist),flush=True)
    print('complete',len(ids),dict(hist),flush=True)
if __name__=='__main__':main(sys.argv[1])
