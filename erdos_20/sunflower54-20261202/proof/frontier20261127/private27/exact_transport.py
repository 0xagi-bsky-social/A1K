"""Correlated local incidence and intersection projections of all three center stars."""
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path
import sys,json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from two_transport import p,systems
from refine_keys import eligible
from twin_transport import coords,code,matrix
from cell_transport import role_weights
from named_twins import physical
from marked_pair import flag

def slot(a,b,s):
    a,b=sorted((a,b));return 7+3*(7*a-(a*(a-1))//2+b-a)+s-1

def center_supply():
    bank=defaultdict(list)
    for token,h,k,d,i,loss,W,roles in json.loads((p/'twin_centers_flags.json').read_text()):
        roles=tuple(map(tuple,roles));K=physical(d)[i]
        vertices=Counter(1<<j for q in K for j in range(q.bit_length()) if (1<<j)&q)
        twins=defaultdict(set)
        for r in K:
            for u in vertices:
                if u&r and vertices[u]==1:twins[r^u].add(r)
        for core,R in twins.items():
            if len(R)!=2:continue
            support=core
            for r in R:support|=r
            a=core&-core;b=core^a
            for a,b in ((a,b),(b,a)):
                if (vertices[a],vertices[b])!=(h,k):continue
                reduced=[]
                for u in vertices:
                    if u&support:continue
                    edges=[r^u for r in K if u&r]
                    hit=Counter(int(bool(z&a))+2*int(bool(z&b)) for z in edges)
                    reduced.append((hit[0],hit[1],hit[2],flag(edges,a,b)))
                if tuple(sorted(reduced))!=roles:continue
                cells={r:int(bool(r&a))+2*int(bool(r&b)) for r in K if r not in R}
                for j in range(3):
                    groups=coords[j];bins=np.zeros(91,dtype='int32')
                    for x,y in combinations(cells,2):
                        f,g=groups[cells[x]],groups[cells[y]]
                        s=1+(x&y).bit_count()-(f&g).bit_count()
                        if s:bins[slot(f,g,s)]+=s
                    bank[d,W,roles,j].append(bins)
    return {k:(np.min(v,axis=0),np.max(v,axis=0)) for k,v in bank.items()}

def binary():
    import subprocess
    from itertools import islice
    if (p/'exact_arrays.ready').exists():return
    rows=int(subprocess.check_output(['wc','-l',p/'exact_cells.txt'],text=True).split()[0])
    features=np.lib.format.open_memmap(p/'exact_features.npy',mode='w+',dtype='int16',shape=(rows,91))
    keys=np.lib.format.open_memmap(p/'exact_ids.npy',mode='w+',dtype='int16',shape=(rows,))
    costs=np.lib.format.open_memmap(p/'exact_loss.npy',mode='w+',dtype='int32',shape=(rows,))
    pos=0
    with (p/'exact_cells.txt').open() as src:
        while True:
            raw=list(islice(src,2048))
            if not raw:break
            x=np.fromstring(' '.join(raw),sep=' ',dtype='int32').reshape(len(raw),93)
            stop=pos+len(x);features[pos:stop]=x[:,2:];keys[pos:stop]=x[:,0];costs[pos:stop]=x[:,1];pos=stop
    assert pos==rows
    for x in (keys,costs,features):x.flush()
    (p/'exact_arrays.ready').write_text(str(rows)+'\n')

def discover(base,extra,rhs,eq,stored,mode):
    # Rows of "base" here are indexed by the much smaller marginal directory.
    # A full price evaluation is streamed in blocks, also when adding cuts to the discovery model.
    ids,common=base;aux,B=extra
    def coefficients(indices):
        return np.c_[common[ids[indices]],aux[indices]@B]
    def price(y):
        t=common@y[:common.shape[1]];v=B@y[common.shape[1]:]
        return t[ids]+aux@v
    y=None
    if mode=='check':
        if stored[0]=='strict':y=np.array(stored[1],dtype='int64')
    else:
        chosen=set(map(int,np.unique(ids,return_index=True)[1]))
        for epoch in range(15):
            pick=np.array(sorted(chosen));A=coefficients(pick)
            sol=linprog(rhs,A_ub=-csr_matrix(A),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*eq+[(0,1)]*(len(rhs)-eq),method='highs-ds',options={'threads':1,'time_limit':20})
            if not sol.success or sol.fun>=-1e-6:break
            y=np.rint(sol.x*10**6).astype('int64');pr=price(y)
            if 22*int(pr.min())>int(rhs@y):break
            # Add representatives of several expensive flag groups as well as global violations.
            pivot=np.argpartition(pr,min(399,len(pr)-1))[:400]
            new=sorted(set(map(int,pivot))-chosen);chosen.update(new)
            if not new:break
    if y is not None:
        assert np.max(abs(y))<=10**6 and (y[eq:]>=0).all()
        margin=22*int(price(y).min())-int(rhs@y)
        if margin>0:return ['strict',y.tolist(),margin]
    return ['open']

def main(mode):
    strong=mode.startswith('strong');mode=mode.removeprefix('strong')
    binary();fx=np.load(p/'exact_features.npy',mmap_mode='r');ds=np.load(p/'exact_ids.npy',mmap_mode='r');loss=np.load(p/'exact_loss.npy',mmap_mode='r')
    K=np.loadtxt(p/'refinement_keys.txt',dtype='int64');full=np.loadtxt(p/'outside_shore.txt',dtype='int64')
    lookup={tuple(r[:7])+tuple(r[10:13]):r for r in full};x=np.array([lookup[tuple(r)] for r in K])
    ports=[x[:,q]@np.array([1,32,1024])+32768*x[:,10+j] for j,q in enumerate(coords)]
    jobs=systems();cw=role_weights();supply=center_supply();allkeys=np.arange(len(x))
    path=p/('clique_exact_records.jsonl' if strong else 'exact_transport_records.jsonl');saved=dict(map(json.loads,path.open())) if path.exists() else {}
    todo=[i for i,r in map(json.loads,(p/'cell_transport_records.jsonl').open()) if r[0]=='open'];stats=Counter()
    if strong:
        todo=[i for i,r in map(json.loads,(p/'exact_transport_records.jsonl').open()) if r[0]=='open']
    print('exact exterior columns',len(ds),'systems',len(todo),flush=True)
    for i in todo:
        if i in saved and mode=='solve':stats[saved[i][0]]+=1;continue
        c,L=jobs[i];use,size=eligible(x,ports,c,L);minor=x[use]
        obj=matrix(c,L,(minor[:,:7],minor[:,7],minor[:,8],minor[:,9],[v[use] for v in ports]),ordinary=22,sole16=True,shore=minor[:,13:16])
        use2=(use[ds])&(loss<=L)
        if obj is None or not np.any(use2):rec=['empty']
        else:
            base,rhs,eq=obj;assert len(base)==len(minor)
            remap=np.full(len(x),-1);remap[use]=np.arange(len(minor));ids=remap[ds[use2]]
            # 91 feature coordinates and exact loss (rounded down in millionths).
            aux=np.column_stack((fx[use2],loss[use2]//10**6)).astype('int32')
            cols=[];limits=[]
            def add(coeff,b):
                cols.append(coeff);limits.append(int(b))
            def vec():return np.zeros(92,dtype='int64')
            V=vec();V[91]=1;add(V,L//10**6)
            V=vec();V[:7]=-1;add(V,sum(z[1] for z in c)+6-11952)
            groups=np.zeros(8,dtype='int64')
            for j,root in enumerate(c):
                for a,g in enumerate(coords[j]):groups[g]+=cw[root][a]
            for g in range(7):
                V=vec();V[g]=-1;add(V,groups[g]-216*size[g])
                possible=size[g]*(sum(n for z,n in size.items() if not(g&z))-int(g==0))
                cross=vec()
                for z in range(7):
                    if g&z:continue
                    for s in (1,2,3):cross[slot(g,z,s)]=(1+int(g==z))*(6//s)
                add(-cross,-6*(possible-20*size[g]));add(cross,6*(possible-5*size[g]))
                # In class g the sixfold excess of the number of meetings gives
                # the corner total; central contributions are upper bounded.
                V=vec();V[g]=1
                add(cross-V,groups[g]-6*(56*size[g]-possible))
            V=vec()
            for s in (1,2,3):V[slot(0,0,s)]=6//s
            add(V,3*size[0]*(size[0]-1));add(-V,-3*size[0]*(size[0]-1))
            for g in range(1,7):
                for z in range(g,7):
                    shared=[j for j in range(3) if g&z&(1<<j)]
                    if not shared:continue
                    for s in (1,2):
                        k=slot(g,z,s);V=vec();V[k]=1
                        add(V,min(supply[(*c[j],j)][1][k] for j in shared))
                        add(-V,-max(supply[(*c[j],j)][0][k] for j in shared))
            if strong:
                from clique_costs import cuts
                extra=cuts(size,slot)
                if extra is not None:
                    for terms,bound in extra.items():
                        V=vec()
                        for col,val in terms:V[col]=val
                        add(V,bound)
            rec=['empty-clique'] if strong and extra is None else discover((ids,base),(aux,np.stack(cols,axis=1)),np.r_[rhs,limits],eq,saved.get(i),mode)
        if mode=='check':assert rec==saved[i]
        else:
            with path.open('a') as out:print(json.dumps([i,rec],separators=(',',':')),file=out)
        stats[rec[0]]+=1
        print(i,dict(stats),flush=True)
    print('complete',dict(stats),flush=True)
if __name__=='__main__':main(sys.argv[1])
