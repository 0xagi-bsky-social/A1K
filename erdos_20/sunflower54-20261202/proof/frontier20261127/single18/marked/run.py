"""Exact incidence relaxation for two internal four-sets and an eighteen-link with two six-site components."""
from templates import H,TOP,sides,side_options,role,vertices,bit,expand,autos
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from functools import cache
from pricing import solve
import sys,time
def cases(idx):
    L,R=sides(idx);A,B=side_options(L),side_options(R)
    return list(combinations_with_replacement(A,2) if L==R else product(A,B))
def model(idx,j):
    import numpy as np
    from scipy.sparse import coo_matrix
    left,right=sides(idx);F=left+tuple(t<<6 for t in right);own,opp=cases(idx)[j];u,v=own,opp<<6;both={u,v};known=tuple(f|1<<12 for f in F)+(u,v)
    G=[g for g in autos(F) if {expand(x,g) for x in both}==both]
    def sf(t,a,b):return (t&a)==(a&b)==(t&b)
    T=[bit(h) for k in range(1,5) for h in combinations(range(12),k) if bit(h) not in both and not any(sf(bit(h),a,b) for a,b in combinations(known,2))]
    canonical={t:min(expand(t,g) for g in G) for t in T};reps=sorted(set(canonical.values()));loc={s:i for i,s in enumerate(reps)};ix={t:loc[canonical[t]] for t in T};counts=Counter(ix.values());pool={}
    def cut(ts,rhs):
        row=tuple(sorted(Counter(ix[t] for t in ts).items()))
        if row:pool[row]=min(pool.get(row,rhs),rhs)
    for z in reps:
        k=z.bit_count();occ=sum(z&r==z for r in known)
        cap=1 if k==4 else {1:14,2:6,3:2}[k]-occ
        if k<4:cut([t for t in T if t&z==z],cap)
        if k<4 and any(z&r==z for r in F):cap=min(cap,(0,8,3,1)[k])
        cut([z],cap)
    for R in known:
        # Other rooted four-sets share p. All equal-core counts use the actual four-sets.
        vals={t&R for t in T}
        for h in vals:
            k=h.bit_count();n=sum((s&R)==h for s in known if s!=R)
            rhs=(20,10,3,1)[k]-n if k<4 else 0
            if k==1:rhs=min(rhs,8-sum((s&R)==h for s in both if s!=R))
            cut((t for t in T if t&R==h),rhs)
    missed={t:sum(1<<i for i,r in enumerate(known) if not t&r) for t in T};N=len(T);where={t:i for i,t in enumerate(T)}
    adj={t:sum(1<<j for j,s in enumerate(T) if (t&s) or (missed[t]&missed[s])) for t in T}
    @cache
    def clique(x):
        if not x:return 0
        v=x&-x;i=v.bit_length()-1;m=x^v
        return max(clique(m),1+clique(m&sum(1<<j for j,r in enumerate(known) if known[i]&r)))
    full=(1<<len(known))-1
    orders=[T,list(reversed(T)),sorted(T,key=lambda t:-adj[t].bit_count())]
    for p in reps:
        for order in orders:
            avail=adj[p];set_=[p];miss=missed[p]
            for t in order:
                k=where[t]
                if t!=p and avail>>k&1:set_.append(t);avail&=adj[t];miss|=missed[t]
            cut(set_,20-clique(full^miss))
    blocks=[]
    for x in sorted({min(g[i] for g in G) for i in range(12)}):
        base=0 if x<6 else 6;side,Fo,area,other=(left,right,own,v) if x<6 else (right,left,opp,u)
        key,e,marked,local=role(side,area,x-base);labs=tuple(i+base for i in local);dest=H/(key+'.txt')
        if not dest.exists() or not dest.stat().st_size:raise FileNotFoundError(dest)
        stabil=[g for g in G if g[x]==x];near={t:min(bit(labs.index(g[w]) for i,w in enumerate(labs) if t>>i&1) for g in stabil) for t in range(32)}
        def collapse(t):return (t//64)*64+near[t%64]
        point_known=near[marked] if area>>(x-base)&1 else -1
        seen=set()
        with dest.open() as fs:
            for line in fs:
                n,*vals=map(int,line.split());assert len(vals)==n
                z=sorted(collapse(q) for q in vals)
                if point_known>=0:z.remove(point_known)
                seen.add(tuple(z))
        obs={}
        for t in T:
            if not t>>x&1:continue
            h=bit(i for i,w in enumerate(labs) if t>>w&1);c=64*(t&other).bit_count()+near[h]
            obs.setdefault(c,Counter())[ix[t]]+=1
        keys=sorted(set(obs)|{q for z in seen for q in z});m={v:i for i,v in enumerate(keys)};rows=sorted(seen);ii=[];jj=[];vv=[]
        for i,row in enumerate(rows):
            for q,vv_ in Counter(row).items():ii.append(i);jj.append(m[q]);vv.append(vv_)
        M=coo_matrix((np.array(vv,dtype='int16'),(ii,jj)),shape=(len(rows),len(keys))).tocsr()
        blocks.append(([obs.get(k,{}) for k in keys],M))
    return counts,pool,blocks
def run(idx,js,check):
    for j in js:
        c,p,B=model(idx,j);print('model',idx,j,len(c),len(p),[(len(k),q.shape[0]) for k,q in B],flush=True)
        val,den=solve(p,c,B,H/f'price_{idx}_{j}.json',35,check);print('marks',idx,j,'exterior bound',val,den,'needed',35,flush=True)
if __name__=='__main__':
    idx=int(sys.argv[1]);run(idx,[int(x) for x in sys.argv[2:] if not x.startswith('--')],'--check' in sys.argv)
