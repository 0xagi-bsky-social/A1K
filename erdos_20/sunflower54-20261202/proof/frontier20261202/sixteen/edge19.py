"""Average the exterior-row moment relaxation over verified root automorphisms."""
from collections import defaultdict
from functools import cache
from itertools import combinations
from scipy.optimize import linprog
import sys
import numpy as np
from row19 import here,all_roots,weight,trial,load_root


def generators(K):
    n=max(K).bit_length();z=range(n);degrees=[sum((r>>j)&1 for r in K) for j in z]
    pairs=[[sum((r>>a)&(r>>b)&1 for r in K) for b in z] for a in z];R=set(K)
    perms=[]
    for a in z:
        for b in range(a+1,n):
            if degrees[a]!=degrees[b] or any(pairs[a][i]!=pairs[b][i] for i in range(a)):continue
            base={i:i for i in range(a)};base[a]=b
            def rec(mapping):
                if len(mapping)==n:return tuple(mapping[i] for i in z)
                used=set(mapping.values());opts=[]
                for x in z:
                    if x in mapping:continue
                    cand=[]
                    for y in z:
                        if y in used or degrees[x]!=degrees[y] or any(pairs[x][k]!=pairs[y][v] for k,v in mapping.items()):continue
                        if any((((1<<x)|(1<<j)|(1<<k)) in R)!=(((1<<y)|(1<<mapping[j])|(1<<mapping[k])) in R)
                               for j,k in combinations(mapping,2)):continue
                        cand.append(y)
                    if not cand:return None
                    opts.append((len(cand),x,cand))
                _,x,candidate=min(opts)
                for y in candidate:
                    mapping[x]=y;q=rec(mapping);del mapping[x]
                    if q is not None:return q
                return None
            # For a>=2 also verify triples introduced by the initially fixed a->b.
            if any((((1<<a)|(1<<j)|(1<<k)) in R)!=(((1<<b)|(1<<j)|(1<<k)) in R) for j,k in combinations(range(a),2)):continue
            p=rec(base)
            if p:perms.append(list(p)+list(range(n,17)))
    for j in range(n,16):
        p=list(range(17));p[j],p[j+1]=p[j+1],p[j];perms.append(p)
    for p in perms:
        assert {sum(1<<p[j] for j in range(17) if r>>j&1) for r in R}==R
    return perms


def run(i,return_model=False):
    root=all_roots()[i];sites,rows,edges=trial(i,15,True)
    caps=np.loadtxt(here/'fixed_cap_11_10'/f'cap_{i}.txt',dtype='int64');S,k,u=caps.T
    slot={s:j for j,s in enumerate(S.tolist())};parent=list(range(len(S)))
    def leader(x):
        if x!=parent[x]:parent[x]=leader(parent[x])
        return parent[x]
    bits=[tuple(v for v in range(17) if s>>v&1) for s in S.tolist()]
    for perm in generators(root):
        trans=[1<<v for v in perm]
        for j,group in enumerate(bits):
            to=slot[sum(trans[v] for v in group)];parent[leader(to)]=leader(j)
    rootset=sorted(set(leader(j) for j in range(len(S))));idmap={v:j for j,v in enumerate(rootset)}
    label=np.array([idmap[leader(j)] for j in range(len(S))]);m=len(rootset);sz=np.bincount(label)
    # Replace any differing computational caps on equivalent rows by their maximum.
    high=np.zeros(m,dtype='int64');np.maximum.at(high,label,k+u)
    groups=[];eig=list(sz*high);scores=list(6*sz*high);n=m
    for v,s in enumerate(sites):
        deg=sorted(set(s[:,0]));g=np.array(deg);w=[int(s[s[:,0]==d,1].max()) for d in deg]
        eig.extend([0]*len(g));a=np.arange(n,n+len(g));groups.append((a,g));scores+=w;n+=len(g)
    E=[];rhs=[];U=[];upper=[]
    def eq(row,y):E.append(row);rhs.append(y)
    row=np.zeros(n);row[:m]=sz;eq(row,39)
    for v,(a,g) in enumerate(groups):
        row=np.zeros(n);row[a]=1;eq(row,1)
        row=np.zeros(n);row[a]=g;ys=label[S&(1<<v)!=0];row[:m]=-np.bincount(ys,minlength=m)
        eq(row,sum((r>>v)&1 for r in root))
    for e,raw in enumerate(rows):
        vs=sorted(t[0] for t in edges[e]);counts=np.zeros((len(raw),8),dtype='int16')
        for j,(v,x,y,c) in enumerate(edges[e]):
            a,b,z=(1<<vs.index(t) for t in (v,x,y))
            for bit,shift in [(a,15),(a|b,10),(a|z,5),(a|b|z,0)]:counts[:,bit]=(raw[:,j]>>shift)&31
        counts[:,0]=39-counts.sum(axis=1)
        pt=np.zeros((8,m),dtype='int64')
        for h in range(8):
            mask=sum(1<<v for j,v in enumerate(vs) if h>>j&1);pt[h]=np.bincount(label[(S&root[e])==mask],minlength=m)
        dirs=np.array([[(x>>j)&1 for j in range(8)] for x in range(1,255)],dtype='int16')
        mat=dirs@pt;l=(counts@dirs.T).max(axis=0)
        for x,y in zip(mat,l):r=np.zeros(n);r[:m]=x;U.append(r);upper.append(y)
    rootw=sum(weight(root,r) for r in root);marks=np.array(scores);w=marks.copy();w[:m]=0
    U.append(-w);upper.append(rootw-12216);U.append(-marks);upper.append(rootw-18480)
    for cls in set(label[u<0]):
        assert all(z<0 for z in u[label==cls]);row=np.zeros(n);row[cls]=1;U.append(row);upper.append(0)
    E=np.array(E);U=np.array(U);rhs=np.array(rhs);upper=np.array(upper);scores=np.array(eig)
    if return_model:return E,rhs,U,upper,scores
    const=0;print(i,'orbits',m,'variables',n,'facets',len(U),flush=True)
    res=linprog(-scores,A_eq=E,b_eq=rhs,A_ub=U,b_ub=upper,bounds=(0,1),method='highs',options={'threads':1,'time_limit':120})
    print(i,res.message,'optimum',None if res.fun is None else const-res.fun,'target',1044,flush=True)
    if res.status==0:
        scale=10000;p=np.rint(-res.eqlin.marginals*scale).astype('int64');q=np.maximum(0,np.rint(-res.ineqlin.marginals*scale).astype('int64'))
        reduced=scale*scores-E.astype('int64').T@p-U.astype('int64').T@q
        bound=int(scale*const+rhs@p+upper@q+np.maximum(0,reduced).sum())
        print('exact integer upper',i,bound,scale,'edge_floor',bound//(2*scale),flush=True)
        if bound<1044*scale:np.savez_compressed(here/f'edge19_{i}.npz',p=p,q=q,bound=bound,scale=scale)
    load_root.cache_clear()
if __name__=='__main__':
    for x in sys.argv[1:]:run(int(x))
