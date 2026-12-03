"""A fixed four-set U on one component and no internal four-set on the other component."""
from point_tables import H,TOP,bit,vertices,autos,expand,links,positions,graph
from itertools import combinations
from collections import Counter
from functools import cache
import sys,json
sys.path.insert(0,str(TOP/'marked'))
from pricing import solve
def build(a,side,j,tight=False,last=False):
    import numpy as np
    from scipy.sparse import coo_matrix
    L,S=links(a);F=L+tuple(t<<6 for t in S);n=max(F).bit_length();pick=positions((L,S)[side])[j]
    U=pick<<(6*side);near_mask=63 if side==0 else ((1<<n)-1)^63;opposite=((1<<n)-1)^near_mask
    fixed=tuple(t|1<<n for t in F)+(U,);G=[g for g in autos(F) if expand(U,g)==U]
    def blocked(t,x,y):return (t&x)==(x&y)==(y&t)
    T=[t for k in range(1,5) for z in combinations(range(n),k) for t in [bit(z)] if t!=U and not(k==4 and t&opposite==t) and not any(blocked(t,x,y) for x,y in combinations(fixed,2))]
    if tight:
        assert a==3
        group_all=autos(F)
        barred={expand(1<<v,g) for v in (8,11) for g in group_all}
        T=[t for t in T if t not in barred]
    if last:
        assert a==3 and side==1 and j==0
        same={expand(U,g) for g in autos(F)}
        T=[t for t in T if t.bit_count()<4 or t&63 or t in same]
    orbit={t:min(expand(t,g) for g in G) for t in T};P=sorted(set(orbit.values()));ix={t:P.index(orbit[t]) for t in T};counts=Counter(ix.values());pool={}
    def cut(seq,b):
        k=tuple(sorted(Counter(ix[t] for t in seq).items()))
        if k:pool[k]=min(pool.get(k,b),b)
    for z in P:
        k=z.bit_count();m=sum(r&z==z for r in fixed);c=1 if k==4 else (14,6,2)[k-1]-m
        if k<4:cut((t for t in T if t&z==z),c)
        if k<4 and any(z&r==z for r in F):c=min(c,(8,3,1)[k-1])
        cut([z],c)
    for f in fixed:
        for s in {t&f for t in T}:
            k=s.bit_count();rhs=(20,10,3,1)[k]-sum((r&f)==s for r in fixed if r!=f)
            if tight and k==0 and sum(not(r&f) for r in F)>=12:rhs=min(rhs,18-sum(not(r&f) for r in fixed if r!=f))
            if k==1:rhs=min(rhs,8-int(f!=U and (f&U)==s))
            cut((t for t in T if t&f==s),rhs)
    miss={t:sum(1<<j for j,f in enumerate(fixed) if not t&f) for t in T};ad={t:sum(1<<i for i,s in enumerate(T) if t&s or miss[t]&miss[s]) for t in T};where={t:i for i,t in enumerate(T)}
    @cache
    def clique(s):
        if not s:return 0
        b=s&-s;i=b.bit_length()-1;left=s^b
        return max(clique(left),1+clique(left&sum(1<<j for j,r in enumerate(fixed) if r&fixed[i])))
    for t in P:
        for order in (T,T[::-1],sorted(T,key=lambda t:-ad[t].bit_count())):
            cand=ad[t];C=[t];u=miss[t]
            for v in order:
                if t!=v and cand>>where[v]&1:cand&=ad[v];u|=miss[v];C.append(v)
            cut(C,20-clique(((1<<len(fixed))-1)^u))
    B=[]
    for x in sorted({min(g[i] for g in G) for i in range(n)}):
        is_left=x<6;comp=L if is_left else S;base=0 if is_left else 6;e,V0=graph(comp,x-base);V=[z+base for z in V0];section=(side==(0 if is_left else 1))
        ctab={q:min(bit(V.index(g[h]) for i,h in enumerate(V) if q>>i&1) for g in G if g[x]==x) for q in range(1<<len(V))}
        def code(t):return ctab[bit(i for i,v in enumerate(V) if t>>v&1)]+(0 if section else 64*(t&U).bit_count())
        usage={}
        for t in T:
            if t>>x&1:usage.setdefault(code(t),Counter())[ix[t]]+=1
        m0=code(U) if U>>x&1 else -1;domain=set(usage);collapse={64*f+i:ctab[i]+(0 if section else 64*f) for f in range(4) for i in ctab}
        key='_'.join(map(str,e));source=H/(key+'.txt');patterns=set()
        with source.open() as fh:
            for l in fh:
                nrow,*r=map(int,l.split());assert len(r)==nrow
                s=[collapse[v] for v in r]
                if m0>=0:
                    if not m0 in s:continue
                    s.remove(m0)
                if all(z in domain for z in s):patterns.add(tuple(sorted(s)))
        assert patterns,(a,side,j,x)
        labels=sorted(usage);dic={z:i for i,z in enumerate(labels)};items=sorted(patterns);ii=[];jj=[];vals=[]
        for i,s in enumerate(items):
            for q,v in Counter(s).items():ii.append(i);jj.append(dic[q]);vals.append(v)
        mat=coo_matrix((np.array(vals,dtype='int16'),(ii,jj)),shape=(len(items),len(labels))).tocsr()
        B.append(([usage[k] for k in labels],mat))
    return counts,pool,B
def run(a,side,js,check):
    for i in js:
        tight='--singles' in sys.argv;C,A,B=build(a,side,i,tight,'--last' in sys.argv);print('single model',a,side,i,len(C),len(A),[(len(V),P.shape[0]) for V,P in B],flush=True)
        u,d=solve(A,C,B,H/(f'price_{a}_{side}_{i}'+('_singles' if tight else '')+('_last' if '--last' in sys.argv else '')+'.json'),36,check)
        print('single mark',a,side,i,'exterior price',u,d,'goal',36,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),[int(x) for x in sys.argv[3:] if not x.startswith('--')],'--check' in sys.argv)
