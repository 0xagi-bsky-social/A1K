"""Integer costs on four distinguished external sites and all named traces of a degree-eighteen star."""
from external_nine import H,BASE,bit,vertices,expand,fileints
from domains import autos
from itertools import combinations,permutations
from collections import Counter
import sys,json
from pathlib import Path
def subs(n,k):return tuple(bit(s) for s in combinations(range(n),k))
def make(a,extra=False):
    F=fileints(BASE/f'first_{a}.txt');n=len(vertices(F));G=autos(F);rsm=tuple(range(1,16))
    traces=tuple(t for k in range(4) for t in subs(n,k));w=tuple((r,t) for r in rsm for t in traces if r.bit_count()+t.bit_count()<=4 and (r!=15 or t))
    reps=sorted({(r.bit_count(),min(expand(t,g) for g in G)) for r,t in w})
    tor={t:min(expand(t,g) for g in G) for t in traces};inx={t:i for i,t in enumerate(reps)}
    wh=[inx[r.bit_count(),tor[t]] for r,t in w];nvar=len(reps);arrays={};varlist=[None]*nvar
    for j,i in enumerate(wh):
        if varlist[i] is None:varlist[i]=j
    def cut(ids,b):
        c=tuple(sorted(Counter(wh[j] for j in ids).items()))
        if c:arrays[c]=min(arrays.get(c,b),b)
    def price(r,t):
        z=t.bit_count()+r.bit_count()
        if z==4:return 1
        if z==3:return 2-int(not t)
        if z==2:return 6-int(not t)
        return 7 # r singleton only: all residual triples intersect at its exact R-slice
    for v in varlist:
        r,t=w[v];cut([v],price(r,t))
    for r in rsm:
        u=r.bit_count()
        if u<=3:cut((i for i,(v,t) in enumerate(w) if v&r==r),(14,6,2)[u-1]-1)
        if u<=3:cut((i for i,(v,t) in enumerate(w) if v==r),(7,3,1)[u-1])
    for k in (1,2,3):
        for s in subs(n,k):
            cut((i for i,(r,t) in enumerate(w) if t&s==s),(15,6,2)[k-1]-sum((f&s)==s for f in F))
    for r in rsm:
        for k in range(1,4-r.bit_count()):
            for s in subs(n,k):cut((j for j,(b,t) in enumerate(w) if b&r==r and t&s==s),(0,0,6,2)[k+r.bit_count()])
    miss={t:sum(1<<j for j,f in enumerate(F) if not t&f) for t in traces}
    for j,f in enumerate(F):
        for s in range(1<<n):
            if s&f!=s:continue
            # Intersection with fixed (p,f). It can be empty, singleton, pair or triple.
            rhs=(19,8,3,1)[s.bit_count()] # R accounts for one disjoint member
            cut((i for i,(r,t) in enumerate(w) if t&f==s),rhs)
    ln=len(w);allv=(1<<ln)-1
    adj=[sum(1<<i for i,(s,u) in enumerate(w) if i!=j and ((r&s) or (t&u) or (miss[t]&miss[u]))) for j,(r,t) in enumerate(w)]
    seen=set()
    def addcl(ids):
        indices=tuple(sorted(ids));mask=sum(1<<i for i in indices)
        if mask in seen:return
        seen.add(mask);visited=0
        for j in indices:visited|=miss[w[j][1]]
        cut(indices,min(19,2+visited.bit_count()))
    # Distinct 2/3 ordinary root labels missing all possible co-occurrences are sufficient; symmetry transports a seeded cut to its average.
    for seed in varlist:
        r,t=w[seed]
        for opt in range(8):
            def rank(i):
                s,u=w[i]
                if opt==0:return i
                if opt==1:return -i
                if opt==2:return -(miss[t]|miss[u]).bit_count()
                if opt==3:return -adj[i].bit_count()
                if opt==4:return abs((u&63).bit_count()-(t&63).bit_count())
                return ((i+1)*((1099511628211*(opt+1))%2147483647)^((i+1)**2*33537))%2147483647
            available=adj[seed];index=[seed]
            for j in sorted(range(ln),key=rank):
                if available>>j&1:index.append(j);available &=adj[j]
            addcl(index)
    if extra:
        for A,B,C,v in json.loads((H/"root_corners.json").read_text()):
            co=Counter()
            for j,(r,t) in enumerate(w):
                k=r.bit_count()
                if k<=3:co[wh[j]]+=k*(A,B,C)[k-1]
            row=tuple(sorted((i,x) for i,x in co.items() if x))
            if row:arrays[row]=min(arrays.get(row,4*v),4*v)
        weights=[price(r,t) for r,t in w];bad={}
        from math import lcm
        for t in traces:
            for u in traces:
                uv=t&u
                bad[t,u]=any((f&t)==uv==(f&u) for f in F)
        full=[r.bit_count()+t.bit_count()==4 for r,t in w]
        conf=[]
        for j,(r,t) in enumerate(w):
            conf.append(sum(1<<i for i,(b,u) in enumerate(w) if i!=j and (full[i] or full[j]) and ((r==b and not(t&u)) or ((r&b)==0 and bad[t,u]))))
        def colorcut(order,seed):
            g=[seed];allowed=conf[seed]
            for i in order:
                if allowed>>i&1:g.append(i);allowed &=conf[i]
            if len(g)<2:return
            scale=lcm(*(weights[i] for i in g));co=Counter()
            for i in g:co[wh[i]]+=scale//weights[i]
            z=tuple(sorted(co.items()));arrays[z]=min(scale,arrays.get(z,scale))
        orders=[sorted(range(ln),key=lambda i: -conf[i].bit_count()),range(ln),range(ln-1,-1,-1)]
        for j in varlist:
            for order in orders:colorcut(order,j)
            for i in range(ln):
                if conf[j]>>i&1:
                    sc=lcm(weights[j],weights[i]);co=Counter({wh[j]:sc//weights[j]});co[wh[i]]+=sc//weights[i]
                    z=tuple(sorted(co.items()));arrays[z]=min(sc,arrays.get(z,sc))
    return w,wh,arrays
def solve(a,check,extra):
    w,wh,A=make(a,extra);rows=list(A);m=1+max(wh);counts=Counter(wh);p=H/f'empty_trace_{a}{"_extra" if extra else ""}.json';print(a,'trace positions',len(w),'averaged variables',m,'cuts',len(rows),flush=True)
    if check:o=json.loads(p.read_text());pr=o['prices'];den=o['den']
    else:
        from scipy.optimize import linprog
        from scipy.sparse import coo_matrix
        import numpy as np
        rr=[];cc=[];dd=[]
        for i,L in enumerate(rows):
            for j,v in L:rr.append(i);cc.append(j);dd.append(v)
        mat=coo_matrix((dd,(rr,cc)),shape=(len(rows),m)).tocsr()
        z=linprog([-counts[j] for j in range(m)],A_ub=mat,b_ub=[A[L] for L in rows],bounds=(0,None),method='highs')
        assert z.success,z.message
        den=10**6;pr=[[i,int(round(-q*den))] for i,q in enumerate(z.ineqlin.marginals) if round(-q*den)>0]
    scores=Counter();num=0
    for i,y in pr:
        assert y>=0;num+=y*A[rows[i]]
        for j,v in rows[i]:scores[j]+=v*y
    # An individual trace-variable bound of fourteen covers any loss from rounding.
    num+=14*sum(max(0,den*counts[j]-scores[j]) for j in range(m))
    if check:assert num==o['upper']
    else:p.write_text(json.dumps(dict(prices=pr,den=den,upper=num))+'\n')
    print(a,'exact rational exterior capacity',num,den,'required',36,flush=True)
if __name__=='__main__':
    for a in (int(t) for t in sys.argv[1:] if not t.startswith('--')):solve(a,'--check' in sys.argv,'--extra' in sys.argv)
