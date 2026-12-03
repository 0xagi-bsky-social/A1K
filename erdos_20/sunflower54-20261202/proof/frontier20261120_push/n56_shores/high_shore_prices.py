"""Integer upper prices on all possible traces of outsiders at a fixed nineteen/twenty shore."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations
from functools import cache
import json,sys,random
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'stars'))
from star_autos import autos

def masks(n,k):
    for x in combinations(range(n),k):yield sum(1<<i for i in x)

@cache
def group(F):
    p=1<<(max(F).bit_length()-1)
    return autos(tuple(x^p for x in F))

def variants(t,g):
    mp={a:sum(1<<g[i] for i in range(len(g)) if a>>i&1) for a in t}
    return tuple(sorted(mp.values()))

def grouped():
    source=json.loads((ROOT/'high_shore_shapes.json').read_text());seen=set();reps=[]
    for h,d,src,i,n,H in source:
        F=tuple(H[:d]);Y=tuple(sorted(H[d:]));key=(h,d,src,i,Y)
        if key in seen:continue
        for g in group(F):seen.add((h,d,src,i,variants(Y,g)))
        reps.append((h,d,src,i,n,H))
    return reps

def model(H,extra=0):
    h=len(H);n=max(H).bit_length()
    traces=[];miss=[];ub=[]
    for k in range(4):
        for s in masks(n,k):
            if any((s&a)==(a&b)==(s&b) for a,b in combinations(H,2)):continue
            m=sum(1<<i for i,x in enumerate(H) if not x&s)
            if not m and h==20:continue
            local=sum(s&a==s for a in H)
            if k==0:u=19 # the marked root consumes one position in the common neighborhood
            else:
                u=[0,20,6,2][k]-local
                if local:u=min(u,[0,10,3,1][k])
                if k==3:u=min(u,4)
            u=min(u,20-h+m.bit_count(),19)
            if not m:u=2  # any red rows with distinct traces are pairwise disjoint
            if u>0:traces.append(s);miss.append(m);ub.append(u)
    N=len(traces);full=(1<<h)-1;C={}
    def add(indices,b):
        z=tuple(indices)
        if z:C[z]=min(C.get(z,b),b)
    for k,cap in ((1,20),(2,6),(3,2)):
        for s in masks(n,k):
            add((i for i,t in enumerate(traces) if t&s==s),cap-sum(a&s==s for a in H))
    for a in H:
        for t in [0]+[s for k in (1,2,3) for s in masks(n,k) if a&s==s]:
            add((i for i,z in enumerate(traces) if z&a==t),
                [20,10,3,1][t.bit_count()]-int(t==0)-sum(b!=a and (a&b)==t for b in H))
    if h==19:add((i for i,m in enumerate(miss) if not m),2)
    paired=[sum(1<<j for j,v in enumerate(traces) if j!=i and ((t&v) or (miss[i]&miss[j]))) for i,t in enumerate(traces)]
    def bits(mask):
        while mask:
            b=mask&-mask;yield b.bit_length()-1;mask^=b
    # Every clique in this relation consists of pairwise intersecting outsiders;
    # its union with R is intersecting, as are all H-rows they share.
    def clique(grp):
        cap=0
        for i in grp:cap|=miss[i]
        add(sorted(grp),min(19,20-h+cap.bit_count()))
    for i,t in enumerate(traces):
        clash=[j for j in range(N) if (paired[i]>>j)&1]
        for typ in range(3):
            if typ==0:order=sorted(clash,key=lambda j:((miss[j]|miss[i]).bit_count(),-paired[j].bit_count()))
            elif typ==1:order=sorted(clash,key=lambda j:(-paired[j].bit_count(),(miss[j]|miss[i]).bit_count()))
            else:order=clash[::-1]
            may=paired[i];res=[i]
            for j in order:
                if may>>j&1:may&=paired[j];res.append(j)
            clique(res)
    return traces,ub,list(C.items())

def optimized(ub,cols,stored=None):
    if stored is None:
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import coo_matrix
        I=[];J=[]
        for i,(g,b) in enumerate(cols):
            I.extend([i]*len(g));J.extend(g)
        A=coo_matrix(([1]*len(I),(I,J)),shape=(len(cols),len(ub))).tocsr()
        lp=linprog([-1]*len(ub),A_ub=A,b_ub=[b for g,b in cols],bounds=list(zip([0]*len(ub),ub)),method='highs')
        if not lp.success:raise RuntimeError(lp.message)
        scale=100000;prices=[(i,round(-scale*y)) for i,y in enumerate(lp.ineqlin.marginals) if round(-scale*y)>0]
    else:scale,prices=stored
    paid=[0]*len(ub);num=0
    for i,w in prices:
        assert w>=0;g,b=cols[i];num+=w*b
        for j in g:paid[j]+=w
    num+=sum(max(0,scale-v)*u for v,u in zip(paid,ub))
    return num//scale,[scale,prices]
if __name__=='__main__':
    out=ROOT/'high_shore_prices.json';check='--check' in sys.argv
    entries=json.loads(out.read_text()) if check else []
    counts=Counter()
    for idx,(h,d,src,i,n,H) in enumerate(grouped()):
        T,ub,cols=model(H)
        if not T:b,p=0,None
        else:b,p=optimized(ub,cols,entries[idx][-1] if check else None)
        key=[h,d,src,i,n,H,b,p]
        if check:assert key[:-1]==entries[idx][:-1]
        else:entries.append(key)
        counts[h,d,b>=54-h]+=1
        if b>=54-h:print('open',idx,h,d,n,b,flush=True)
    print('marked classes, last boolean indicates still open at 55',dict(counts),flush=True)
    if not check:out.write_text(json.dumps(entries,separators=(',',':'))+'\n')
