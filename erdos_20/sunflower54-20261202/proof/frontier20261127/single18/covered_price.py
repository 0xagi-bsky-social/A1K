"""Exact support-function bounds for the full named-neighbor stars in the empty-trace branch."""
from covered_links import H,BASE,reps,vertices,bit,fileints
from empty_trace import make
from domains import autos
from collections import Counter
from itertools import combinations
from functools import cache
import json,sys
def run(a,check,extra):
    w,wh,cut=make(a,extra);rows=list(cut);m=1+max(wh);counts=Counter(wh);blocks=[]
    for x,labels,edges in reps(a):
        f=H/('covered_'+'_'.join(map(str,edges))+'.txt');physical=fileints(BASE/f'first_{a}.txt');group=[g for g in autos(physical) if g[x]==x]
        lm={i:min(bit(labels.index(g[v]) for j,v in enumerate(labels) if i>>j&1) for g in group) for i in range(1<<len(labels))}
        def label(code):return (code//64)*64+lm[code%64]
        patterns0=set()
        for line in f.read_text().splitlines():
            d,*cols=map(int,line.split());assert len(cols)==d;patterns0.add(tuple(sorted(map(label,cols))))
        patterns=[Counter(s) for s in sorted(patterns0)];assert patterns
        B={}
        for i,(r,t) in enumerate(w):
            if not t>>x&1:continue
            s=bit(j for j,v in enumerate(labels) if t>>v&1);k=label((r.bit_count()<<6)+s)
            B.setdefault(k,Counter())[wh[i]]+=1
        keys=sorted(set(B)|{k for v in patterns for k in v})
        blocks.append((keys,B,patterns))
    print(a,'variables',m,'rows',len(rows),'block dimensions',[(len(K),len(P)) for K,B,P in blocks],flush=True)
    tag='extra' if extra else 'basic';path=H/f'covered_price_{a}_{tag}.json'
    if check:
        o=json.loads(path.read_text());pr=o['prices'];den=o['den'];lam=o['lambda']
    else:
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import coo_matrix,bmat,csr_matrix as C
        rr=[];cc=[];data=[]
        for i,z in enumerate(rows):
            for j,v in z:rr.append(i);cc.append(j);data.append(v)
        A=coo_matrix((data,(rr,cc)),shape=(len(rows),m)).tocsr()
        nl=sum(len(P) for K,B,P in blocks)
        A=bmat([[A,C((len(rows),nl))]],format='csr')
        rr=[];cc=[];dd=[];J=m;I=0;rhs=[]
        for K,B,P in blocks:
            for k,q in enumerate(K):
                for i,v in B.get(q,{}).items():rr.append(I+k);cc.append(i);dd.append(v)
            key={q:k for k,q in enumerate(K)}
            for j,pat in enumerate(P):
                for q,v in pat.items():rr.append(I+key[q]);cc.append(J+j);dd.append(-v)
                rr.append(I+len(K));cc.append(J+j);dd.append(1)
            rhs.extend([0]*len(K)+[1]);J+=len(P);I+=len(K)+1
        assert J==m+nl and I==len(rhs)
        E=coo_matrix((dd,(rr,cc)),shape=(I,J)).tocsr()
        sol=linprog(np.r_[[-counts[j] for j in range(m)],np.zeros(nl)],A_ub=A,b_ub=[cut[z] for z in rows],A_eq=E,b_eq=rhs,bounds=(0,None),method='highs')
        assert sol.success,sol.message;den=10**6
        pr=[[i,round(-r*den)] for i,r in enumerate(sol.ineqlin.marginals) if round(-r*den)>0]
        lam=[];off=0
        for keys,B,P in blocks:
            lam.append([round(-r*den) for r in sol.eqlin.marginals[off:off+len(keys)]]);off+=len(keys)+1
    score=Counter();cost=0
    for i,x in pr:
        assert x>=0;cost+=x*cut[rows[i]]
        for j,v in rows[i]:score[j]+=v*x
    for (keys,B,P),l in zip(blocks,lam,strict=True):
        z=dict(zip(keys,l,strict=True))
        for k,vec in B.items():
            for i,v in vec.items():score[i]+=z[k]*v
        cost+=max(sum(z[k]*v for k,v in pat.items()) for pat in P)
    cost+=14*sum(max(0,counts[j]*den-score[j]) for j in range(m))
    if check:assert cost==o['cost']
    else:path.write_text(json.dumps(dict(prices=pr,den=den,cost=cost,**{'lambda':lam}))+'\n')
    print(a,'exact exterior capacity',cost,den,'required 36',flush=True)
if __name__=='__main__':
    for a in (int(x) for x in sys.argv[1:] if not x.startswith('--')):run(a,'--check' in sys.argv,'--extra' in sys.argv)
