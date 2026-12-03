"""Working-plane dual with final integer support evaluation over every permissible rooted histogram."""
from collections import Counter
from pathlib import Path
import json
def check_matrices(rows,pool,counts,blocks,den,pr,la):
    score=Counter();val=0
    for i,n in pr:
        assert type(n)==int and n>=0
        val+=pool[rows[i]]*n
        for j,v in rows[i]:score[j]+=v*n
    for (B,P),L in zip(blocks,la,strict=True):
        import numpy as np
        assert len(L)==len(B) and all(type(j)==int for j in L)
        for q,usage in enumerate(B):
            for j,v in usage.items():score[j]+=v*L[q]
        z=P@np.array(L,dtype='int64');val+=int(z.max())
        assert max(abs(j) for j in L)*15 < 2**61
    return val+14*sum(max(0,den*counts[i]-score[i]) for i in counts)
def solve(pool,counts,blocks,path,goal,check,point=None):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix,coo_matrix,bmat,eye,diags,hstack
    n=len(counts);rows=list(pool)
    if check:
        o=json.loads(path.read_text());v=check_matrices(rows,pool,counts,blocks,o['den'],o['prices'],o['lambda']);assert v==o['cost'];return v,o['den']
    a=len(rows);offs=[];ld=0
    for B,P in blocks:offs.append(ld);ld+=len(B)
    s=len(blocks);base=coo_matrix(([-v for k in rows for j,v in k],([j for k in rows for j,v in k],[i for i,k in enumerate(rows) for j,v in k])),shape=(n,a)).tocsr()
    u=[];v=[];d=[]
    for off,(B,P) in zip(offs,blocks,strict=True):
        for j,col in enumerate(B):
            for i,num in col.items():u.append(i);v.append(off+j);d.append(-num)
    U=coo_matrix((d,(u,v)),shape=(n,ld)).tocsr()
    top=hstack([base,U,csr_matrix((n,s)),-eye(n,format='csr')],format='csr')
    obj=np.array([pool[r] for r in rows]+[0]*ld+[1]*s+[14]*n,dtype=float)
    bounds=[(0,100 if point is not None else None)]*a+[(-50,50)]*ld+[(None,None)]*s+[(0,None)]*n
    active=[{0,len(P.indptr)-2} for B,P in blocks];best=None
    for it in range(220):
        from scipy.sparse import vstack
        add=[]
        for i,((B,P),off) in enumerate(zip(blocks,offs,strict=True)):
            ids=sorted(active[i]);m=len(ids)
            add.append(hstack([csr_matrix((m,a+off)),P[ids],csr_matrix((m,ld-off-len(B)+i)),csr_matrix(-np.ones((m,1))),csr_matrix((m,s-i-1+n))],format='csr'))
        mat=vstack([top]+add,format='csr');rhs=np.r_[[-counts[i] for i in range(n)],np.zeros(mat.shape[0]-n)]
        z=linprog(obj,A_ub=mat,b_ub=rhs,bounds=bounds,method='highs');assert z.success,z.message
        alpha=z.x[:a];l=z.x[a:a+ld];prices=z.x[a+ld:a+ld+s];den=10**6
        pr=[[i,int(round(f*den))] for i,f in enumerate(alpha) if round(f*den)>0];la=[[int(round(t*den)) for t in l[o:o+len(B)]] for o,(B,P) in zip(offs,blocks)]
        val=check_matrices(rows,pool,counts,blocks,den,pr,la)
        if best is None or val<best:
            best=val;path.write_text(json.dumps(dict(cost=val,den=den,prices=pr,**{'lambda':la}),separators=(',',':'))+'\n')
        if best<goal*den:return best,den
        deficit=0;new=0
        for i,((B,P),off) in enumerate(zip(blocks,offs,strict=True)):
            V=P@l[off:off+len(B)];viol=V-prices[i];idx=np.where(viol>1e-7)[0]
            deficit+=max(0,float(viol.max()))
            if len(idx):
                ids=idx if len(idx)<=12 else idx[np.argpartition(viol[idx],-12)[-12:]]
                for j in ids:
                    if int(j) not in active[i]:active[i].add(int(j));new+=1
        if it%10==0:print('cut iteration',it,'best upper',best/den,'block slack',deficit,flush=True)
        if not new:break
    if point is not None:point[:]=[-float(v) for v in z.ineqlin.marginals[:n]]
    return best,den
