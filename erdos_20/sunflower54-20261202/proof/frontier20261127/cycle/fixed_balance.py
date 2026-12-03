"""Separate the surviving two max-fourteen sectors by exact incidence balance."""
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from forced_integer import Domain,here,T,solve

def separate(h,D,stars,rows,defs,required=None):
    active=sorted(set(t for _,ts,_ in stars for t in ts)|set(map(int,rows.ravel())))
    ids={t:i for i,t in enumerate(active)}
    K=len(ids);N=len(stars);idx=[];cols=[];v=[]
    def put(i,j,x):
        idx.append(i);cols.append(j);v.append(x)
    for i,(k,ts,w) in enumerate(stars):
        for t in ts:put(i,ids[t],1)
        for j,x in enumerate((1,k==14,14-k,852-(14-k)*94-w,0,0,0)):
            if x:put(i,K+j,int(x))
        if required is not None:put(i,K+7+k-8,1)
    for m,(rr,e) in enumerate(zip(rows,defs),N):
        for t in rr:put(m,ids[t],-1)
        put(m,K+4,1)
        if e:put(m,K+5,int(e))
        if e>=2:put(m,K+6,1)
    b=np.array([0]*K+[18,h,28,18*852-28*94-12432-6*D,56,D,1]+([] if required is None else list(required)),dtype=np.int64)
    A=coo_matrix((np.array(v,dtype=np.int64),(idx,cols)),shape=(N+len(rows),len(b))).tocsr()
    bounds=[(-1,1)]*len(b);bounds[K+6]=(-1,0)
    # The low-row coordinate is at least one. Its negative price makes b·p an upper bound.
    sol=linprog(b.astype(float),A_ub=-A,b_ub=np.zeros(A.shape[0]),bounds=bounds,method='highs-ds',
                options={'threads':1})
    assert sol.success,sol.message
    p=np.rint(sol.x*10**7).astype(np.int64);g=A@p
    limit=int(b@p-18*min(0,g[:N].min())-56*min(0,g[N:].min()))
    print('fixed-balance',h,D,required,'active',K,'stars',N,'rows',len(rows),'ceiling',limit,flush=True)
    if limit>=0:return False
    vector=np.zeros(len(T),dtype=np.int64)
    vector[active]=p[:K]
    name=f'fixed_balance_h{h}_d{D}'+('' if required is None else '_'+'-'.join(map(str,required)))
    (here/(name+'.json')).write_text(json.dumps(dict(prices=vector.tolist(),extras=p[K:].tolist(),
                                 inventory=required,upper=limit,h=h,D=D))+'\n')
    return True

def inventories(h,stars):
    valid={k for k,_,_ in stars}
    def search(k,n,r,a):
        if k==14:
            if n==0 and r==0:yield [*a,h]
            return
        for z in range(n+1 if k in valid else 1):
            if r-z*(14-k)<0:break
            yield from search(k+1,n-z,r-z*(14-k),[*a,z])
    return search(8,18-h,28,[])

if __name__=='__main__':
    dom=Domain()
    for h in (10,11):
        D=10
        p=here/f'integer_price_h{h}_d{D}.json'
        price=np.array(json.loads(p.read_text())['prices'],dtype=np.int64) if p.exists() else dom.seed
        v,it,mask=solve(dom,h,D,price,True)
        if v<0:continue
        s,r=mask;stars=[dom.stars[i] for i in np.flatnonzero(s)]
        rows=dom.rows[r];defs=dom.rowdef[r]
        if separate(h,D,stars,rows,defs):continue
        count=0;missing=[]
        for q in inventories(h,stars):
            count+=1
            rem={i+8 for i,x in enumerate(q) if x}
            use=np.array([all(sum(1 for u in rr if T[u,0]==i+8)<=q[i] for i in range(7)) for rr in rows])
            if not use.any():continue
            if not separate(h,D,[st for st in stars if st[0] in rem],rows[use],defs[use],q):missing.append(q)
        print('inventories',h,D,count,'unseparated',missing,flush=True)
