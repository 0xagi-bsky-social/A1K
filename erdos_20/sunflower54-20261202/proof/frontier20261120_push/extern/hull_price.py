"""Generate and exactly replay Dantzig-Wolfe upper bounds from actual point projections."""
from ctypes import POINTER
import itertools,json,sys
import numpy as np
from clp_price import create,destroy,load,log,solve,dual,optimal,D,I
from narrow_price import P,system
def table_data(file):
    lines=iter(file.read_text().splitlines());tables=[]
    for line in lines:
        a,k,*ind=map(int,line.split())
        rows=np.asarray([[int(z) for z in next(lines).split()] for _ in range(k)],dtype=np.int32).reshape(k,a)
        tables.append((ind,rows))
    return tables

def members(i):return [i] if isinstance(i,int) else i

def exact(n,cs,tables,d,w,eta,objective=None):
    if objective is None:objective=[1]*n
    cov=[0]*n;price=0
    for j,g in w:
        assert g>=0;ix,b=cs[j];price+=g*b
        for i in ix:cov[i]+=g
    for (cols,patterns),coeff in zip(tables,eta):
        for col,x in zip(cols,coeff):
            for i in members(col):cov[i]+=x
        price+=max(0,int(np.max(patterns@np.asarray(coeff,dtype=np.int64),initial=0)))
    return price+20*sum(max(0,a*d-b) for a,b in zip(objective,cov))

def solve_lp(n,cs,tables,goal,objective=None,downsets=()):
    if objective is None:objective=[1]*n
    count=len(cs)
    eq_indices=[];offset=count
    for cols,_ in tables:
        eq_indices.append(list(range(offset,offset+len(cols))));offset+=len(cols)
    normal=list(range(offset,offset+len(tables)));numrows=offset+len(tables)
    lb=np.asarray([-1e50]*count+[0.0]*(offset-count)+[-1e50]*len(tables))
    for j in downsets:
        lb[eq_indices[j]]=-1e50
    ub=np.asarray([b for J,b in cs]+[0]*(offset-count)+[1]*len(tables),dtype=np.float64)
    terms=[[(j,1.) for j,(J,b) in enumerate(cs) if i in J]+[(eq[k],1.) for (cols,rows),eq in zip(tables,eq_indices) for k,j in enumerate(cols) if i in members(j)] for i in range(n)]
    chosen=[set() for _ in tables];den=100000;best=None
    for iteration in range(80):
        columns=terms[:]
        for j,((cols,rows),eq) in enumerate(zip(tables,eq_indices)):
            for r in sorted(chosen[j]):
                columns.append([(e,-float(a)) for e,a in zip(eq,rows[r]) if a]+[(normal[j],1.)])
        starts=[0];indices=[];values=[]
        for col in columns:
            indices.extend(i for i,f in col);values.extend(f for i,f in col);starts.append(len(indices))
        def flux(v,typ):return np.array(v,dtype=typ)
        starts=flux(starts,np.int32);indices=flux(indices,np.int32);values=flux(values,np.float64)
        nc=len(columns);clo=np.zeros(nc);chi=np.full(nc,1e50);obj=np.r_[-np.asarray(objective,dtype=np.float64),np.zeros(nc-n)]
        args=[starts,indices,values,clo,chi,obj,lb,ub];p=create()
        try:
            log(p,0);load(p,nc,numrows,*[a.ctypes.data_as(POINTER(I if j<2 else D)) for j,a in enumerate(args)])
            solve(p,0);assert optimal(p);y=np.array([-dual(p)[j] for j in range(numrows)])
        finally:destroy(p)
        w=[(j,round(x*den)) for j,x in enumerate(y[:count]) if round(x*den)>0]
        eta=[[int(round(y[e]*den)) for e in eq] for eq in eq_indices]
        for j in downsets:
            eta[j]=[max(0,x) for x in eta[j]]
        val=exact(n,cs,tables,den,w,eta,objective)
        if best is None or val<best[0]:best=(val,den,w,eta,iteration)
        if val<goal*den:break
        new=False
        for j,((cols,rows),eq) in enumerate(zip(tables,eq_indices)):
            if not len(rows):continue
            scores=rows@y[eq];bad=np.flatnonzero(scores>y[normal[j]]+1e-7)
            if len(bad):
                order=bad[np.argsort(-scores[bad],kind='stable')[:7]]
                for r in order:
                    if int(r) not in chosen[j]:new=True;chosen[j].add(int(r))
        if not new:break
    return best
def context(i,v,k,scope=20,force=False):
    if scope!=20:
        from seven_mixed import system as mixed
        folder=P/f'pointpoly_{scope}_{v}_{k}_{int(force)}';H,ds,_=json.loads((P/f'mixed_{scope}_{v}_{k}_{int(force)}_prices.json').read_text())[i]
        ts,cs=mixed(v,H,force,scope)
    else:
        folder=P/('cps_20_7_5' if (v,k)==(7,5) else f'pointpoly_{v}_{k}');H,ds,_=json.loads((P/f'fullcaps_20_{v}_{k}.json').read_text())[i]
        ts,cs=system(v,H,k,k<=5)
    for p,ub in enumerate(ds):cs.append(([j for j,u in enumerate(ts) if u>>p&1],ub-sum(h>>p&1 for h in H)))
    return folder,H,ts,cs

def case(i,mode,v=7,k=5,scope=20,force=False):
    folder,H,ts,cs=context(i,v,k,scope,force);tables=table_data(folder/f'{i}.tables')
    out=folder/f'{i}.hull.json'
    if mode=='gen':
        b,d,w,e,k=solve_lp(len(ts),cs,tables,57-scope-k);out.write_text(json.dumps([b,d,w,e,k])+'\n')
    else:
        b,d,w,e,k=json.loads(out.read_text());assert b==exact(len(ts),cs,tables,d,w,e)
    print(i,b/d,k,flush=True)
if __name__=='__main__':
 for i in map(int,sys.argv[2:]):case(i,sys.argv[1])
