"""Fix one actual exterior row and impose integer supporting inequalities for rooted stars and local traces."""
from pathlib import Path
from functools import cache
from itertools import combinations
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

out=Path(__file__).resolve().parent
data=out.parent/'sixteen'
sys.path.insert(0,str(data))
from row19 import words
def bits(m): return [j for j in range(17) if m>>j&1]

def concave_hull(x,y):
    hull=[]
    for x1,y1 in zip(x,y):
        while len(hull)>1:
            (x0,y0),(xm,ym)=hull[-2:]
            if (ym-y0)*(x1-xm)>(y1-ym)*(xm-x0):break
            hull.pop()
        hull.append((int(x1),int(y1)))
    return hull

class Model:
    def __init__(self,root,minimum=8):
        self.root=root
        self.rows,self.k,self.g=np.loadtxt(data/f'mate_bound_{root}.txt',dtype='int32').T
        self.g=np.minimum(self.g,np.where(self.k>=13,17,np.where(self.k>=9,18,19)))
        self.K=K=np.array(list(map(int,(data/f'group_{root}.txt').read_text().splitlines()[0].split())))
        self.R=R=self.rows; n=len(R); self.nvar=n+34
        self.base=np.arange(n);self.ones=np.ones(n,dtype='int32');self.dcols=[];self.sites=[]
        eq=[];ub=[];self.be=[];self.bu=[]
        def add(p,b,iseq=False):
            z=np.zeros(self.nvar,dtype='int32')
            for cols,coeff in p: z[cols]+=coeff
            (eq if iseq else ub).append(csr_matrix(z.reshape(1,-1)))
            (self.be if iseq else self.bu).append(b)
        def row(c,co=1):return (self.base[c],co)
        add([(self.base,1)],39,True)
        w=np.arange(n,n+17);bcol=w+17
        # W=rootWeight+sum W_y; B=rootWeight+sum B_y, total score on rooted rows.
        with (out/f'domain_{root}.txt').open() as f:
            _,_,self.W,*fixed=map(int,next(f).split());assert sum(fixed)==self.W
            for j in range(17):
                s,jj,nn=next(f).split();assert int(jj)==j
                z=np.loadtxt(f,max_rows=int(nn),ndmin=2,dtype='int32')
                dg=z[:,0];ww=z[:,1];bb=z[:,2:].sum(axis=1);m=1<<j
                dc=(R&m)!=0; rdeg=int(((K&m)!=0).sum());self.dcols.append(dc)
                add([row(dc)],15-rdeg);add([row(dc,-1)],rdeg-minimum)
                # W_y can upper bound the mathematical W_y; hulls for both signs of B remain valid.
                grades=np.unique(dg);assert len(grades)>1
                for a,b in ((1,0),(0,1),(0,-1),(1,1),(1,-1),(2,-1),(1,3),(1,-3),(3,1),(3,-1)):
                    obj=a*ww+b*bb
                    h=concave_hull(grades,[int(obj[dg==t].max()) for t in grades])
                    for (v0,u0),(v1,u1) in zip(h,h[1:]):
                        dx=v1-v0;du=u1-u0
                        add([(w[j],a*dx),(bcol[j],b*dx),row(dc,-du)],dx*u0+du*(rdeg-v0))
        add([(bcol,1),(self.base,6*self.k)],6*56*16-self.W,True)
        add([(w,-1)],self.W-12228)
        add([(w,-1),(self.base,-6*(self.k+self.g))],self.W-18480)
        add([(self.base,1*self.k)],16*19)
        self.cap_patterns=[]
        for t in K:
            vs=bits(t);tag=0
            for v in vs:
                code=sum(int((f&t)==(1<<v))+4*int((f&t)==(t^(1<<v))) for f in K if f!=t)
                tag=8*tag+code
            options=words()[tag]
            # Extreme upper/lower marginals for every union of trace classes. Count positivity only once.
            tr=sum((1<<k)*((R&(1<<v))!=0) for k,v in enumerate(vs))
            self.cap_patterns.append((tr,options))
            for j in [1<<u for u in range(8)]+[255^(1<<u) for u in range(8)]:
                pick=[u for u in range(8) if j>>u&1]
                add([row(np.isin(tr,pick))],int(options[:,pick].sum(axis=1).max()))
        # Rank-two links are simple graphs with maximum degree two and no three-edge matching.
        for q in combinations(range(17),2):
            m=sum(1<<v for v in q)
            add([row((R&m)==m)],6-int(((K&m)==m).sum()))
        for q in combinations(range(17),3):
            m=sum(1<<v for v in q)
            add([row((R&m)==m)],2-int(((K&m)==m).sum()))
        self.eq=vstack(eq,format='csr');self.ub=vstack(ub,format='csr')
        self.be=np.asarray(self.be);self.bu=np.asarray(self.bu)
        self.obj=np.zeros(self.nvar);self.obj[w]=-1;self.obj[:n]=-6*(self.k+self.g)
        self.orbits=np.memmap(out/f'pairs_{root}.bin',mode='r',dtype='int32',shape=(n,n))
        _,self.reps,self.mult=np.unique(np.diag(self.orbits),return_index=True,return_counts=True)
        self.reps=np.array(sorted(self.reps))
    def test(self,i,seconds=10):
        R=self.R;n=len(R);s=R[i];avail=self.orbits[i]>=0
        rest=np.arange(n)[avail]; nv=len(rest)
        cols=np.r_[rest,np.arange(n,self.nvar)]
        # If R is present, its disjoint outside partners give a strict integer upper bound on their count.
        D=(s&R)==0
        extra=csr_matrix(np.r_[D,np.zeros(34)].reshape(1,-1))
        m=vstack([self.ub,extra]).tocsr()[:,cols];rhs=np.r_[self.bu,self.g[i]-self.k[i]]
        lo=np.zeros(nv+34,dtype='int32');lo[np.where(rest==i)[0]]=1
        hi=np.r_[np.ones(nv,dtype='int32'),np.repeat(1600,34)]
        sol=linprog(self.obj[cols],A_eq=self.eq[:,cols],b_eq=self.be,A_ub=m,b_ub=rhs,bounds=np.column_stack([lo,hi]),method='highs',options={'threads':1,'time_limit':seconds})
        print(self.root,'row',int(s),'k,gcap',int(self.k[i]),int(self.g[i]),'variables',len(cols),'status',sol.status,'upper',None if sol.fun is None else round(self.W-sol.fun,4),flush=True)
        if sol.status==2:
            # Produce a separating price by minimizing common relaxation for all inequalities with fixed equalities relaxed both ways.
            from scipy.sparse import hstack
            A=vstack([m,self.eq[:,cols],-self.eq[:,cols]],format='csr').astype('int64')
            rhs=np.r_[rhs,self.be,-self.be].astype('int64')
            mat=hstack([A,-np.ones((len(rhs),1))],format='csr')
            c=np.r_[np.zeros(len(cols)),1]
            phase=linprog(c,A_ub=mat,b_ub=rhs,bounds=list(zip(lo,hi))+[(0,None)],method='highs',options={'threads':1,'time_limit':30})
            if phase.status==0:
                q=np.rint(-phase.ineqlin.marginals*10000000).astype('int64').clip(min=0)
                v=A.T@q; margin=int(np.maximum(v,0)@lo+np.minimum(v,0)@hi-rhs@q)
                if margin>0:
                    np.savez_compressed(out/f'conditional_{self.root}_{s}.npz',price=q,margin=margin)
                    print(self.root,'certified exclusion',int(s),margin,flush=True)
            return
if __name__=='__main__':
    m=Model(int(sys.argv[1]));print('root',m.root,len(m.reps),'exterior classes',flush=True)
    ordered=sorted(m.reps,key=lambda i:(-(int(m.R[i])>>12).bit_count(),-m.k[i],m.R[i]))
    for j in ordered[:int(sys.argv[2])]:m.test(j)
