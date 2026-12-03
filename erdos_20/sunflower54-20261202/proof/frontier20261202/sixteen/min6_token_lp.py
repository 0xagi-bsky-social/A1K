from collections import Counter
from coverage import here
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,hstack,eye
import sys
hist={6:2,7:4,14:1,15:10,16:1}

def model(i):
    stars=[list(map(int,l.split())) for l in (here/'min6_stars.txt').open()]
    stars=[s for s in stars if s[1]==-1 or s[1]==i]
    rows=[list(map(int,l.split())) for l in (here/'min6_rows.txt').open()]
    for turn in range(200):
        lens=len(stars),len(rows);offered={x for s in stars for x in s[3:]}
        rows=[r for r in rows if all(x in offered for x in r[1:])]
        m={x:1000 for x in offered}
        for r in rows:
            for x in r[1:]:m[x]=min(m[x],r[0])
        good=[s for s in stars if all(m[x]!=1000 for x in s[3:])]
        if any(all(s[0]!=d for s in good) for d in hist) or not rows:return None,turn
        cap={d:max(s[2] for s in good if s[0]==d) for d in hist}
        ub=sum(hist[d]*v for d,v in cap.items())
        if ub<12228:return None,('weight',ub)
        delta=(ub-12210)//6;delta-=(delta%2==0)
        good=[s for s in good if ub-cap[s[0]]+s[2]>=12228 and sum(m[x] for x in s[3:])<=delta]
        if any(all(s[0]!=d for s in good) for d in hist):return None,('grade',turn)
        score=lambda s:2*s[2]-3*sum(m[x] for x in s[3:])
        bound={d:max(score(s) for s in good if s[0]==d) for d in hist};u=sum(hist[d]*v for d,v in bound.items())
        if u<24420:return None,('priced',u)
        stars=[s for s in good if u-bound[s[0]]+score(s)>=24420];rows=[r for r in rows if r[0]<=delta]
        if lens==(len(stars),len(rows)):break
    else:raise ValueError('convergence')
    tok=sorted({x for s in stars for x in s[3:]});atlas={x:a for a,x in enumerate(tok)};label=['rows',*sorted(hist),*tok];nt=len(tok);j=1+len(hist);a=[];b=[];c=[];w=[];ub=[]
    def value(row,col,integer):
        a.append(row);b.append(col);c.append(integer)
    for col,s in enumerate(stars):
        value(label.index(s[0]),col,1);w.append(s[2]);ub.append(hist[s[0]])
        for t,h in Counter(s[3:]).items():value(j+atlas[t],col,h)
    for h,r in enumerate(rows):
        col=len(stars)+h;value(0,col,1);w.append(0);ub.append(55)
        for t,h in Counter(r[1:]).items():value(j+atlas[t],col,-h)
    A=coo_matrix((c,(a,b)),shape=(len(label),len(w))).tocsr();rhs=np.array([55,*[hist[d] for d in sorted(hist)],*[0]*nt],dtype='int64')
    print(i,'tokens',nt,'stars',len(stars),'rows',len(rows),'delta',delta,flush=True)
    return (A,rhs,np.array(w,dtype='int64'),np.array(ub,dtype='int64')),None

def solve(i):
    data,ended=model(i)
    if data is None:print(i,'integer termination',ended,flush=True);return
    A,b,w,u=data;kw={'threads':1,'time_limit':60}
    sol=linprog(-w,A_eq=A,b_eq=b,bounds=(0,None),method='highs',options=kw);print(i,sol.status,sol.fun,flush=True)
    if sol.status==2:
        nr=A.shape[0];I=eye(nr,format='csr')
        res=linprog(np.r_[np.zeros(len(w)),np.ones(2*nr)],A_eq=hstack([A,I,-I]),b_eq=b,bounds=(0,None),method='highs',options=kw)
        if res.success:
            scale=10**6;p=np.rint(res.eqlin.marginals*scale).astype('int64');surplus=int(b@p-np.maximum(0,A.T@p)@u)
            print(i,'exact infeasibility numerator',surplus,'scale',scale,flush=True)
            if surplus>0:np.savez(here/f'min6_no_{i}.npz',p=p,scale=scale,margin=surplus)
    elif sol.success:
        scale=10**6;p=np.rint(-sol.eqlin.marginals*scale).astype('int64');upper=int(b@p+np.maximum(0,w*scale-A.T@p)@u)
        print(i,'exact max upper',upper,scale,'target',12228*scale,flush=True)
        if upper<12228*scale:np.savez(here/f'min6_no_{i}.npz',p=p,scale=scale,upper=upper)
if __name__=='__main__':
    for k in sys.argv[1:]:solve(int(k))
