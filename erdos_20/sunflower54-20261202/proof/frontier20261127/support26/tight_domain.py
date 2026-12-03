"""Exact integral reduced-cost pruning on a specified support size."""
import sys,json
import numpy as np
from scipy.sparse import coo_matrix,vstack
from scipy.optimize import linprog
from corner_support import here,T,d,score,build
def run(name,target):
    src=json.loads((here/name).read_text());n,m,old,s=[src[k] for k in ('members','maximum','support_cap','strength')]
    L=src['scale'];z=np.array(src['token_prices'],dtype='int64');H=src['maximum_price'];W=src['moment_price'];floor={55:11952,56:12492}[n]
    stars,rows=build(n,m,5,0,min(old,target),s,True);sd=np.array([dd for dd,ts,w in stars]);sw=np.array([w for dd,ts,w in stars],dtype='int64')
    sk=np.full((len(stars),m),len(z),dtype='int16')
    for i,(_,ts,_) in enumerate(stars):sk[i,:len(ts)]=ts
    S=np.arange(len(stars));R=np.arange(len(rows));zp=np.r_[z,0]
    st=L-zp[sk].sum(1)+W*sw-(sd==m)*H
    rt=np.empty(len(rows),dtype='int64')
    for j in range(0,len(rows),40000):rt[j:j+40000]=z[rows[j:j+40000]].sum(1)
    step=0
    while len(S) and len(R):
        a=int(st[S].max());b=int(rt[R].max());gap=H-W*floor+target*a+n*b-target*L
        print(n,m,'target',target,'iteration',step,'star',len(S),'row',len(R),'gap',gap,flush=True)
        if gap<0 or not np.any(sd[S]==m):print('excluded by integer envelope',flush=True);return
        S0=S;R0=R;S=S[a-st[S]<=gap];R=R[b-rt[R]<=gap]
        supplies=np.zeros(len(z)+1,dtype=bool);supplies[np.unique(sk[S])]=True
        R=R[supplies[rows[R]].all(1)];needed=np.zeros(len(z)+1,dtype=bool);needed[np.unique(rows[R])]=True;needed[-1]=True
        S=S[needed[sk[S]].all(1)];step+=1
        if len(S)==len(S0) and len(R)==len(R0):break
    if not len(S) or not len(R):print('excluded by empty domain',flush=True);return
    print('fixed point',len(S),len(R),flush=True)
    if len(S)+len(R)>55000:return
    # Exact support, incidence token equality, moment floor and exact row count.
    tok=np.unique(rows[R]);idx={t:i for i,t in enumerate(tok)};k=len(tok);nr=len(R);ns=len(S)
    ii=[];jj=[];vv=[]
    def add(i,j,v):ii.append(i);jj.append(j);vv.append(v)
    for j,si in enumerate(S):
        for v in sk[si]:
            if v!=len(z):add(idx[v],j,1)
        add(k,j,1);add(k+2,j,int(sd[si]==m));add(k+3,j,-int(sw[si]))
    for j,ri in enumerate(R,ns):
        for t in rows[ri]:add(idx[t],j,-1)
        add(k+1,j,1)
    A=coo_matrix((vv,(ii,jj)),shape=(k+4,ns+nr),dtype='int64').tocsr();rhs=np.array([0]*k+[target,n,1,-floor],dtype='int64')
    sign=[(-1,1)]*(k+2)+([(-1,1)] if m>=16 else [(-1,0)])+[(0,1)]
    result=linprog(rhs.astype(float),A_ub=-A.T,b_ub=np.zeros(ns+nr),bounds=sign,method='highs',options={'threads':1,'time_limit':90})
    if not result.success or result.fun>=-1e-8:print('finite marginal system open',flush=True);return
    y=np.rint(result.x*10**7).astype('int64');assert y[-1]>=0 and (m>=16 or y[-2]<=0)
    cost=int(rhs@y)-target*min(0,int((A.T@y)[:ns].min()))-n*min(0,int((A.T@y)[ns:].min()))
    print('integer infeasibility upper',cost,'strict',cost<0,flush=True)
    if cost<0:(here/f'tight_{n}_{m}_{target}_s{s}.json').write_text(json.dumps(y.tolist())+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
