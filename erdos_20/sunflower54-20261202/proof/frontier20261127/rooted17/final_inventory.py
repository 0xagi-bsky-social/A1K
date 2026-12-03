"""Whole-star moment and two-colored incidence transport for the last 17-root."""
import argparse,json,sys
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.optimize import linear_sum_assignment,linprog
from scipy.sparse import coo_matrix
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'support26'))
from corner_support import build,T,d,singleton,score
L=10**7;FLOOR=12492
root=list(map(int,(here/'complete_56_18.roots').read_text().splitlines()[9].split()))
assert root[:3]==[9,1257,12]
role_counts=Counter(root[3:15]);role_counts[0]=5
tokens=Counter(root[15:]);tokens[-1]=39
def inventory(k,n,total,hist):
    if k==14:
        if total==n*k:yield (*hist,n)
        return
    for v in range(n+1):
        if (n-v)*(k+1)<=total-k*v<=(n-v)*14:
            yield from inventory(k+1,n-v,total-k*v,(*hist,v))

def assignment(left,right,M):
    if not left:return 0
    costs=M[np.ix_(left,right)];i,j=linear_sum_assignment(costs,maximize=True)
    # Check an integer dual certificate for the assignment bound.
    reorder=costs[i[np.argsort(j)]]
    v=np.zeros(len(left),dtype=np.int64);gap=reorder-reorder.diagonal()[:,None]
    for _ in range(len(left)):
        q=(v[:,None]+gap).max(0)
        if (q==v).all():break
        v=q
    u=(reorder-v[None,:]).max(1)
    assert int(u.sum()+v.sum())==int(costs[i,j].sum())
    return int(u.sum()+v.sum())

def run(mode):
    nt=len(T);stars=[]
    for l in (here/'complete_56_18.signatures').open():
        g,k,w,*ts=map(int,l.split())
        if k>=10 and g in role_counts:stars.append((g,k,w,ts))
    _,raw=build(56,17,9,0,18,56,True)
    use=(d[raw].min(1)>=10);raw=raw[use];h=np.full(len(raw),-1,dtype=np.int32)
    has=(d[raw]==17).any(1)
    h[has]=raw[has][d[raw[has]]==17]
    ok=np.isin(h,list(tokens));raw=raw[ok];h=h[ok];has=has[ok]
    # Encode a high row's three ordinary corners with a different token alphabet.
    rows=raw.astype(np.int32);rows[has[:,None]&(d[raw]!=17)]+=nt
    rows[d[raw]==17]=nt*2
    rw=score[raw].sum(1)
    roles=sorted(role_counts);gs={g:j for j,g in enumerate(roles)}
    fixed=[gs[g] for g in roles for _ in range(role_counts[g])]
    best=np.full((len(roles),5),-10**6,dtype=np.int64)
    for g,k,w,ts in stars:best[gs[g],k-10]=max(best[gs[g],k-10],w)
    print('root',9,'used role types',role_counts,'ordinary links',len(stars),'root and exterior row types',len(rows),'weights',best.tolist(),flush=True)
    for key in inventory(10,17,207,()):
        degs=[j for j,q in enumerate(key) for _ in range(q)]
        possible=assignment(fixed,degs,best)+1257
        if possible<FLOOR:
            print('hist',key,'excluded by role weight',possible,flush=True);continue
        thresholds={}
        for g in roles:
            for j,q in enumerate(key):
                if q:
                    left=fixed.copy();left.remove(gs[g]);right=degs.copy();right.remove(j)
                    thresholds[g,j+10]=FLOOR-1257-assignment(left,right,best)
        S=[s for s in stars if s[2]>=thresholds.get((s[0],s[1]),10**6)]
        take=np.ones(len(rows),dtype=bool)
        for j,k in enumerate(key):
            if k<4:take&=(d[raw]==j+10).sum(1)<=k
        rr=rows[take];mm=h[take];ww=rw[take]
        while True:
            nz=np.zeros(nt*2+1,dtype=bool);nz[rr.ravel()]=True
            S=[s for s in S if nz[s[3]].all()]
            nz[:]=False;nz[-1]=True
            for s in S:nz[s[3]]=True
            keep=nz[rr].all(1)
            if keep.all():break
            rr=rr[keep];mm=mm[keep];ww=ww[keep]
        if set(s[0] for s in S)!=set(roles) or set(mm)!=set(tokens) or not all(
            q==0 or any(s[1]==j+10 for s in S) for j,q in enumerate(key)):
            print('hist',key,'empty required group after physical pruning',flush=True);continue
        upper=possible
        # Re-price all selected star/row maxima, plus exact degree and graph inventories.
        if mode=='quick':
            print('hist',key,'open after scalar filter',possible,'links',len(S),'rows',len(rr),flush=True);continue
        active=np.unique(rr[rr!=2*nt]);tkmap=np.full(2*nt+1,-1,dtype=np.int32);tkmap[active]=np.arange(len(active))
        kk=len(active);gc=kk;gd=gc+len(roles);gr=gd+5;gt=gr+len(tokens)
        ri={t:gr+i for i,t in enumerate(tokens)}
        target=np.r_[np.zeros(kk),[role_counts[g] for g in roles],key,list(tokens.values()),FLOOR-1257,FLOOR,1].astype(np.int64)
        I=[];J=[];V=[]
        def add(i,j,v):I.append(i);J.append(j);V.append(v)
        for i,(g,k,w,ts) in enumerate(S):
            for t in ts:add(i,tkmap[t],1)
            add(i,gc+gs[g],1);add(i,gd+k-10,1);add(i,gt,w)
        nr=len(S);ns=len(rr);i,j=np.nonzero(rr!=nt*2);idx=nr+np.arange(ns)
        I=np.r_[I,nr+i,idx,idx,idx];J=np.r_[J,tkmap[rr[i,j]],[ri[t] for t in mm],np.full(ns,gt+1),np.full(ns,gt+2)]
        V=np.r_[V,-np.ones(len(i)),np.ones(ns),ww,ww//6-37>=2].astype(np.int64)
        A=coo_matrix((V,(I,J)),shape=(nr+ns,len(target))).tocsr()
        groups=[(np.array([i for i,s in enumerate(S) if s[0]==g]),role_counts[g]) for g in roles]
        groups += [(np.flatnonzero(mm==t)+nr,k) for t,k in tokens.items()]
        cut=set()
        for v,k in groups:cut.update(v[np.linspace(0,len(v)-1,min(len(v),100),dtype=int)])
        cert=here/('last17_'+'_'.join(map(str,key))+'.json')
        for it in range(34):
            ix=np.array(sorted(cut))
            box=[(-1,1)]*kk+[(-12,12)]*(gt-kk)+[(-0.15,0),(-0.15,0),(-1,0)]
            if mode=='check':
                if not cert.is_file():print('hist',key,'unresolved',flush=True);break
                v=np.array(json.loads(cert.read_text())['p'],dtype=np.int64)
            else:
                y=linprog(target.astype(float),A_ub=-A[ix],b_ub=np.zeros(len(ix)),bounds=box,method='highs-ds',options={'threads':1,'time_limit':20})
                if not y.success:print('hist',key,'timeout at',it,flush=True);break
                if y.fun>=-1e-7:print('hist',key,'fractional relaxation feasible',it,flush=True);break
                v=np.rint(y.x*L).astype(np.int64)
            assert max(v[-3:])<=0
            allv=A@v
            bound=int(target@v-sum(k*min(allv[ix]) for ix,k in groups))
            if bound<0:
                if mode!='check':cert.write_text(json.dumps(dict(degrees=key,upper=bound,p=v.tolist()))+'\n')
                print('hist',key,'strict',bound,'links',nr,'rows',ns,flush=True);break
            if mode=='check':raise ValueError((key,bound))
            before=len(cut)
            for ix,k in groups:
                amt=min(100,len(ix));cut.update(ix[np.argpartition(allv[ix],amt-1)[:amt]])
            if len(cut)==before:print('hist',key,'unresolved terminal',bound,flush=True);break
        else:print('hist',key,'iteration limit',flush=True)
if __name__=='__main__':run(sys.argv[1])
