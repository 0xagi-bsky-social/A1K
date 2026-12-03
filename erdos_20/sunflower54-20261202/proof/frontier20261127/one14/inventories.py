"""Reprice exact degree inventories of a 55-family with just one degree-fourteen site."""
from collections import defaultdict,Counter
from pathlib import Path
import json,sys
import numpy as np
from scipy.sparse import csc_matrix
H=Path(__file__).resolve().parent;sys.path.insert(0,str(H.parent/'support'))
from project_support import build,Q,data

def main():
    (start,ix,val,ub,obj),rhs,eq,nr=build(55,14,14,7);rhs[-6]=0;rhs[-3]=-11940
    tok,stars,stats=data();order=[i for i,t in enumerate(tok) if t[0]<=7]+[i for i,t in enumerate(tok) if 7<t[0]<=14]
    M=csc_matrix((val,ix,start),shape=(len(rhs),len(obj)),dtype='int64');scale,terms,expected=json.loads((Q/'sector55_14_14_0.json').read_text());y=np.zeros(len(rhs),dtype='int64')
    for k,v in terms:y[k]=v
    assert min(y[eq:])>=0 and int(np.max(abs(y)))*int(abs(M).sum(axis=0).max())<2**62
    basic=sum(int(v)*int(p) for p,v in zip(y,rhs));surplus=scale*obj.astype('int64')-M.T@y
    U=ub.copy();private=np.flatnonzero(np.asarray(M[-6,:].toarray()).ravel());assert len(private)==1;U[private]=0
    assert basic+sum(int(U[j])*int(surplus[j]) for j in np.flatnonzero(surplus>0))==expected
    pool=defaultdict(list)
    for j in range(len(U)):
        if U[j]==0:continue
        if obj[j]:group=int(M[0,j])
        else:
            small=[tok[order[k-1]][0] for k,v in zip(ix[start[j]:start[j+1]],val[start[j]:start[j+1]]) if 1<=k<=len(order) and v<0 and tok[order[k-1]][0]<=6]
            assert len(small)<=1
            group=-small[0] if small else 0
        pool[group].append((int(surplus[j]),int(U[j])))
    tariffs={}
    for key,bag in pool.items():
        acc=[0]
        for r,lim in sorted(bag,reverse=True):
            for _ in range(min(lim,56-len(acc))):acc.append(acc[-1]+r)
            if len(acc)>=56:break
        tariffs[key]=acc
    phys=Q.parents[1]/'frontier20261120_push'/'next'/'stars.txt';W=defaultdict(lambda:defaultdict(int))
    for l in phys.open():
        d,span,w,*_=map(int,l.split());
        for n in (17,18,19):
            if span<n:W[n][d]=max(W[n][d],w)
    def search(n,d,sz,m,energy,h):
        if m<d*sz or m>13*sz:return
        if d==13:
            if m!=13*sz or energy+sz*W[n][13]<11940:return
            yield tuple(h+[sz,1]);return
        for k in range(sz+1):yield from search(n,d+1,sz-k,m-k*d,energy+k*W[n][d],h+[k])
    survivors=[];summ=Counter()
    for n in (17,18,19):
        for h in search(n,2,n-1,206,W[n][14],[]):
            summ[n,'before']+=1;cost=basic;used=0
            for d,ct in enumerate(h,2):
                if not ct:continue
                cost+=tariffs[d][ct]
                if d<=6:
                    if -d not in tariffs:cost=-10**25;break
                    used+=d*ct;cost+=tariffs[-d][d*ct]
            if used>55:continue
            cost+=max(tariffs.get(0,[0])[:56-used])
            if cost>=n*scale:
                summ[n,'survives']+=1;survivors.append([n,h,cost])
    (H/'degree_inventory.json').write_text(json.dumps(survivors,separators=(',',':'))+'\n');print('full support upper',expected,'/',scale,'sectors',dict(summ),flush=True)
if __name__=='__main__':main()
