"""Price an exact twenty-site degree histogram in the full four-corner relaxation."""
from collections import Counter,defaultdict
from pathlib import Path
import json,sys
from min_three_support import ns,HERE
import numpy as np

W=[0,3,18,39,72,111,162,219,288,359,442,533,636,741,858]
def candidates(k=20):
    def go(d,points,inc,energy,hist):
        if inc<d*points or inc>14*points:return
        if d==14:
            if inc==14*points and energy+points*W[d]>=12468:
                yield tuple(hist+[points])
            return
        for n in range(points+1):
            yield from go(d+1,points-n,inc-n*d,energy+n*W[d],hist+[n])
    yield from go(3,k,224,0,[])

def setup():
    (pre,ix,val,ub,obj),rhs,eq,nrows=ns['build'](56,14,17)
    tok,_,_=ns['data']();low=[t for t,x in enumerate(tok) if x[0]<=6]
    groups=[]
    for j in range(len(ub)):
        col=dict(zip(ix[pre[j]:pre[j+1]].tolist(),val[pre[j]:pre[j+1]].tolist()))
        if obj[j]:
            d=col[0];assert 3<=d<=14;groups.append(('star',d))
        else:
            ts=[i for i,v in col.items() if 1<=i<=len(low) and v<0]
            assert len(ts)==1 and col[ts[0]]==-1
            groups.append(('row',tok[low[ts[0]-1]][0]))
    return (pre,ix,val,ub,obj),rhs,eq,groups

def tariffs(du,tab,scale,groups):
    pre,ix,val,ub,obj=tab;allcost=defaultdict(list)
    for j in range(len(ub)):
        paid=sum(int(a)*du[int(i)] for i,a in zip(ix[pre[j]:pre[j+1]],val[pre[j]:pre[j+1]]))
        residual=scale*int(obj[j])-paid
        allcost[groups[j]].append((residual,int(ub[j])))
    scores={}
    for group,pool in allcost.items():
        sums=[0]
        for value,limit in sorted(pool,reverse=True):
            while limit and len(sums)<=57:
                sums.append(sums[-1]+value);limit-=1
            if len(sums)>57:break
        scores[group]=sums
    return scores

def check():
    tab,rhs,eq,groups=setup()
    scale,items,original=json.loads((HERE/'min_three_support.json').read_text())
    du=[0]*len(rhs)
    for j,z in items:du[j]=z
    scores=tariffs(du,tab,scale,groups);floor=20*scale
    basic=sum(int(r)*z for r,z in zip(rhs,du));open_= [];count=0
    for hist in candidates():
        count+=1;cost=basic
        for i,n in enumerate(hist):
            d=3+i;cost+=scores['star',d][n]
            if d<=6:cost+=scores['row',d][d*n]
        if cost>=floor:open_.append([hist,cost])
    (HERE/'twenty_inventory_open.json').write_text(json.dumps(open_,separators=(',',':'))+'\n')
    print('moment-compatible twenty-site degree histograms',count,'open after integer profile pricing',len(open_),flush=True)
    if open_:print('top',max(open_,key=lambda item:item[1]),flush=True)

if __name__=='__main__':check()
