"""Exact-price reduction with one specified integral point-link or one specified row."""
from integer_families import Domain, here, INF, T, score
import argparse,json
import numpy as np

def star_tail(cells, high, low, cap):
    table=np.full((29,cap+1),-INF,dtype=np.int64)
    table[0,0]=0
    for top in [True]*high+[False]*low:
        nxt=np.full_like(table,-INF)
        for (x,y),v in cells.items():
            if (x==0)!=top or x>28 or y>cap:continue
            np.maximum(nxt[x:,y:],table[:29-x,:cap+1-y]+v,out=nxt[x:,y:])
        table=nxt
    return table

def row_tail(cells,n,target,need_low):
    a=np.full(target+1,-INF,dtype=np.int64)
    a[0]=0
    for j in range(n):
        b=np.full_like(a,-INF)
        for e,v in cells.items():
            if e>target or need_low and j==0 and e<2:continue
            np.maximum(b[e:],a[:target+1-e]+v,out=b[e:])
        a=b
    return a

def solve(dom,h,D,price,return_masks=False):
    cap=18*852-28*dom.slope-(12432+6*D)
    ds=np.array([14-k for k,_,w in dom.stars])
    ls=np.array([852-(14-k)*dom.slope-w for k,_,w in dom.stars])
    st=-np.r_[price,0][dom.ids].sum(1)
    rw=price[dom.rows].sum(1)
    possible=(ls<=cap)
    good=np.full(len(rw),True)
    for iteration in range(100):
        if not possible.any() or not good.any():return -INF,iteration,[]
        cells={}
        for i in np.flatnonzero(possible):
            key=(ds[i],ls[i]);cells[key]=max(cells.get(key,-INF),st[i])
        rcells={e:int(rw[good&(dom.rowdef==e)].max()) for e in np.unique(dom.rowdef[good])}
        high=star_tail(cells,h-1,18-h,cap)
        low=star_tail(cells,h,17-h,cap)
        rem0=row_tail(rcells,55,D,False);rem1=row_tail(rcells,55,D,True)
        # One designated row whose deficit is at least two, in a choice of 56.
        R=max((v+rem0[D-e] for e,v in rcells.items() if 2<=e<=D),default=-INF)
        sfix=np.full(len(st),-INF,dtype=np.int64)
        for ishigh,tail in ((True,high),(False,low)):
            ii=np.flatnonzero(possible&((ds==0)==ishigh))
            sfix[ii]=st[ii]+tail[28-ds[ii],cap-ls[ii]]
        S=sfix.max()
        print('step',h,D,iteration,'stars',sum(possible),'rows',sum(good),'ceiling',S+R,flush=True)
        if S+R<0:return int(S+R),iteration,[]
        new_s=possible&(sfix+R>=0)
        rfix=rw+np.where(dom.rowdef>=2,rem0[D-dom.rowdef],rem1[D-dom.rowdef])
        new_r=good&(rfix+S>=0)
        present=np.zeros(len(T)+1,dtype=bool);present[dom.ids[new_s].ravel()]=True
        new_r&=present[dom.rows].all(axis=1)
        present[:]=False;present[dom.rows[new_r].ravel()]=True;present[-1]=True
        new_s&=present[dom.ids].all(axis=1)
        if np.array_equal(new_s,possible) and np.array_equal(new_r,good):
            return int(S+R),iteration,(new_s,new_r) if return_masks else [int(sum(new_s)),int(sum(new_r))]
        possible,good=new_s,new_r
    raise RuntimeError('non-terminal iteration limit')

if __name__=='__main__':
    dom=Domain()
    for h in (8,9,10,11):
        for D in (10,12,14,16):
            p=here/f'integer_price_h{h}_d{D}.json'
            price=np.array(json.loads(p.read_text())['prices'],dtype=np.int64) if p.exists() else dom.seed
            gap,it,survivors=solve(dom,h,D,price)
            print('final',h,D,gap,it,survivors,flush=True)
