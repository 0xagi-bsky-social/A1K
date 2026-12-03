"""Support prices after the universal three-singleton bound and the degree-two classification."""
from array import array
from collections import Counter
import json,sys
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

here=Path(__file__).resolve().parent
old=here.parents[1]/'frontier20261120_push'/'next'
T=np.loadtxt(old/'tokens.txt',dtype='int16')
d=T[:,0];rep=(T[:,1:]//4).sum(axis=1);dbl=(T[:,1:]%4).sum(axis=1)
singleton=d-1-rep-dbl;score=3*(d+singleton)-rep

def build(n,m,cut,pcap,site_cap,strength,only_domain=False):
    moment={55:11952,56:12492}[n];rf=6*(n+1-20)
    degree2=0 if n==56 and m!=17 or n==55 and m==14 else (1 if n==56 else site_cap)
    if strength and n==56 or strength in (4,5):degree2=0
    minimum=n-52 if strength in (4,5) else 1
    if strength==5 and m in (14,15):minimum=n-(49 if m==14 else 51)
    forbidden=None
    fine=40<=strength<=60
    if strength in (59,60):assert (n,m,site_cap)==(56,15 if strength==59 else 16,18)
    if strength in (57,58):assert (n,m,site_cap)==(55,15 if strength==57 else 16,19)
    second14=strength in (42,44,46,48,50,52,54,56)
    if fine:
        minimum=max(n-51,n-49 if m==14 else 0);degree2=0
        if strength>=43 and n==56 and m==14:minimum=8
        if second14:
            assert m==17
            minimum=n-50
        if strength>=47:
            minimum=max(minimum,6 if n==56 else 4,n-49 if second14 else 0)
        if strength>=49:
            minimum=max(minimum,n-50)
        if strength>=53:minimum=max(minimum,n-49,n-48 if second14 else 0)
        if strength in (57,58):minimum=max(minimum,7)
        if strength in (59,60):minimum=max(minimum,8)
        forbidden=np.zeros((21,11,11,11),dtype=bool)
        cases=(here.parent/'structure/opposite_pair_cases.txt') if strength>=45 else here/'trace_exclusions_62.txt'
        for line in cases.read_text().splitlines():
            a,b,c,g=map(int,line.split()[:4]);forbidden[g,a:,b:,c:]=True
    f=(here.parent/'support/all55_cap18.bin') if n==55 else (here/'all56_cap18.bin')
    stars=[]
    for line in (old/'stars.txt').open():
        degree,span,energy,*ts=map(int,line.split())
        if degree>m or degree<minimum or span>=site_cap or degree==1 and not pcap or degree==2 and not degree2:continue
        if second14 and degree==15:continue
        if m>=16 and degree in range(16,m) or m==18 and degree==15:continue
        if n==56 and m==14 and degree<(6 if strength else 5):continue
        stars.append((degree,tuple(ts),energy))
    stars=sorted(set(stars));all_r=np.memmap(f,mode='r',dtype='<u2').reshape(-1,4)
    blocks=[]
    for start in range(0,len(all_r),40000):
        ts=np.asarray(all_r[start:start+40000]);D=d[ts];S=singleton[ts];sc=score[ts].sum(axis=1)
        g=n+1-sc//6;assert np.all(sc%6==0)
        take=(D.max(1)<=m)&((D>=16).sum(1)<=1)&(S.sum(1)-S.min(1)+2*g<=(64 if m==14 and n==56 else 66))
        if m>=16:take&=~(((D>=16)&(D<m)).any(1))
        if m==18:take&=~(D==15).any(1)
        if n==56 and m==14:take&=D.min(1)>=(6 if strength else 5)
        if strength:
            excess=S.sum(1)-S.min(1)+2*g
            if fine:
                ordered=np.sort(S,axis=1)
                take&=(excess<=62)&(ordered[:,1]<9)&(D.min(1)>=minimum)
                take&=~forbidden[g,ordered[:,3],ordered[:,2],ordered[:,1]]
                if strength>=41:take&=ordered[:,2]<9
                if second14:take&=~(D==15).any(1)
                if strength>=43:
                    take&=(ordered[:,3]+ordered[:,2]<=17)
                    pair_degrees=np.partition(D,1,axis=1)[:,:2].sum(1)
                    take&=pair_degrees>=n-(38 if strength>=45 else 39)
                if strength>=45 and m==17:
                    take&=~((D==17).any(1)&((D!=17)&(S>=9)).any(1))
                if strength>=47:
                    take&=(excess<=61)&(ordered[:,2]+ordered[:,3]<=16)&~((ordered[:,3]>=9)&(ordered[:,2]>=8))
                    if m==17:take&=~((D!=17)&(S>=9)).any(1)
                if strength>=51:
                    take&=(excess<=60)&(ordered[:,2]<8)
                    if n==56 or m<=15:take&=pair_degrees>=n-37
                if strength>=53:
                    take&=~((g==19)&(((ordered[:,3]>=8)&(ordered[:,2]>=7)&(ordered[:,1]>=7))|
                                        ((ordered[:,3]>=10)&(ordered[:,2]>=6)&(ordered[:,1]>=6))))
                if strength>=55:
                    take&=~((g==19)&(ordered[:,3]>=9)&(ordered[:,2]>=7)&(ordered[:,1]>=6))
            elif strength==30:
                ordered=np.sort(S,axis=1)
                take&=(excess<=63)|((g==20)&(ordered[:,1:]==8).all(1))
                take&=ordered[:,1]<9
            elif strength>=2:
                take&=excess<=67-strength
                if strength in (4,5):
                    take&=(D.min(1)>=minimum)&((S>=9).sum(1)<3)
            else:
                sorted_u=np.sort(S,axis=1)
                only=(g==20)&(sorted_u[:,1]==7)&(sorted_u[:,2]==9)&(sorted_u[:,3]==10)
                take&=(excess<=65)|only
        if not pcap:take&=D.min(1)>1
        else:take&=~((D.min(1)==1)&(rep[ts].sum(1)==0))
        if not degree2:take&=~(D==2).any(1)
        if degree2==1:take&=(D==2).sum(1)<=1
        blocks.append(np.array(ts[take],copy=True))
    rows=np.vstack(blocks)
    # Publishing support to a token never present in a whole row cannot help a real family.
    while True:
        alive=np.zeros(len(T),dtype=bool);alive[np.unique(rows)]=True
        stars=[s for s in stars if alive[list(s[1])].all()]
        avail=np.zeros(len(T),dtype=bool)
        for _,ts,_ in stars:avail[list(ts)]=True
        keep=avail[rows].all(axis=1)
        if keep.all():break
        rows=rows[keep]
    if only_domain:return stars,rows
    full=len(rows);rows=rows[d[rows].min(axis=1)<=cut]
    lo=np.flatnonzero(avail&(d<=cut));hi=np.flatnonzero(avail&(d>cut));order=np.r_[lo,hi]
    index={int(t):1+i for i,t in enumerate(order)};eq=1+len(lo)
    private,high,two,energy,excess,count=range(1+len(order),7+len(order))
    b=np.array([4*n]+[0]*len(order)+[pcap,1,degree2,-moment,-n*rf,n],dtype='int64')
    obj=[];ind=array('i');val=array('i');ptr=array('i',[0])
    def append(data,gain):
        for j,x in data:
            if x:ind.append(j);val.append(int(x))
        ptr.append(len(val));obj.append(gain)
    for deg,ts,w in stars:
        sign=1 if deg<=cut else -1
        append([(0,deg),(private,deg==1),(high,deg>=16),(two,deg==2),(energy,-w),(excess,-w),
                *((index[t],sign*k) for t,k in Counter(ts).items())],1)
    for ts in rows:
        append([(excess,int(sum(score[t] for t in ts)-rf)),(count,1),
                *((index[t],k*(1 if d[t]>cut else -1)) for t,k in Counter(ts).items())],0)
    M=csc_matrix((np.frombuffer(val,dtype=np.int32),np.frombuffer(ind,dtype=np.int32),
                  np.frombuffer(ptr,dtype=np.int32)),shape=(len(b),len(obj)),dtype='int64')
    return M,b,np.array(obj,dtype='int64'),eq,full

def run(mode,n,m,cut,p,sites,strength=0):
    M,b,obj,eq,full=build(n,m,cut,p,sites,strength);name=f'corner_{n}_{m}_{cut}_{p}_{sites}'
    if strength:name+=f'_s{strength}'
    file=here/(name+'.json');scale=10**8
    if mode=='solve':
        if M.shape[1]==0:return
        s=linprog(b.astype(float),A_ub=-M.T,b_ub=-obj,bounds=[(-30,30)]*eq+[(0,30)]*(len(b)-eq),
                  method='highs-ds',options={'time_limit':150,'threads':1})
        if not s.success:print(name,s.message,flush=True);return
        y=np.rint(s.x*scale).astype('int64')
    else:y=np.asarray(json.loads(file.read_text()),dtype='int64')
    assert len(y)==len(b) and min(y[eq:])>=0 and np.max(abs(y))<=30*scale
    costs=scale*obj-M.T@y
    ms=max(0,int(costs[obj==1].max(initial=0)));mr=max(0,int(costs[obj==0].max(initial=0)))
    bound=int(b@y)+sites*ms+n*mr
    print(name,'all row shapes',full,'physical star and low-row columns',M.shape[1],
          'positive residual maxima',ms,mr,'support upper',bound,'/',scale,'floor',bound//scale,flush=True)
    if mode=='solve':file.write_text(json.dumps(y.tolist())+'\n')
if __name__=='__main__':
    for c in sys.argv[2:]:run(sys.argv[1],*map(int,c.split(',')))
