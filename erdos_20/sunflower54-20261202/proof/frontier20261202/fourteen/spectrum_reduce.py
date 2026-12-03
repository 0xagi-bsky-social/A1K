"""Fixed-degree compatibility of full stars, labeled incidence types, and whole rows."""
from pathlib import Path
import sys,json,struct
import numpy as np
here=Path(__file__).resolve().parent
prev=here.parents[1]/'frontier20261127'
sys.path.insert(0,str(prev/'support26'))
from corner_support import build,T,d,score,rep
from moment import profiles
def raw(v):
    ss,rr=build(55,14,9,0,v,55,True)
    rr=rr[d[rr].min(1)>=9];ss=[x for x in ss if x[0]>=9]
    dd=np.array([s[0] for s in ss]);w=np.array([s[2] for s in ss])
    tokens=np.full((len(ss),14),len(T),dtype=np.int16)
    for i,s in enumerate(ss):tokens[i,:len(s[1])]=s[1]
    delta=(score[rr].sum(1)//6-36).astype(np.int16)
    assert delta.min()>=0 and delta.max()<=20
    rowcounts=np.stack([(d[rr]==k).sum(1) for k in range(9,15)],axis=1).astype(np.int8)
    return rr,dd,w,tokens,delta,rowcounts
def propagate(data,v,p,selected=None):
    rr,dd,w,tokens,delta,rowcounts=data
    q=np.array(p);degs=[k for k in range(9,15) if p[k-9]]
    n=len(T);pad=n;s=dd>=0;r=delta>=0
    s&=np.isin(dd,degs);r&=(rowcounts<=q).all(1)
    if selected is not None:
        k,wlo=selected;s&=(dd!=k)|(w<=wlo)
    nloops=0
    while True:
        nloops+=1;cap={k:w[s&(dd==k)].max(initial=0) for k in degs}
        if any(x==0 for x in cap.values()):return None
        ub=sum(p[k-9]*a for k,a in cap.items())
        D=2*((ub-11880)//12)
        if D<12:return None
        # A fixed star of grade k must be replaceable for one of the k slots in the upper bound.
        avail=np.flatnonzero(s);rows=np.flatnonzero(r)
        allowed_w=ub-11952
        avail=avail[np.array([cap[k] for k in dd[avail]])-w[avail]<=allowed_w]
        if not len(avail) or not len(rows):return None
        have=np.zeros(n+1,dtype=bool);have[tokens[avail]]=True
        rows=rows[have[rr[rows]].all(1)]
        if not len(rows):return None
        # Least deficit at each incidence token; no use can cost more than the entire deficit.
        least=np.full(n+1,100,dtype=np.int16);least[-1]=0
        np.minimum.at(least,rr[rows].ravel(),np.repeat(delta[rows],4))
        avail=avail[least[tokens[avail]].sum(1)<=D]
        if not len(avail):return None
        # Weighted arithmetic: W = 11880 + 6D, D counted four times across stars.
        # 2W - 3 sum_x sum_{R containing x} delta(R) = 23760.
        budget=2*w[avail]-3*least[tokens[avail]].sum(1)
        top={k:budget[dd[avail]==k].max(initial=-100000) for k in degs}
        bound=sum(p[k-9]*a for k,a in top.items())
        if bound<23760:return None
        avail=avail[budget+bound-np.array([top[k] for k in dd[avail]])>=23760]
        # Any incidence of a degree class with p copies must arise among p complete links.
        ss=np.zeros_like(s);rs=np.zeros_like(r);ss[avail]=True;rs[rows]=True
        if np.array_equal(ss,s) and np.array_equal(rs,r):
            return (int(D),len(avail),len(rows),nloops)
        s=ss;r=rs
def main(v):
    data=raw(v);print('loaded',v,len(data[0]),len(data[1]),flush=True)
    # Write an independent, language-neutral little-endian export for an integer replay.
    rr,dd,w,st,delta,rc=data
    with (here/f'spectrum_domain{v}.bin').open('wb') as f:
        f.write(struct.pack('<III',len(T),len(rr),len(dd)))
        np.c_[dd,w,st].astype('<u2').tofile(f);np.c_[delta,rr,rc].astype('<u2').tofile(f)
    with (here/f'spectrum{v}.jsonl').open('w',1) as out:
        from itertools import groupby
        for h,pp in groupby(sorted(profiles(v),key=lambda p:p[-1]),key=lambda p:p[-1]):
            items=[]
            for p in pp:
                res=propagate(data,v,p)
                out.write(json.dumps([p,res])+'\n');items.append(res)
            print('h',h,'spectra',len(items),'live',sum(t is not None for t in items),'largest D',max((t[0] for t in items if t),default=0),flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
