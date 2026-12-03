"""Replace the degree-three stars and projected rows by complete joined low stars."""
from collections import Counter
from pathlib import Path
import json,sys,warnings
import nineteen_marks as plain
from twenty_lowmarks import P,Q,B
from twenty_last import pair_graph
U=(0,3,18,39,72,111,162,219,288,359,442,533,636,741,858)
base=plain.model

def full_data():
    ts,bank,O=plain.data();shapes={tuple(map(tuple,g)):i for i,g in enumerate(bank['shapes'])}
    low_stars=[list(map(int,l.split()))[1:] for l in (Q/'next/all_links.txt').open() if l.startswith('3 ')]
    sets=[]
    assert len(low_stars)==9
    for i,rr in enumerate(low_stars):
        span=max(rr).bit_length();g=[shapes[tuple((cycle,len(seq)) for cycle,seq in pair_graph(rr,s,0))] for s in range(span)]
        w=None
        output=[]
        for line in (P/f'lowjoint_3_{i}.txt').open():
            donor,*v=map(int,line.split());ds=v[:span];rows=v[span:];assert len(rows)==12
            loww=sum(B(ts[rows[j]]) for j in (0,4,8))
            if w is None:w=loww
            assert w==loww
            tokens=[divmod(rows[k],8) for k in range(12) if k%4]
            assert Counter(ts[t][0] for t,c in tokens)==Counter({d:sum(len([1 for r in rr if r>>q&1]) for q,dd in enumerate(ds) if dd==d) for d in set(ds)})
            gports=Counter(zip(ds,g));hc=Counter(tokens);weights=sum(B(ts[t])*m for t,m in Counter(t for t,c in tokens).items())
            output.append((tuple(sorted(Counter(ds).items())),tuple(sorted(gports.items())),tuple(sorted(hc.items())),sum(U[d] for d in ds)-donor,loww+weights-3*222))
        sets.append((w,output))
    return (ts,bank,O),sets

def model(hist,dat):
    data,full=dat
    cols,rhs,count,nlay=base(hist,data);ts=data[0];n3=hist[0]
    I=sum(v*U[d] for d,v in enumerate(hist,3));loss=I-12468
    if n3==0:return cols,rhs,count,nlay
    rhs['g',]=n3*loss;res=[]
    for c in cols:
        d=None;nmarked=0;lo=False;new=[]
        for k,v in c:
            if k[0]=='N':d=k[1]
            if k[0]=='L' and ts[k[1]][0]==3:lo=True
        if d==3 or lo:continue
        for k,v in c:
            if k[0]=='C' and k[1]==3:
                k=('C',3,d,k[2]);nmarked-=v
            new.append((k,v))
        if d is not None:
            w=-dict(c)[('e',)];new.append((('g',),(n3-nmarked)*(U[d]-w)))
        res.append(tuple(new))
    best={}
    for w,sets in full:
        for degrees,shape,ht,donorloss,surplus in sets:
            if any(hist[d-3]<num for d,num in degrees):continue
            if I-(U[3]-w)-donorloss<max(12468,12432+surplus):continue
            c=Counter();c['N',3]=1;c['e',]=-w;c['s',]=surplus-w
            for (d,g),v in shape:c['C',3,d,g]+=v
            for (t,k),v in ht:c['H',3,t,k]-=v
            key=tuple(sorted((k,v) for k,v in c.items() if v));g=donorloss+n3*(U[3]-w);best[key]=min(g,best.get(key,g))
    for k,loss in best.items():res.append(tuple(list(k)+[(('g',),loss)]))
    return res,rhs,count-3*hist[0],nlay

def solve(hist,data,check=None):
    cols,rhs,count,nlay=model(hist,data)
    ks=sorted(set(rhs)|{k for c in cols for k,v in c});idx={k:i for i,k in enumerate(ks)};ineq={('s',),('e',),('g',)}
    if check is None:
        import numpy as np
        from scipy.sparse import coo_matrix
        from scipy.optimize import linprog
        I=[];J=[];V=[]
        for j,c in enumerate(cols):
            for k,v in c:I.append(j);J.append(idx[k]);V.append(-v)
        a=coo_matrix((V,(I,J)),shape=(len(cols),len(ks))).tocsr()
        sol=linprog([rhs.get(k,0) for k in ks],A_ub=a,b_ub=np.zeros(len(cols)),bounds=[(0,1) if k in ineq else (-200,200) for k in ks],method='highs',options={'threads':1})
        assert sol.success,sol.message
        if sol.fun>=-1e-7:return ['open',nlay,len(cols),len(ks)]
        ys={k:round(10**7*v) for k,v in zip(ks,sol.x) if round(10**7*v)}
    else:ys={tuple(k):v for k,v in check}
    assert min(ys.get(k,0) for k in ineq)>=0
    short=max([0]+[-sum(ys.get(k,0)*v for k,v in c) for c in cols])
    margin=sum(v*ys.get(k,0) for k,v in rhs.items())+count*short;assert margin<0
    return ['closed',nlay,len(cols),len(ks),margin,short,list(ys.items())]
def main():
    warnings.filterwarnings('ignore',message='Unrecognized options');T=int(sys.argv[1]) if len(sys.argv)>1 else 1;R=int(sys.argv[2]) if len(sys.argv)>2 else 0
    o=P/f'nineteen_joint_{R}_{T}.jsonl';seen={tuple(h) for h,r in map(json.loads,o.open())} if o.exists() else set()
    dat=full_data()
    if '--check' in sys.argv:
        for h,r in map(json.loads,o.open()):
            if r[0]=='closed':assert solve(h,dat,r[-1])[:6]==r[:6]
        print('replayed',len(seen));return
    old={tuple(h) for name in ('color','marks') for p in P.glob(f'nineteen_{name}_*_*.jsonl') for h,r in map(json.loads,p.open()) if r[0]=='closed'}
    for h in sorted(json.loads((P/'nineteen_profiles_open.json').read_text()),key=lambda a:(sum(x*x for x in a),a),reverse=True):
        if sum(v*17**i for i,v in enumerate(h))%T!=R or tuple(h) in seen|old or not h[0]:continue
        r=solve(h,dat)
        with o.open('a') as f:print(json.dumps([h,r],separators=(',',':')),file=f)
        seen.add(tuple(h));print(len(seen),h,r[:6],flush=True)
if __name__=='__main__':main()
