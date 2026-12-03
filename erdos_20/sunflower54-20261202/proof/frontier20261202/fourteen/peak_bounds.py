"""Use the classified high-point pair codegree to separate whole colored-row spectra."""
from pathlib import Path
import sys,json
import numpy as np
from scipy.optimize import linprog
here=Path(__file__).resolve().parent
def patterns(h,k):
    for n4 in range(1+k*h*(h-1)//12):
        for n3 in range(1+k*h*(h-1)//6):
            for n2 in range(1+k*h*(h-1)//2):
                n1=14*h-4*n4-3*n3-2*n2;n0=55-n1-n2-n3-n4
                if min(n1,n0)>=0 and n2+3*n3+6*n4<=k*h*(h-1)//2:yield np.array([n0,n1,n2,n3,n4])
def check(data,p,h,k,A,v):
    d=data[:,0];w=data[:,1];counts=data[:,2:7];hi=d==14
    keep=np.all(counts<=A,axis=1)
    if p is not None:keep&=np.array(p)[d-9]>0
    col=data[keep];d=col[:,0];w=col[:,1];counts=col[:,2:7];hi=d==14
    if not np.any(hi) or np.all(hi):return ('missing',None)
    if p is None:
        L=[hi,np.logical_not(hi),d];b=[h,v-h,220]
        groups=[(hi,h),(~hi,v-h)]
    else:
        L=[d==g for g in range(9,15) if p[g-9]]
        b=[p[g-9] for g in range(9,15) if p[g-9]]
        groups=[(d==g,p[g-9]) for g in range(9,15) if p[g-9]]
        if any(not z.any() for z,_ in groups):return ('missing',None)
    for j in range(5):
        L.extend([hi*counts[:,j],(~hi)*counts[:,j]])
        b.extend([j*A[j],(4-j)*A[j]])
    eq=len(b)
    # All incident corners on rows of one color count sum to >=216 per row.
    # Upper/lower scores are extrema over every physical star giving this incidence histogram.
    for j in range(5):
        L.append(col[:,7+j]-54*counts[:,j]);b.append(0)
        L.append(w-col[:,12+j]+54*counts[:,j]);b.append(11880)
    L.append(w);b.append(11952)
    M=np.asarray(L,dtype=np.int64).T;rhs=np.array(b,dtype=np.int64)
    lp=linprog(rhs,A_ub=-M,b_ub=np.zeros(len(M)),bounds=[(-1,1)]*eq+[(-1,0)]*(len(b)-eq),options={'threads':1})
    assert lp.success
    if lp.fun>=-1.e-8:return ('survives',None)
    pi=np.rint(1e6*lp.x).astype(np.int64);cost=M@pi
    upper=int(rhs@pi)-sum(a*int(cost[ids].min()) for ids,a in groups)
    if upper<0:return ('price',dict(rate=pi.tolist(),upper=upper))
    return ('unseparated',None)
def main(h,k,v):
    data=np.loadtxt(here/f'peak{h}_{k}.txt',dtype=np.int64)
    outcome=[];patterns_all=list(patterns(h,k))
    for A in patterns_all:
        status,z=check(data,None,h,k,A,v)
        outcome.append([A.tolist(),status,z])
    openA=[np.array(A) for A,s,z in outcome if s in ('survives','unseparated')]
    print('h',h,'pair ceiling',k,'whole color spectra',len(patterns_all),'survive global totals',len(openA),flush=True)
    file=here/f'peak{h}_{k}_prices.jsonl'
    with file.open('w',1) as f:
        print(json.dumps([None,outcome]),file=f)
        for p,r in map(json.loads,(here/f'spectrum{v}.jsonl').open()):
            if p[-1]!=h or not r:continue
            if (here/'spectrum_prices'/f"{v}_{'-'.join(map(str,p))}.json").exists():continue
            results=[]
            for A in openA:
                s,z=check(data,p,h,k,A,v);results.append([A.tolist(),s,z])
            print(json.dumps([p,results]),file=f)
            print(p,'unclosed',sum(s not in ('price','missing') for A,s,z in results),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
