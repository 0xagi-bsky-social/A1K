"""Join all three complete central stars using the trace counts at each exterior site."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product,combinations_with_replacement
from math import comb
import json,sys
import numpy as np
from scipy.optimize import linprog

here=Path(__file__).resolve().parent
budget=402782644
coords=[(1,3,5),(2,3,6),(4,5,6)]

def systems(flagged=False):
    bank=defaultdict(list)
    source='twin_centers_flags.json' if flagged else 'twin_centers.json'
    for record in json.loads((here/source).read_text()):
        tok,h,k,d,i,l,w,ms=record
        bank[tok,h,k].append((d,l,w,tuple(map(tuple,sorted(ms)))))
    seen={}
    for x,y,z,L,ab,ac,bc in json.loads((here/'twin_corner_choices.json').read_text()):
        if (x,y,z)!=tuple(sorted((x,y,z))):continue
        groups=[sorted(set(bank[x,ab,ac])),sorted(set(bank[y,ab,bc])),sorted(set(bank[z,ac,bc]))]
        base=sum(min(a[1] for a in group) for group in groups)
        for a,b,c in product(*groups):
            allowed=budget-L+base-a[1]-b[1]-c[1]
            if allowed<0:continue
            key=tuple((r[0],r[2],r[3]) for r in (a,b,c))
            seen[key]=max(seen.get(key,-1),allowed)
    return sorted(seen.items())

def triple_data(mass):
    for trip in combinations_with_replacement(range(8),3):
        if any(sum(bool(v&(1<<j)) for v in trip)==2 for j in range(3)):continue
        counts=Counter(trip)
        demand=1
        for g,c in counts.items():demand*=comb(mass[g],c) if mass[g]>=c else 0
        if demand:yield counts,demand

def code(mark):
    return sum(v*(32**j) for j,v in enumerate(mark))

def matrix(centers,allowed,external,ordinary=23,sole16=False,shore=None):
    mat,loss,W,marked,ports=external
    marg=[];cell_sizes={7:2}
    eligibility=np.ones(len(mat),dtype=bool)
    for j,(d,w,vals) in enumerate(centers):
        freq=Counter(vals);freq[(0,)*len(vals[0])]+=ordinary-len(vals)
        assert sum(freq.values())==ordinary
        marg.append(freq)
        for pos,g in enumerate(coords[j]):
            total=sum(c*t[pos] for t,c in freq.items())
            assert total%(4-g.bit_count())==0
            count=total//(4-g.bit_count())
            assert g not in cell_sizes or cell_sizes[g]==count
            cell_sizes[g]=count
        codes=[code(v) for v in freq]
        eligibility &= np.isin(ports[j],codes)
    cell_sizes[0]=55-sum(cell_sizes.values())
    size=np.array([cell_sizes[i] for i in range(8)])
    assert 0<=size[0]<=20
    eligibility&=(mat<=size[:7]).all(axis=1)&(loss<=allowed)
    if max(c[0] for c in centers)>=16:eligibility&=mat.sum(axis=1)<=(15 if sole16 else 16)
    if shore is not None and size[0]>=19:eligibility&=mat[:,0]<=11
    isel=np.flatnonzero(eligibility)
    if not len(isel):return None
    h=mat[isel];cols=[];rhs=[]
    for j,freq in enumerate(marg):
        for v,ct in sorted(freq.items()):
            if ct:
                cols.append(ports[j][isel]==code(v));rhs.append(ct)
    cols.append(h[:,0]);rhs.append(4*size[0])
    eq=len(cols);cweight=sum(v[1] for v in centers)
    cols.extend([loss[isel]//10**6,-W[isel],-marked[isel],h.sum(axis=1)>=(16 if sole16 else 17)])
    rhs.extend([allowed//10**6,cweight+6-11940,cweight+6-216*(55-size[0]),1])
    if shore is not None:
        g=int(size[0]);p0=3*g*(g-1)
        cols.extend([shore[isel,0],-shore[isel,1],-shore[isel,2],-(h[:,0]*(h[:,0]-1)//2+h[:,0]**2//4)])
        rhs.extend([p0,-p0,-6*g*max(0,55-g-20),-g*(g-1)])
    # Outside each possible root-trace triple, at least one exterior point occurs exactly twice.
    # The two private points occur at most once apiece in any triple, so are never witnesses.
    h=np.c_[h,np.zeros(len(h),dtype=int)]
    for groups,wanted in triple_data(size):
        co=[np.ones(len(h),dtype='int64'),np.zeros(len(h),dtype='int64'),np.zeros(len(h),dtype='int64')]
        for g,reps in groups.items():
            yes=h[:,g];no=size[g]-yes
            def choose(x,k):
                if k==0:return np.ones(len(h),dtype='int64')
                if k==1:return x
                if k==2:return x*(x-1)//2
                return x*(x-1)*(x-2)//6
            poly=[choose(yes,i)*choose(no,reps-i) for i in range(min(2,reps)+1)]
            co=[sum(co[j-i]*poly[i] for i in range(min(len(poly)-1,j)+1)) for j in range(3)]
        cols.append(-co[2]);rhs.append(-wanted)
    return np.array(cols,dtype='int64').T,np.array(rhs,dtype='int64'),eq

def run(start,stop,mode,flagged=False):
    suffix='_flags' if flagged else ''
    rows=np.loadtxt(here/f'outside_signatures{suffix}.txt',dtype='int64')
    h=rows[:,:7];ports=[h[:,p]@np.array([1,32,1024]) for p in coords]
    if flagged:
        ports=[p+32768*rows[:,10+j] for j,p in enumerate(ports)]
    ext=(h,rows[:,7],rows[:,8],rows[:,9],ports)
    jobs=systems(flagged);end=min(stop,len(jobs));dest=here/f'twin_transport_{start}_{stop}{suffix}.jsonl'
    stored=dict(map(json.loads,dest.open())) if dest.exists() else {}
    tally=Counter();assert end>=start
    for i,(centers,allowed) in enumerate(jobs[start:end],start):
        if mode=='solve' and i in stored:tally[stored[i][0]]+=1;continue
        m=matrix(centers,allowed,ext)
        old=stored[i] if mode=='check' else None
        if m is None:rec=['empty']
        else:
            A,b,eq=m;scale=10**6
            if old:
                prices=np.array(old[1],dtype='int64') if old[0]=='strict' else None
            else:
                sol=linprog(b.astype(float),A_ub=-A,b_ub=np.zeros(len(A)),bounds=[(-1,1)]*eq+[(0,1)]*(len(b)-eq),
                    method='highs-ds',options={'threads':1,'time_limit':20})
                prices=np.rint(sol.x*scale).astype('int64') if sol.success and sol.fun<-1e-6 else None
            rec=['open']
            if prices is not None:
                assert min(prices[eq:])>=0 and np.max(abs(prices))<=scale
                margin=23*int((A@prices).min())-int(b@prices)
                if margin>0:rec=['strict',prices.tolist(),margin]
        if old:assert old==rec
        else:
            with dest.open('a') as f:print(json.dumps([i,rec],separators=(',',':')),file=f)
        tally[rec[0]]+=1
        if i%100==0:print('case',i,'/',len(jobs),dict(tally),flush=True)
    print('finished',start,end,'of',len(jobs),dict(tally),flush=True)

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],len(sys.argv)>4 and sys.argv[4]=='flags')
