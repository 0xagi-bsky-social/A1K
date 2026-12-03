"""Price exact six-pair row compatibility against complete physical point links."""
import argparse, json,subprocess
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
p=Path(__file__).resolve().parent
data=p/'row_flags.txt'
shore=p.parent/'shore18'
def parse():
    corners={};orbits=[];attributes=[];stars=[]
    for line in data.open():
        z=list(map(int,line.split()));d,i,w,n=z[:4];tokens=[]
        for j in range(4,len(z),20):
            B=z[j+1];options=tuple(sorted(set(tuple(z[k:k+3]) for k in range(j+2,j+20,3))))
            k=(d,B,options)
            if k not in corners:
                corners[k]=len(orbits);orbits.append(options);attributes.append((d,B))
            tokens.append(corners[k])
        stars.append((d,i,w,tuple(sorted(tokens))))
    return stars,orbits,attributes

def matrix(case,cap,catalogue,rootids,bank=None):
    stars,orbits,attrs=catalogue
    ns=[0]*12+[1,16] if case<0 else list(map(int,(shore/f'allowed_{case}.txt').read_text().splitlines()[0].split()))
    U={d:max(w for g,i,w,t in stars if g==d and (d!=13 or w<=cap)) for d,n in enumerate(ns) if n}
    slack=sum(ns[d]*w for d,w in U.items())-11928
    assert slack>=0
    physical=[(d,i,w,tt) for d,i,w,tt in stars if (bank is None or (d,i) in bank) and ns[d] and 0<=U[d]-w<=slack and (d!=13 or w!=cap or i in rootids)]
    groups=set((d,w,t) for d,i,w,t in physical)
    print("physical",case,cap,len(physical),"distinct",len(groups),flush=True)
    avail=set().union(*(set(t) for d,w,t in groups))
    bystar=defaultdict(list)
    best={}
    for d,w,ts in groups:
        for token in set(ts):best[token]=max(w,best.get(token,-1))
    lines=[f"{slack} {len(avail)}"," ".join(map(str,ns))," ".join(str(U.get(d,0)) for d in range(14))]
    for t in sorted(avail):
        lines.append(" ".join(map(str,[t,*attrs[t],best[t],len(orbits[t]),*(x for sig in orbits[t] for x in sig)])))
    raw=subprocess.check_output(['/tmp/sun18_graphrows_n27'],input="\n".join(lines)+"\n",text=True)
    rows={tuple(map(int,l.split())) for l in raw.splitlines()}
    print("joined",case,cap,len(avail),len(rows),flush=True)
    return ns,U,physical,groups,avail,rows

def solve(case,cap,cat,rootids,require_max=False,bank=None):
    ns,U,physical,groups,avail,rows=matrix(case,cap,cat,rootids,bank)
    deg=list(sorted(U));types=sorted(avail)
    di={d:i for i,d in enumerate(deg)};idx={t:i+len(deg) for i,t in enumerate(types)}
    rr=[];cc=[];vv=[];rhs=[]
    def add(v,b):
        i=len(rhs);rhs.append(b);rr.extend([i]*len(v));cc.extend(v);vv.extend(v.values())
    for d,w,ts in sorted(groups):
        coeff=Counter(idx[t] for t in ts);coeff[di[d]]=-1
        if require_max and d==13 and w==cap:coeff[len(deg)+len(types)]=1
        add(coeff,-w)
    for r in sorted(rows):add({idx[t]:-n for t,n in Counter(r).items()},0)
    n=1+len(deg)+len(types);A=coo_matrix((vv,(rr,cc)),shape=(len(rhs),n)).tocsr()
    obj=[ns[d] for d in deg]+[0]*len(types)+[-int(require_max)]
    # A bounded box suffices to find certificates. Each candidate is checked with integers.
    sol=linprog(obj,A_ub=A,b_ub=rhs,bounds=[(-2000,2000)]*(n-1)+[(0,2000)],method='highs')
    if not sol.success:raise RuntimeError(sol.message)
    proved=None; ceiling=None
    for scale in (100,10000,1000000):
        lam={t:round(scale*float(sol.x[idx[t]])) for t in types}
        low=min((sum(lam[t] for t in row) for row in rows),default=0)
        shift=max(0,(-low+3)//4)
        lam={t:z+shift for t,z in lam.items()}
        bonus=max(0,round(scale*float(sol.x[-1]))) if require_max else 0
        totals={d:max(w*scale+sum(lam[t] for t in ts)+bonus*(d==13 and w==cap) for g,w,ts in groups if g==d) for d in deg}
        bound=sum(ns[d]*totals[d] for d in deg)-bonus
        cert={'scale':scale,'price':lam,'root_bonus':bonus,'caps':totals,'total':bound}
        if ceiling is None or bound*ceiling['scale']<ceiling['total']*scale:ceiling=cert
        if bound<11928*scale:
            assert all(sum(lam[t] for t in row)>=0 for row in rows)
            proved={'scale':scale,'price':lam,'root_bonus':bonus,'caps':totals,'total':bound};break
    return {'case':case,'cap':cap,'require_max':require_max,'saturated_bank':bank is not None,'physical_links':len(physical),'star_types':len(groups),'corner_types':len(types),'row_types':len(rows),'lp':sol.fun,'certificate':proved,'ceiling_certificate':None if proved else ceiling}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('case',type=int);ap.add_argument('cap',type=int);args=ap.parse_args()
    cat=parse();rootids={int(x) for x in (p/'fixed'/f'allowed_{args.case}.txt').read_text().split()}
    res=solve(args.case,args.cap,cat,rootids)
    out=p/'graph_lp';out.mkdir(exist_ok=True);(out/f'inv{args.case}_w{args.cap}.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
    print({k:v for k,v in res.items() if k!='certificate'},bool(res['certificate']),flush=True)
