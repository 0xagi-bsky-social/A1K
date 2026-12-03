"""Six actual pair graphs plus corner prices on seventeen sites with 56 four-sets."""
from pathlib import Path
from collections import Counter,defaultdict
import json,subprocess,sys,os
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
p=Path(__file__).resolve().parent;prior=p.parents[1]/'frontier20261120_push/next'
def parse():
    name={};attrs=[];stars=[]
    for ln in (p/'row_flags.txt').open():
        s=list(map(int,ln.split()));d,i,w,n=s[:4];tt=[]
        for j in range(4,len(s),20):
            sig=(d,s[j+1],tuple(sorted({tuple(s[k:k+3]) for k in range(j+2,j+20,3)})))
            if sig not in name:name[sig]=len(attrs);attrs.append(sig)
            tt.append(name[sig])
        stars.append((d,i,w,tuple(sorted(tt))))
    return stars,attrs
def prepare(raw,attrs,ns,mate,refit=True,drop=False):
    assert sum(ns)==17 and sum(i*n for i,n in enumerate(ns))==224
    edges=min(556,28*mate)
    L=6*56*57-12*edges;minB=6*(57-mate);extra=6*56*57-6*55*mate
    # L + max(0, sum_B - extraScore) = max(L,6*56*57-6*(55*mate+g)).
    extraScore=342+L-extra
    U={d:max(w for g,i,w,t in raw if g==d) for d,n in enumerate(ns) if n}
    slack=sum(ns[d]*w for d,w in U.items())-L
    live=[(d,i,w,t) for d,i,w,t in raw if ns[d] and U[d]-w<=slack]
    groups={(d,w,t) for d,i,w,t in live}
    best={};kinds=sorted({a for d,w,t in groups for a in t})
    for d,w,ts in groups:
        for t in ts:best[t]=max(w,best.get(t,0))
    hdr=[f'{slack} {len(best)} {minB} {extraScore}',' '.join(map(str,ns)),' '.join(str(U.get(d,0)) for d in range(15))]
    for t in kinds:
        d,B,sigs=attrs[t];hdr.append(' '.join(map(str,[t,d,B,best[t],len(sigs),*(x for s in sigs for x in s)])))
    text='\n'.join(hdr)+'\n'
    rows=None
    for tool in ('join_rows','opposite_rows'):
        out=subprocess.check_output([f'/tmp/sun56_17_{tool}_n27'],input=text,text=True)
        rr={tuple(map(int,l.split())) for l in out.splitlines()}
        if rows is not None:assert rows==rr
        rows=rr
    if drop:rows={r for r in rows if sum(attrs[t][0]==14 for t in r)<ns[14]}
    iteration=0
    if refit:
        while groups and rows:
            named={t for r in rows for t in r}
            kept={g for g in groups if all(t in named for t in g[2])}
            if len(kept)==len(groups):break
            best={}
            for d,w,ts in kept:
                for t in ts:best[t]=max(best.get(t,0),w)
            rows={r for r in rows if all(t in best for t in r) and sum(U[attrs[t][0]]-best[t] for t in r)+max(0,sum(attrs[t][1] for t in r)-extraScore)<=slack}
            groups=kept;iteration+=1
    return L,U,groups,rows,iteration

def prove(raw,attrs,ns,mate,drop=False):
    L,U,G,R,steps=prepare(raw,attrs,ns,mate,drop=drop)
    ds=sorted(U);ts=sorted({t for d,w,z in G for t in z});info={'deletion_cover':drop,'counts':ns,'mate':mate,'floor':L,'groups':len(G),'rows':len(R),'trim_passes':steps}
    missing=set(ds)-{d for d,w,t in G};assert missing or R
    if missing:return dict(info,empty_degrees=sorted(missing))
    idx={t:i+len(ds) for i,t in enumerate(ts)};rr=[];cc=[];vv=[];rhs=[]
    def add(v,b):rr.extend([len(rhs)]*len(v));cc.extend(v);vv.extend(v.values());rhs.append(b)
    for d,w,z in G:
        c=Counter(idx[t] for t in z);c[ds.index(d)]=-1;add(c,-w)
    for r in R:add({idx[t]:-k for t,k in Counter(r).items()},0)
    add({j:ns[d] for j,d in enumerate(ds)},L-.125)
    n=len(ds)+len(ts);A=coo_matrix((vv,(rr,cc)),shape=(len(rhs),n)).tocsr()
    sol=linprog(np.zeros(n),A_ub=A,b_ub=rhs,bounds=[(-2000,2000)]*n,method='highs')
    if not sol.success:return dict(info,open=True)
    for scale in (1000,100000,10000000):
        pi={t:round(scale*sol.x[j]) for t,j in idx.items()};rowMin=min(sum(pi[t] for t in r) for r in R)
        lim={d:max(scale*w+sum(pi[t] for t in ts) for g,w,ts in G if g==d) for d in ds}
        # Exactly 56 rows contribute the minima.
        upper=sum(ns[d]*v for d,v in lim.items())-56*rowMin
        if upper<L*scale:return dict(info,open=False,upper=upper,scale=scale,price=pi,point_ceiling=lim,row_floor=rowMin)
    return dict(info,open=True)
def main():
    mate=int(sys.argv[1]); raw,attrs=parse()
    D=json.loads((prior/f'inventories_56_14_{18 if mate==18 else 20}.json').read_text())
    drop=os.getenv('SUNFLOWER_DELETION_COVER')=='1'
    dest=p/(f'mate{mate}_cover' if drop else f'mate{mate}');dest.mkdir(exist_ok=True)
    for i in map(int,sys.argv[2:]):
        outfile=dest/f'inv{i}.json'
        if outfile.exists():continue
        res=prove(raw,attrs,D[i][1],mate,drop=drop);tmp=outfile.with_suffix('.tmp');tmp.write_text(json.dumps(res,separators=(',',':'))+'\n');tmp.replace(outfile)
        print(i,{k:v for k,v in res.items() if k not in ['price','point_ceiling','counts']},flush=True)
if __name__=='__main__':main()
