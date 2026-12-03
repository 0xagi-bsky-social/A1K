"""Match complete point-link shapes at each low site of a 19-site inventory."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import json,sys
from twenty_lowmarks import P,Q,B
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
import numpy as np

def data():
    ts=[tuple(map(int,l.split())) for l in (Q/'next/tokens.txt').open()]
    bank=json.loads((P/'nineteen_marks_bank.json').read_text())
    O=[tuple(map(int,l.split())) for l in (P/'low_oriented.txt').open()]
    return ts,bank,O
def model(hist,data):
    ts,bank,O=data
    n={d:h for d,h in enumerate(hist,3) if h};lo={d:h for d,h in n.items() if d<=6}
    L=sum(lo.values());layouts=[];lowts=set();hit=defaultdict(set)
    def freeze(c):return tuple(sorted((a,b) for a,b in c.items() if b))
    for row in O:
        t,*hs=row;d=ts[t][0];degrees=Counter(ts[row[i]][0] for i in (0,1,3,5))
        if any(n.get(q,0)<j for q,j in degrees.items()):continue
        c=Counter()
        c[('L',t)]-=1;lowts.add(t)
        for j in (1,3,5):
            g=row[j+1];u=row[j];c['H',d,u,g]-=1;hit[u,g].add(d)
        c['s',]=sum(B(ts[row[j]]) for j in (0,1,3,5))-222
        layouts.append(freeze(c))
    sites={}
    for (d,toks,shapes),w in bank['lo']:
        if d not in lo or len(shapes)>19-L or any(t not in lowts for t in toks):continue
        c=Counter();c['N',d]=1
        for t in toks:c['L',t]+=1
        for g in shapes:c['C',d,g]+=1
        k=freeze(c);sites[k]=max(w,sites.get(k,0))
    for (d,span,marks),w in bank['hi']:
        if d not in n or len(marks)>L or span-len(marks)>18-L:continue
        c=Counter();c['N',d]=1
        options=[]
        for g,toks in marks:
            cg=len(toks); poss=set(lo)
            for t in toks:poss &= hit[t,cg]
            options.append(poss)
        for labels in product(*options):
            if any(v>lo[k] for k,v in Counter(labels).items()):continue
            cc=Counter(c)
            for dd,(g,toks) in zip(labels,marks):
                cc['C',dd,g]-=1
                for t in toks:cc['H',dd,t,len(toks)]+=1
            key=freeze(cc);sites[key]=max(w,sites.get(key,0))
    cols=list(layouts)+[tuple(list(k)+[(('e',),-w),(('s',),-w)]) for k,w in sites.items()]
    rhs={('N',d):v for d,v in n.items()};rhs['e',]=-12468;rhs['s',]=-12432
    return cols,rhs,19+sum(d*v for d,v in lo.items()),len(layouts)

def run(hist,data,check=None):
    cols,rhs,count,nlayout=model(hist,data)
    ks=sorted(set(rhs)|{k for c in cols for k,v in c});idx={k:i for i,k in enumerate(ks)}
    scale=10**7;ineq={('s',),('e',)}
    if check is None:
        I=[];J=[];V=[]
        for j,c in enumerate(cols):
            for k,v in c:I.append(j);J.append(idx[k]);V.append(-v)
        a=coo_matrix((V,(I,J)),shape=(len(cols),len(ks))).tocsr()
        sol=linprog([rhs.get(k,0) for k in ks],A_ub=a,b_ub=np.zeros(len(cols)),bounds=[(0,1) if k in ineq else (-100,100) for k in ks],method='highs',options={'threads':1})
        assert sol.success,sol.message
        if sol.fun>=-1e-7:return ['open',nlayout,len(cols),len(ks)]
        prices={k:round(x*scale) for k,x in zip(ks,sol.x) if round(x*scale)}
    else:prices={tuple(k):v for k,v in check}
    assert min(prices.get(k,0) for k in ineq)>=0
    short=max([0]+[-sum(prices.get(k,0)*v for k,v in c) for c in cols])
    gap=sum(v*prices.get(k,0) for k,v in rhs.items())+count*short
    assert gap<0,(gap,short)
    return ['closed',nlayout,len(cols),len(ks),gap,short,list(prices.items())]
def main():
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    H=json.loads((P/'nineteen_profiles_open.json').read_text());m=int(sys.argv[1]) if len(sys.argv)>1 else 1;b=int(sys.argv[2]) if len(sys.argv)>2 else 0
    O=P/f'nineteen_marks_{b}_{m}.jsonl';seen={tuple(h) for h,r in map(json.loads,O.open())} if O.exists() else set()
    dat=data()
    if '--check' in sys.argv:
        for h,r in map(json.loads,O.open()):
            if r[0]=='closed': assert run(h,dat,r[-1])[:6]==r[:6]
        print('replayed',len(seen));return
    for h in sorted(H,key=lambda a:(sum(x*x for x in a),a),reverse=True):
        code=sum(v*17**i for i,v in enumerate(h));key=tuple(h)
        if code%m!=b or key in seen:continue
        r=run(h,dat)
        with O.open('a') as f:print(json.dumps([h,r],separators=(',',':')),file=f)
        seen.add(key);print(len(seen),h,r[:6],flush=True)
if __name__=='__main__':main()
