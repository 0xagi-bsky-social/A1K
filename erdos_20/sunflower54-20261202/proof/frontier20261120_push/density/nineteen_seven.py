"""Necessary score and whole-star/whole-row equations in an intersecting nineteen."""
from pathlib import Path
from collections import Counter
from functools import cache
import argparse,json
from shore_ports import profiles,price,reduced
ROOT=Path(__file__).resolve().parent

@cache
def maxima(k,n):
    vals=[0,3]
    for h in range(2,k+1):
        ws=[]
        for line in (ROOT/f'all_low_{h}.txt').read_text().splitlines():
            f=list(map(int,line.split()))
            if max(f).bit_length()>n-1:continue
            e=sum(not(a&b) for i,a in enumerate(f) for b in f[:i])
            t=sum((a&b).bit_count()==2 for i,a in enumerate(f) for b in f[:i])
            ws.append(3*h*h+6*e-2*t)
        vals.append(max(ws))
    return vals


def check(k,n,ns,kind,data):
    if kind=='score':return sum(c*maxima(k,n)[d] for d,c in enumerate(ns,1))<2280
    T,F,R=reduced(k,n,ns,19)
    present=sorted({d for d,z in F})
    if kind=='empty':return not R or len(present)!=sum(bool(x) for x in ns)
    if kind=='open':return True
    assert kind=='integer'
    scale,sparse,stored=data
    token=sorted({i for z in R for i in z})
    t={z:i for i,z in enumerate(token)}
    groups={d:len(t)+j for j,d in enumerate(present)}
    end=len(t)+len(present);y=dict(sparse)
    star_price=sum(max(0,sum(y.get(t[i],0) for i in z)+y.get(groups[d],0)) for d,z in F)
    row_price=sum(max(0,-sum(y.get(t[i],0) for i in z)+y.get(end,0)) for z in R)
    q=scale-19*y.get(end,0)-sum(ns[d-1]*y.get(groups[d],0) for d in present)
    return stored==20*(star_price+row_price)+max(q,0)<scale


def main(fresh):
    k=7;path=ROOT/'nineteen_seven.json'
    records=[] if fresh else json.loads(path.read_text())
    idx=0
    for n in range(11,14):
        status=Counter()
        for ns in profiles(k,n,19):
            if fresh:
                if check(k,n,ns,'score',None):kind,data='score',None
                else:kind,data=price(k,n,ns,19)
                records.append([n,ns,kind,data])
            nr,profile,kind,data=records[idx];idx+=1
            assert n==nr and ns==tuple(profile) and check(k,n,ns,kind,data)
            status[kind]+=1
            if kind=='open':print('open',n,ns,flush=True)
        print('nineteen',n,'maximum',k,'outcomes',dict(status),flush=True)
    if fresh:path.write_text(json.dumps(records,separators=(',',':'))+'\n')
    assert idx==len(records)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--fresh',action='store_true')
    main(p.parse_args().fresh)
