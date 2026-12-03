"""Integer certificate verification of the residual second-nine components."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys,json
from missing19 import solve,sf
from replay_19_18 import OLD,H
from q8_domains import F as face_tuples

def bit(s):return sum(1<<i for i in s)
def domain():
    return [tuple(map(int,s.split()[1:5])) for s in (H/'second9-55.log').read_text().splitlines() if s.startswith('open')]
def model(key):
    case,q,o,d=key
    k,n,*S=map(int,(H/'second9-domains.txt').read_text().splitlines()[case].split());assert q==k
    p=24;qpoint=25
    near=[bit(f) for f in sorted(face_tuples)];far=[bit(i+6 for i in f) for f in sorted(face_tuples) if f!=(0,1,2)]
    orient=list(map(int,(OLD/'p10_shapes.txt').read_text().split()))[o];B=[bit(s) for i,s in enumerate(combinations(S,3)) if (orient>>i)&1];del B[d]
    pbit=1<<p;qbit=1<<qpoint
    def relabel(t):return (t^(1<<q))|qbit if q>=0 and (t>>q)&1 else t
    fixed=tuple(pbit|relabel(r) for r in near+far)+tuple(qbit|r for r in B)
    assert len(set(fixed))==28 and not any(sf(*z) for z in combinations(fixed,3))
    common=sum(bool((r&pbit) and (r&qbit)) for r in fixed)
    T=[];capacity=[];sites=[v for v in range(n) if v!=q];pairs=list(combinations(fixed,2))
    for j in range(5):
        for v in combinations(sites,j):
            t=bit(v)
            if any(sf(t,a,b) for a,b in pairs):continue
            assert j>0
            used=sum(t&r==t for r in fixed)
            cap=(20,17,6,2,1)[j]-used
            if used and j<4:cap=min(cap,(20,10,3,1)[j])
            if cap>0:T.append(t);capacity.append(cap)
    C={}
    def cut(coef,b):
        row=tuple(sorted(coef.items()));assert b>=0,(key,b)
        if row:C[row]=min(b,C.get(row,b))
    def add(it,b):
        cut({j:1 for j in it},b)
    for k,cap in [(1,17),(2,6),(3,2)]:
        for z in combinations(sites,k):
            s=bit(z);add((i for i,t in enumerate(T) if t&s==s),cap-sum((r&s)==s for r in fixed))
    for r in fixed:
        for s in set(t&r for t in T):
            assert s.bit_count()<4
            add((i for i,t in enumerate(T) if t&r==s),(20,10,3,1)[s.bit_count()]-sum((r&z)==s for z in fixed))
    for block,center in [(B,qbit),([relabel(x) for x in near],pbit),([relabel(x) for x in far],pbit)]:
        U=0
        for x in block:U|=x
        covers=[bit(z) for z in combinations([i for i in range(26) if U>>i&1],3) if all(bit(z)&r for r in block)]
        exc=[s for s in covers if U^s in covers]
        # Each weight counts eligible covering triples contained in the row.
        # P10 gives ten residual uses of ten faces. P9 allows 13; after
        # suppressing either extra complementary triple, at most 11 remain.
        known={center|r for r in block}
        for skip in [0,*exc]:
            good=[s for s in covers if s!=skip]
            pred=lambda t:any((t&s)==s for s in good)
            bound=2*len(good)-sum(sum((r&s)==s for s in good) for r in known)
            add((i for i,t in enumerate(T) if pred(t)),bound-sum(pred(r) for r in fixed if r not in known))
    for j,b in enumerate(T):
        for i,a in enumerate(T[:j]):
            if max(a.bit_count(),b.bit_count())==4 and any(sf(a,b,z) for z in fixed):
                ca=capacity[i];cb=capacity[j];cut({i:cb,j:ca},ca*cb)
    def compatible(a,b):return bool(a&b) or any(not(v&a) and not(v&b) for v in fixed)
    for h in range(15):
        order=sorted(range(len(T)),key=lambda i:((T[i]*(17+h))^(T[i]>>(h%5)))%991)
        for seed in order[::4]:
            group=[seed]
            for i in order:
                if i!=seed and all(compatible(T[i],T[j]) for j in group):group.append(i)
            common_roots=max(sum(all(r&T[i] for i in group) for r in fixed if r&center) for center in [pbit,qbit])
            add(group,20-common_roots)
    return (len(T),sorted(C.items()),capacity,Counter(range(len(T))),len(T)),common

def main():
    mode=sys.argv[1];fn=H/'second9-linear.json';cases=domain();data=json.loads(fn.read_text()) if mode=='check' else []
    if mode=='check':assert list(map(tuple,[x[0] for x in data]))==cases
    fresh=[]
    for i,key in enumerate(cases):
        m,c=model(key);cert,upper=solve(m,data[i][1] if mode=='check' else None);item=[list(key),cert,upper,18+c];fresh.append(item)
        if mode=='check':assert item==data[i]
        print('second9',i,key,'exterior upper',upper,'needed',18+c,flush=True)
    if mode!='check':fn.write_text(json.dumps(fresh,separators=(',',':'))+'\n')
    print('closed',sum(x[2]<x[3] for x in fresh),'of',len(fresh))
if __name__=='__main__':main()
