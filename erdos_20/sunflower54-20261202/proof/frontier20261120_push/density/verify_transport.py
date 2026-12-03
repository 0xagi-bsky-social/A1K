"""Recompute the 19-site edge floor from integer multipliers and the independent census.
No optimizer, numerical libraries, or claimed site ceilings are required."""
import itertools as it
import json
from collections import Counter
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CENSUS = ROOT.parents[1] / 'frontier20261107/research/target56/low_moments/independent_models.txt'
MODELS = {}
for line in CENSUS.read_text().splitlines():
    length, *masks = map(int, line.split())
    MODELS.setdefault(length, []).append(tuple(frozenset(j for j in range(x.bit_length()) if x >> j & 1) for x in masks))
U = {6:162, 7:219, 8:288, 9:359, 10:442, 11:533, 12:636, 13:741, 14:858, 15:981, 16:1116}
REPMIN = (0,0,0,1,2,4,6)
REPMAX = (0,0,1,3,4,5,6)
BOARD = 19
TARGET = 13224
SCALE = 6000000

def hist(f):
    h = Counter(x for row in f for x in row)
    return tuple(sorted(h.values())), sum(len(a & b) == 2 for a,b in it.combinations(f,2))

@cache
def low_rows(d, limit):
    exact = set()
    for a,b in it.product(MODELS[d//2],MODELS[(d+1)//2]):
        h,p = hist(a); j,k = hist(b)
        exact.add((tuple(sorted(h+j)),p+k))
    out=[]
    def choose(q, rem, left, bins):
        if q <= 0:
            if rem: return
            h=tuple(v for v in range(1,7) for _ in range(bins[v]))
            overlap=sum(i*(i-1)//2 for i in h)
            lo=(1+sum(REPMIN[i] for i in h))//2
            hi=sum(REPMAX[i] for i in h)//2
            for p in range(lo,hi+1):
                e=d*(d-1)//2-overlap+p
                if e<0 or 4*e>d*d: continue
                if e==d*d//4 and (h,p) not in exact: continue
                out.append((bins.copy(),3*d*d+6*e-2*p))
            return
        for n in range(min(left,rem//q)+1):
            bins[q]=n
            choose(q-1,rem-q*n,left-n,bins)
    choose(6,3*d,limit,[0]*7)
    assert out
    return out

@cache
def templates(d):
    if d==17:
        a=list(map(frozenset,it.combinations(range(4),3)))
        a.extend(frozenset((h,i,j)) for h in range(4) for i,j in it.combinations(range(4,7) if h<2 else range(7,10),2))
        return [a]
    out=[]
    for anchor,other in it.product(MODELS[8],MODELS[d-8]):
        count=Counter(x for row in anchor for x in row)
        leaves=sorted(x for x,n in count.items() if n==1)
        rest=sorted(set.union(set(),*other))
        def extend(i,mp,used):
            if i<len(leaves):
                extend(i+1,mp,used)
                for y in rest:
                    if y not in used:
                        extend(i+1,mp | {y:leaves[i]},used|{y})
                return
            f=list(anchor)+[frozenset(mp.get(y,20+y) for y in r) for r in other]
            if any(x&y==x&z==y&z for x,y,z in it.combinations(f,3)): return
            if max(sum(not a&b for a in f) for b in f)!=8: return
            out.append(f)
        extend(0,{},set())
    return out

def lprice(w,m,q):return w[6*(m-6)+q-1]
def mprice(w,m):return w[24+m-6]

def template_cap(f, special, exception, w):
    d=len(f)
    s=[sum(not a&b for b in f) for a in f]
    t=[sum(len(a&b)==2 for b in f) for a in f]
    W=3*d*d+3*sum(s)-sum(t)
    available=[]
    for x in set.union(set(),*f):
        rows=[i for i,a in enumerate(f) if x in a]
        q=len(rows)
        charge=sum(3*(23-d-s[i])+t[i] for i in rows)
        values=[0]
        for m in range(6,10):
            if q>min(6,d+m-18):continue
            companion=46+int(special and (d<16 or exception))
            if any(2*m-q+d+s[i]+companion<76+t[i] for i in rows):continue
            values.append(lprice(w,m,q)-mprice(w,m)*charge)
        value=max(values)
        if value>0:available.append((sum(1<<i for i in rows),value))
    states={0:0}
    for support,value in available:
        states2=states.copy()
        for used,old in states.items():
            if support&used:continue
            key=support|used
            states2[key]=max(states2.get(key,0),old+value)
        states=states2
    return 60*(w[-1]*W+max(states.values()))

def caps(w,special,limit):
    assert len(w)==29 and w[-1]==100000 and all(v>=0 for v in w[24:28])
    out=[]
    for d in range(6,18):
        if d<10:
            out.append(60*max(w[-1]*W+mprice(w,d)*(W-21*d)-sum(b[q]*lprice(w,d,q) for q in range(1,7)) for b,W in low_rows(d,limit)))
            continue
        options=[]
        if d>=15:
            options.extend(template_cap(f,special,d==17,w) for f in templates(d))
        if d<=15:
            mx=7 if d==15 else 8
            E=min(d*d//4,d*mx//2)
            P=max(d-8,(d*(d-1)-2*E-3*d+5)//6)
            W=min(U[d],3*d*d+6*E-2*P)
            signed=[0]
            for m in range(6,10):
                for q in range(1,1+min(6,m+d-18)):
                    s=min(mx,d-q)
                    if 2*m-q+d+s+46+int(special)<76:continue
                    charge=3*q*(23-d-s)+2*REPMIN[q]
                    signed.append(60*d//q*(lprice(w,m,q)-mprice(w,m)*charge))
            options.append(60*w[-1]*W+max(signed))
        out.append(max(options))
    return tuple(out)

def profiles(d=16, used=0, total=0, moment=0, counts=None):
    if counts is None:counts=[0]*17
    left=BOARD-used
    if total+left*d<228 or total+left*6>228:return
    if 2*moment+9*((d+6)*(228-total)-6*d*left)<2*TARGET:return
    if d>6:
        for n in range(left+1):
            counts[d]=n
            yield from profiles(d-1,used+n,total+n*d,moment+n*U[d],counts)
        return
    if total+6*left!=228:return
    counts[6]=left
    n=counts;h=n[16]
    bare=moment+left*U[6]-108*max(0,h-1)
    nonsplit=max(0,36*n[6]-14*n[14]-14*n[15]-56*int(h>0))
    if nonsplit>n[15] or bare-16*nonsplit<TARGET:return
    if sum(m*n[m] for m in range(6,10))+h>57 or 4*h>4+3*sum(n[6:15]):return
    for m in range(6,10):
        if n[m] and sum(n[d]*max(0,min(6,m+d-18)) for d in range(10,17))<3*m:return
        if 3*sum(d*n[d] for d in range(6,m+1))>sum(d*n[d] for d in range(19-m,17)):return
    yield tuple(n)

def main():
    bank=json.loads((ROOT/'pricebank_13224.json').read_text())
    groups={(k,s):[tuple(w) for w,_ in rows] for k,s,rows in bank}
    assert all(len(w)==29 for ws in groups.values() for w in ws)
    @cache
    def priced(k,s,limit):return [caps(w,s,limit) for w in groups[k,s]]
    # This comparison never uses the reported ceilings to reject a profile.
    for k,s,rows in bank:
        assert [tuple(x) for _,x in rows]==priced(k,s,19-k)
    print('literal star counts',*[len(templates(d)) for d in [15,16,17]])
    hard=seen=0;worst=0;receipt={}
    for n in profiles():
        k=sum(n[6:10])
        for s in range(1+int(n[16]>0)):
            seen+=1
            # Type 16 means the unique nonexceptional sixteen whenever present.
            # Type 17 is a sixteen with the exceptional R16 link.
            multiplicities=list(n[6:16])+[s,n[16]-s]
            evaluate=lambda cap: sum(x*y for x,y in zip(multiplicities,cap))
            value=min(map(evaluate,priced(k,s,19-k)))
            if value>=TARGET*SCALE:
                # All positive neighbor labels of any low point are high and have
                # degree at least 19 minus its own. This permissible union is
                # largest for the largest present low degree.
                maxlow=max(m for m in range(6,10) if n[m])
                allowed=sum(n[19-maxlow:17])
                assert allowed<19-k
                value=min(map(evaluate,priced(k,s,allowed)))
                hard+=1
                print('restricted',n[6:],s,allowed,value,'/',SCALE)
            if value>=TARGET*SCALE:raise AssertionError((n,s,value))
            worst=max(worst,value)
            receipt[k,s]=receipt.get((k,s),0)+1
    print('certified',seen,'cases',receipt,'tightened',hard)
    print('maximum rational upper among priced cases',worst,'/',SCALE,'<',TARGET)
    print('sum W = 19836 - 12E implies E >= 552')
if __name__=='__main__':main()
