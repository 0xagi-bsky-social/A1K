"""Solver-free arithmetic for the two simultaneous corner and subshore moments."""
from pathlib import Path
import sys,json
from collections import defaultdict

ROOT=Path(__file__).resolve().parent

def main(v):
    raw=json.loads((ROOT/f'projection_prices{v}.json').read_text());E={16:442,17:467,18:516}[v]
    assert len(raw)==4*(v-14)
    tests=defaultdict(list)
    for g,k,target,S,y,least,upper,bound in raw:
        rhs=[v-4,4,228,80,2520,g,228,1,-1,-24,-2040,2880,19836-12*E,-12996]
        assert S>0 and all(a<=0 for a in y[7:])
        assert upper==-sum(a*b for a,b in zip(rhs,y))-v*least
        den=(6 if target==11 else 12)*S
        num=(4440 if target==11 else 19836)*S-upper
        assert (num+den-1)//den==bound
        price=y.copy();price[target]+=S
        tests[(k,tuple(price),least)].append((g,k,target,bound))
    records=(ROOT/f'project{v}.txt').read_text().splitlines()
    prior=set()
    for line in records:
        flag,*z=line.split();d,h,W,Wh,c,s,t,_=map(int,z)
        item=(flag,d,h,W,Wh,c,s,t)
        if item in prior:continue
        prior.add(item)
    result=[]
    for (k,price,least),cases in tests.items():
        nz=[(j,x) for j,x in enumerate(price) if x]
        worst=0
        for flag,d,h,W,Wh,c,s,t in prior:
            if h>k:continue
            p=int(flag=='P');r=1-p
            col=(p,r,d,h,Wh,int(p and h>0),r*(3*(d+s)-t),int(d==16),
                 -int(p and h==k),-r*s,-c,c,W,-W)
            worst=max(worst,sum(q*col[j] for j,q in nz))
        assert -worst==least,(v,k,cases,worst,least)
        result.extend(cases)
    mins={t:min(b for _,_,s,b in result if s==t) for t in [11,12]}
    print('support',v,'signatures',len(prior),'certificates',len(raw),
          'all twenty-neighbor shores have total disjoint degrees at least',mins[11],
          'ambient edge lower',mins[12])

if __name__=='__main__':main(int(sys.argv[1]))
