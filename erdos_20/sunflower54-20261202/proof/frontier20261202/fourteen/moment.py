"""Aggregate a bound for the total physical-link weight on the actual board."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations,product
from functools import lru_cache
from fractions import Fraction
here=Path(__file__).resolve().parent
raw=here.parents[1]/'frontier20261120_push/next/all_links.txt'
def features(v):
    choices=defaultdict(set)
    for l in raw.open():
        d,*k=map(int,l.split())
        if not 9<=d<=14 or max(k).bit_length()>=v:continue
        neighbors=[[j for j in k if j!=i and (j&i).bit_count()==2] for i in k]
        b=sum(map(len,neighbors))//2;g0=sum(not(a&b) for a,b in combinations(k,2))
        w=3*d*d+6*g0-2*b
        c=sum(2*(len(n)==0)-(len(n)==3) for n in neighbors)
        choices[d].add((w,b,c))
    return choices
def profiles(v):
    def expand(left,m,unassigned,p):
        if m==14:
            if left*m==unassigned and left>=2 and (v==17 or left<=9) and (p[0]==0 or left>=4):
                yield p+(left,)
            return
        for j in range(left+1):
            if (left-j)*(m+1)<=unassigned-j*m<=(left-j)*14:
                yield from expand(left-j,m+1,unassigned-m*j,p+(j,))
    return list(expand(v,9,220,()))
def main(v):
    stars=features(v);ps=profiles(v);counts=defaultdict(list)
    opts=[max(w for w,b,c in stars[d]) for d in range(9,15)]
    # The two nonnegative slacks are sum b-96 and 92-sum c.
    prices=[]
    for s,a,t in [(s,a,t) for s in (1,2,4) for a in range(0,16*s+1) for t in range(0,4*s+1)]:
        if any(s%p==a%p==t%p==0 for p in (2,)):continue
        prices.append((s,a,t,[max(s*w+a*b-t*c for w,b,c in stars[d]) for d in range(9,15)]))
    for p in ps:
        w0=sum(x*y for x,y in zip(opts,p))
        upper,sa,aa,tt=min(((sum(x*y for x,y in zip(p,gs))-96*a+92*t)//s,s,a,t) for s,a,t,gs in prices)
        # D is even and W=11880+6D.
        cap=2*((upper-11880)//12);base=2*((w0-11880)//12)
        counts[p[-1]].append((p,base,cap,sa,aa,tt))
    print('v',v,'all physically possible (w,b,c) by degree',list(map(lambda x:len(stars[x]),range(9,15))),'spectrum count',len(ps))
    print('h profiles base_D upper_D min_D_cap eliminated_by_base eliminated_by_moments newly_reduced')
    for h,items in sorted(counts.items()):
        print(h,len(items),max(y[1] for y in items),max(y[2] for y in items),min(y[2] for y in items),sum(y[1]<12 for y in items),sum(y[2]<12 for y in items),sum(y[2]<y[1] for y in items))
    import json
    (here/f'moment{v}.json').write_text(json.dumps([item for group in counts.values() for item in group]))
if __name__=='__main__':
    for n in (18,17):main(n)
