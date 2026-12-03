"""Enumerate all pointed spines for the nine-member two-intersecting case."""
from trace_descent import HERE
from ten import canonical, admissible
from itertools import combinations,combinations_with_replacement
from functools import cache
from collections import Counter
import json

@cache
def family_types(N):
    faces=[sum(1<<i for i in s) for s in combinations(range(4),3)]
    family=set()
    def grow(h,opts):
        if len(h)==N:
            family.add(canonical(h));return
        while len(h)+len(opts)>=N:
            r=opts.pop();f=h+[r];grow(f,[z for z in opts if admissible(z,f,2)])
    for n in range(1,5):
        for nums in combinations_with_replacement((1,2),n):
            site=3 if n==1 else 4;h=[]
            for a,t in zip(nums,faces):
                for i in range(a):
                    h.append(t|(1<<site));site+=1
            if len(h)<=N:
                grow(h,[v for v in range(1<<site) if v.bit_count()==4 and admissible(v,h,2)])
    return sorted(family)
if __name__=='__main__':
    for i,h in enumerate(family_types(9)):
        n=max(h).bit_length();p=[t for t in range(1<<n) if t.bit_count()==4 and admissible(t,h,0)
                                and not all((t&x).bit_count()>=2 for x in h)]
        print(i,n,len(p),h,flush=True)
