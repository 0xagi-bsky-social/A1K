"""Check ordinary shore witnesses and count proper traces on their actual supports."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from functools import reduce
from operator import or_
import sys
p=Path(__file__).resolve().parent
input_name=sys.argv[1] if len(sys.argv)>1 else 'all_max8_twenty.log'
degree=int(sys.argv[2]) if len(sys.argv)>2 else 8
records=Counter();profiles={};prices={};hi=Counter()
for line in (p/input_name).read_text().splitlines():
    if not line.startswith('witness '):continue
    _,idx,*nums=line.split()
    H=list(map(int,nums));S=reduce(or_,H,0);Q=[x for x in range(14)if S>>x&1];s=len(Q)
    for g in H:assert g.bit_count()==4
    assert len(set(H))==20 and all(e&f for e,f in combinations(H,2)) and all(len({e&f,e&g,f&g})>1 for e,f,g in combinations(H,3))
    d=[sum((e>>x)&1 for e in H)for x in Q];assert max(d)==degree
    Z=[(a&b,a^b)for a,b in combinations(H,2)]
    proper={j:[] for j in (1,2,3,4)}
    for j in (1,2,3,4):
        for T in combinations(Q,j):
            z=sum(1<<x for x in T)
            if z in H:continue
            if any(not (a&z) for a in H) and not any((u&z)==u and not(v&z) for u,v in Z):proper[j].append(z)
    profile=tuple(len(proper[j])for j in (1,2,3,4));key=(s, d.count(8),profile);records[key]+=1
    price=sum((20 if t==1 else 6 if t==2 else 2-sum((row&z)==z for row in H)) for t in (1,2,3) for z in proper[t])
    if key not in profiles or price>prices[key]:profiles[key]=(H,proper,price);prices[key]=price
    hi[price]+=1
for k,num in sorted(records.items()):
    H,T,price=profiles[k];print('support,eights,trace counts',k,'witnesses',num,'possible mixed rows at most',price,'representative',H, T if price else '')
print('marked completions',sum(records.values()),'trace profiles',len(records),'mixed price histogram',sorted(hi.items()))
