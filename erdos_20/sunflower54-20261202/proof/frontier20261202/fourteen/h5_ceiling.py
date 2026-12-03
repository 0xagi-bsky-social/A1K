"""Rebuild maximal-weight physical stars at the sole five-peak spectrum attaining deficit 36."""
from collections import Counter,defaultdict
from pathlib import Path
from struct import iter_unpack
p=Path(__file__).resolve().parent
old=p.parents[1]/'frontier20261127'
raw=p.parents[1]/'frontier20261120_push/next'
tokens=[tuple(map(int,l.split())) for l in (raw/'tokens.txt').open()]
code={t:i for i,t in enumerate(tokens)}
pops={9:4,10:1,13:8,14:5}
weights={9:359,10:442,13:741,14:858}
assert sum(pops[g]*weights[g] for g in pops)==11880+6*36
def val(t):
    d,*tags=t
    n2=sum(x%4 for x in tags);n3=sum(x//4 for x in tags)
    return 3*(2*d-1-n2-n3)-n3
def make_tokens(K):
    d=len(K)
    for r in K:
        tags=[]
        for j in range(r.bit_length()):
            b=1<<j
            if r&b:tags.append(sum(int((k&r)==b)+4*int((k&r)==(r^b)) for k in K))
        yield code[(d,*sorted(tags))]
stars=set();counts=Counter()
for l in (raw/'all_links.txt').open():
    d,*k=map(int,l.split())
    if d not in pops or max(k).bit_length()>=18:continue
    w=3*d*d+sum(6 if not(a&b) else -2 if (a&b).bit_count()==2 else 0 for j,a in enumerate(k) for b in k[:j])
    assert w<=weights[d]
    if w==weights[d]:
        ts=tuple(sorted(make_tokens(k)));assert sum(val(tokens[x]) for x in ts)==w
        counts[d]+=1;stars.add(ts)
possible=set(t for s in stars for t in s);R=set()
for r in iter_unpack('<4H',(old/'support/all55_cap18.bin').read_bytes()):
    if not all(x in possible for x in r):continue
    hist=Counter(tokens[t][0] for t in r)
    if any(n>pops[g] for g,n in hist.items()):continue
    score=sum(val(tokens[x]) for x in r);assert score%6==0
    delta=score//6-36
    if 0<=delta<=20:R.add((delta,tuple(sorted(r))))
print('maximizing complete links',sorted(counts.items()),'token multisets',len(stars),'eligible rows',len(R))
while stars:
    available={t for s in stars for t in s}
    R={r for r in R if set(r[1])<=available}
    low={t:min(d for d,r in R if t in r) for t in {x for d,r in R for x in r}}
    high={t:max(d for d,r in R if t in r) for t in low}
    stars={s for s in stars if all(t in low for t in s)}
    groups={g:[s for s in stars if len(s)==g] for g in pops}
    print('row deficits',sorted(Counter(d for d,r in R).items()),'star signatures',[(g,len(G)) for g,G in groups.items()])
    if not all(groups.values()):print('contradiction: missing required point degree');break
    lo={g:min(sum(low[t] for t in s) for s in G) for g,G in groups.items()}
    hi={g:max(sum(high[t] for t in s) for s in G) for g,G in groups.items()}
    a=sum(pops[g]*lo[g] for g in pops);b=sum(pops[g]*hi[g] for g in pops)
    print('fourfold sum bounds',a,b,'target',4*36)
    if not a<=4*36<=b:print('contradiction: global deficit');break
    new={s for s in stars if a-lo[len(s)]+sum(low[t] for t in s)<=4*36<=b-hi[len(s)]+sum(high[t] for t in s)}
    if new==stars:print('this relaxed domain survives');break
    stars=new
