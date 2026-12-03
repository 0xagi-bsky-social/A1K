"""Integer replay of three disjoint-pair certificates from the exported link and four-corner domains."""
from collections import Counter
from pathlib import Path
import json,struct

p=Path(__file__).resolve().parent
with (p/'spectrum_domain17.bin').open('rb') as f:
    n,nr,ns=struct.unpack('<III',f.read(12))
    allstars=list(struct.iter_unpack('<16H',f.read(32*ns)))
    allrows=list(struct.iter_unpack('<11H',f.read()))
    assert len(allrows)==nr
def profiles(h):
    def extend(left,total,g,acc):
        if g==14:
            if left==h and total==14*h and (not acc[0] or h>=4):yield tuple([*acc,h])
            return
        for c in range(left+1):
            rem=total-c*g
            if (left-c)*(g+1)<=rem<=(left-c)*14:yield from extend(left-c,rem,g+1,[*acc,c])
    return list(extend(17,220,9,[]))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def check(h,m):
    data=json.loads((p/f'edge17_h{h}_d{m}.json').read_text())
    W=data['weight_min'];scale=data['scale'];pr=dict(data['token_prices']);assert n not in pr
    original=(359,442,533,636,741,858)
    ps=[x for x in profiles(h) if dot(x,original)>=W]
    def capfilter(stars,caps,ps):
        loss=[max((dot(q,caps)-W for q in ps if q[j]),default=-100000)for j in range(6)]
        return [s for s in stars if caps[s[0]-9]-s[1]<=loss[s[0]-9]]
    S=capfilter(allstars,original,ps)
    counts={r[5:] for r in allrows}
    validcounts={c for c in counts if any(all(a<=b for a,b in zip(c,q))for q in ps)}
    R=[r for r in allrows if r[0]>=m and r[5:] in validcounts]
    while True:
        old=len(S)+len(R);offered={t for s in S for t in s[2:]};R=[r for r in R if set(r[1:5])<=offered]
        accepted={t for r in R for t in r[1:5]}|{n};S=[s for s in S if set(s[2:])<=accepted]
        caps=[max((s[1]for s in S if s[0]==j),default=-100000)for j in range(9,15)]
        ps=[q for q in ps if dot(q,caps)>=W]
        S=capfilter(S,caps,ps)
        if len(S)+len(R)==old:break
    maxima=[max((scale*s[1]-sum(pr.get(t,0)for t in s[2:])for s in S if s[0]==j),default=0)for j in range(9,15)]
    row=max(sum(pr.get(t,0)for t in r[1:5])for r in R)
    upper=max(dot(q,maxima)+55*row for q in ps)
    assert upper==data['upper']and row==data['row_max']and maxima==data['degree_maxima']
    print('peaks',h,'20-minus-row-degree at least',m,'weight cutoff',W,'profiles',len(ps),'links',len(S),'rows',len(R),'upper',upper,'scale',scale)
    if h<=4:assert upper<12540*scale
    else:print("E lower", -(-(18480*scale-upper)//(12*scale)), "18-degree deficit at most", 2*((upper-12540*scale)//(12*scale)))
if __name__=="__main__":
    import sys
    if len(sys.argv)>1:
        for h in range(5,14):check(h,2)
    else:
        for h,m in ((2,1),(3,1),(4,2)):check(h,m)
