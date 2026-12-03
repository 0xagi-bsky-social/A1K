"""Verify exported positive dual weights without calling an optimizer."""
import json,sys
from itertools import combinations

def sf(a,b,c):return a&b==a&c==b&c
def verify(row,support,degree_cap,graph_cap):
    H=row['H'];u=0
    for a in H:u|=a
    sites=[i for i in range(u.bit_length()) if u>>i&1]
    def norm(e):return sum(1<<j for j,i in enumerate(sites) if e>>i&1)
    H=list(map(norm,H));R=15<<len(sites);fixed=H+[R]
    saturated=sum(1<<i for i in range(support) if sum(a>>i&1 for a in fixed)==degree_cap)
    cand=[]
    for t in combinations(range(support),4):
        x=sum(1<<i for i in t)
        if x&R and x!=R and not(x&saturated) and not any(sf(a,b,x) for a,b in combinations(fixed,2)):cand.append(x)
    assert len(cand)==row['candidates']
    den=row['denominator'];covered=[0]*len(cand);value=0
    for J,cap,mul in row['weights']:
        assert mul>0 and len(set(J))==len(J)
        vals=[cand[j] for j in J];common=(1<<support)-1
        for x in vals:common&=x
        valid=len(J)<=cap
        if not valid:
            for n,c in [(1,degree_cap),(2,6),(3,2)]:
                for subset in combinations([i for i in range(support) if common>>i&1],n):
                    z=sum(1<<i for i in subset)
                    if c-sum(a&z==z for a in fixed)<=cap:valid=True
        valid|=any(graph_cap-sum(not(a&b) for b in fixed)<=cap and all(not(a&v) for v in vals) for a in fixed)
        valid|=(2 if len(H)==19 else 5)<=cap and all(all(x&a for a in H) for x in vals)
        if not valid:
            for a in fixed:
                t=a&vals[0]
                if 1<=t.bit_count()<=3 and all(x&a==t for x in vals):
                    if (10,3,1)[t.bit_count()-1]-sum((b&a)==t for b in fixed)<=cap:valid=True
        if not valid and degree_cap==16:
            for size in (2,3):
                for sites in combinations(range(support),size):
                    mask=sum(1<<i for i in sites)
                    if 15*size+1-sum((b&mask).bit_count() for b in fixed)<=cap and all(x&mask for x in vals):valid=True;break
                if valid:break
        if not valid and cap==1:
            valid=all(any(sf(x,y,a) for a in fixed) for x,y in combinations(vals,2))
        if not valid and min(19,20-sum(all(a&v for v in vals) for a in H))<=cap:
            valid=all(x&y or any(sf(x,y,a) for a in fixed) for x,y in combinations(vals,2))
        assert valid,(J,cap)
        for j in J:covered[j]+=mul
        value+=cap*mul
    value+=sum(max(0,den-v)for v in covered)
    assert value==row['numerator'] and value//den==row['cap']
    return value//den
if __name__=='__main__':
    args=list(map(int,sys.argv[1:4]))
    for line in sys.stdin:
        r=json.loads(line);u=verify(r,*args);print('root',r['root'],'candidate rows',r['candidates'],'integer upper',u,'needed',r['required'],flush=True)
