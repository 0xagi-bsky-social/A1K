"""Generate the narrow central point tables for a direct two-hub enumeration."""
from six_three import system
from hull_price import exact,members,np
import json

def build():
    f,H,ts,cs,tabs,tri=system(3);b,d,w,eta=json.loads((f/'3.high-2.json').read_text());slack=b-34*d
    assert exact(len(ts),cs,tabs+[tri],d,w,eta)==b and slack>=0 and min(eta[-1])>=0
    cap=[16 if t.bit_count()==1 else 6 if t.bit_count()==2 else 2 for t in ts];cov=[0]*len(ts)
    cuts=list(cs)
    for j,g in w:
        J,limit=cs[j]
        for i in J:cov[i]+=g
        lb=limit-slack//g
        if lb>0:cuts.append(([i for i in range(len(ts)) if i not in J],34-lb))
    stored=[]
    for (J,A),co in zip(tabs+[tri],eta):
        for C,coefficient in zip(J,co):
            for i in members(C):cov[i]+=coefficient
        score=A@np.asarray(co,dtype=np.int64)
        allowed=A[score>=max(0,np.max(score,initial=0))-slack]
        stored.append(([members(C) for C in J],allowed))
    for i,paid in enumerate(cov):
        if paid>d:cap[i]=min(cap[i],slack//(paid-d))
    for J,ub in cuts:
        if len(J)==1:cap[J[0]]=min(cap[J[0]],ub)
    file=f/'3.two_hubs.in'
    with file.open('w')as out:
        def row(*items):print(*items,file=out)
        row(len(ts),len(H),len(cuts),len(tabs));row(*ts);row(*H);row(*cap)
        for J,c in cuts:row(len(J),c,*J)
        for J,T in stored[:-1]:
            row(len(J),len(T))
            for C in J:row(len(C),*C)
            for a in T:row(*a)
    print('signed price',b,'denominator',d,'slack',slack,'point patterns',[len(A)for J,A in stored[-7:-1]],flush=True)
if __name__=='__main__':build()
