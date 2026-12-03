"""All support traces on the last marked-pool board, with no unmarked internal row."""

from itertools import combinations
from marked_pool import MODELS, constraints, inequalities, placements
from eleven_ambient import admissible
from eleven_lp import WITNESS, bits


def anchors():
    tails=next(t for f,g,t in placements((),MODELS[7]) if (f,g)==(-1,5))
    extra=tuple(1|h for h in tails)
    fixed=WITNESS+extra
    return tails,extra,fixed


def construct():
    tails,extra,fixed=anchors()
    board=255
    for r in extra:board|=r
    sites=list(bits(board))
    tr=[]
    for k in range(1,5):
        for s in combinations(sites,k):
            t=sum(1<<i for i in s)
            if not t&255 or t&63==1 or (k==4 and t&255==t):continue
            row=t|sum(1<<(22+i) for i in range(4-k))
            if admissible(row,fixed,0):tr.append(t)
    groups={}
    def put(m,c):
        if m:groups[m]=min(groups.get(m,999),c)
    # Pull back the previous-stage inequalities; debit rows now fixed.
    atoms,prior=inequalities((),7,6,tails)
    ts,_=constraints(())
    slots={(ts[i],u):j for j,(i,u,v) in enumerate(atoms)}
    outside=board&~63
    def source(t):
        v=t&63
        return slots[t&255, t&outside if v in (4,16,32) else -1]
    tr=[t for t in tr if (t&255,t&outside if t&63 in (4,16,32) else -1) in slots]
    indices=[source(t) for t in tr]
    used=[source(t) for t in extra]
    for m,c in prior:
        put(sum(1<<i for i,j in enumerate(indices) if m>>j&1),
            c-sum(m>>j&1 for j in used))
    for k in (1,2,3):
        for s in combinations(sites,k):
            u=sum(1<<i for i in s)
            put(sum(1<<j for j,t in enumerate(tr) if t&u==u),
                (0,16,6,2)[k]-sum(h&u==u for h in fixed))
    for i,t in enumerate(tr):
        k=t.bit_count()
        cap=(0,16,6,2,1)[k]
        if any(h&t==t for h in fixed):cap=(0,8,3,1,1)[k]
        put(1<<i,cap)
    for h in fixed:
        put(sum(1<<j for j,t in enumerate(tr) if t&h),44-sum(bool(g&h) for g in fixed))
        for k in range(4):
            for s in combinations(bits(h),k):
                u=sum(1<<i for i in s)
                put(sum(1<<j for j,t in enumerate(tr) if t&h==u),
                    (20,8,3,1)[k]-sum(g!=h and g&h==u for g in fixed))
    return tr,sorted(groups.items())

