"""Trace projections with or without a row disjoint from the eight-site core."""

from functools import cache
from itertools import combinations
from math import lcm
from fractions import Fraction
from project import HERE, catalogue, domain, admissible, bits
import json,sys


@cache
def initial(h,s):return domain(h,s)


def lift(h,s,given,without_empty):
    n=max(h).bit_length()
    ground=(1<<n)-1
    fixed=h+s+given
    sites=list(range(max(fixed).bit_length()))
    ts,prior=initial(h,s)
    tr=[]
    for k in range(5):
        for q in combinations(sites,k):
            t=sum(1<<i for i in q)
            if t&ground not in ts or (without_empty and not t&ground):continue
            if k==4 and t==t&ground:continue
            row=t|sum(1<<(15+j) for j in range(4-k))
            if admissible(row,fixed,0):tr.append(t)
    gs={}
    def put(m,c):
        if m:gs[m]=min(gs.get(m,100),c)
    def select(pred):
        return sum(1<<i for i,t in enumerate(tr) if pred(t))
    for m,c in prior:
        put(select(lambda t:m>>ts.index(t&ground)&1),c-sum(m>>ts.index(z&ground)&1 for z in given))
    for k in (1,2,3):
        for q in combinations(sites,k):
            u=sum(1<<i for i in q)
            put(select(lambda t:t&u==u),(0,16,6,2)[k]-sum(v&u==u for v in fixed))
    for i,t in enumerate(tr):
        k=t.bit_count()
        c=(20,16,6,2,1)[k]
        if any(v&t==t for v in fixed):c=(20,8,3,1,1)[k]
        put(1<<i,c)
    for g in fixed:
        put(select(lambda t:bool(g&t)),44-sum(bool(g&v) for v in fixed))
        for k in range(4):
            for q in combinations(bits(g),k):
                u=sum(1<<i for i in q)
                put(select(lambda t:t&g==u),(20,8,3,1)[k]-sum(v!=g and v&g==u for v in fixed))
    return tr,sorted(gs.items())


def domains():
    h=catalogue()[1][2]
    for s in ((),(195,),(198,),(216,),(240,)):
        possible=[u for u in range(256) if u.bit_count()<=3 and u not in h and
                  admissible(u,h+s,0) and all(t&u for t in h)]
        assert set(possible)<={50,52}
        assert all(any(row&u==u for row in h) for u in possible)
        for given, empty in [((),True)]+[
                ((50|256,52|v),False) for v in (256,512)
                if s and len(possible)==2 and all(admissible(x,(h+s+(50|256,52|v))[:j],1)
                    for j,x in enumerate(h+s+(50|256,52|v)))]:
            yield [list(s),list(given),empty],len(h)+len(s)+len(given),lift(h,s,given,empty)


def check(generate=False):
    path=HERE/'refined.json';archive=[] if generate else json.loads(path.read_text())
    count=0
    for i,(key,fixed,(tr,gs)) in enumerate(domains()):
        if generate:
            from scipy.optimize import linprog
            r=linprog([-1]*len(tr),A_ub=[[m>>i&1 for i in range(len(tr))] for m,c in gs],
                      b_ub=[c for m,c in gs])
            assert r.success
            ys=[Fraction(max(0.,-float(v))).limit_denominator(20000) for v in r.ineqlin.marginals]
            scale=lcm(*(y.denominator for y in ys))
            archive.append([key,scale,[(j,int(scale*y)) for j,y in enumerate(ys) if y]])
        name,scale,terms=archive[i];assert name==key and type(scale)==int and scale>0
        assert all(type(j)==int and 0<=j<len(gs) and type(w)==int and w>0 for j,w in terms)
        assert all(sum(w for j,w in terms if gs[j][0]>>k&1)>=scale for k in range(len(tr)))
        upper=fixed+sum(gs[j][1]*w for j,w in terms)//scale
        print(key,upper)
        count+=1
    assert count==len(archive)
    if generate:path.write_text(json.dumps(archive,separators=(',',':'))+'\n')

if __name__=='__main__':check(sys.argv[1:]==['--generate'])
