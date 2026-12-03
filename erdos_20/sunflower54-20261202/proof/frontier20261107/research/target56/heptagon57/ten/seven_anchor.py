"""Mark three transversals forced by a disjoint mate of the seven-site ten-core."""

from itertools import combinations_with_replacement, permutations, product
from fractions import Fraction
from math import lcm
import json,sys
from refine import lift
from project import HERE, catalogue, domain, automorphisms, relabel, admissible


def triples(h):
    tr,_=domain(h,())
    proper=[t for t in tr if all(t&v for v in h)]
    assert proper==[67,69,70,88,104,112]
    autos=list(automorphisms(h))
    seen=set()
    for a in combinations_with_replacement(proper,3):
        for z in product(range(3),repeat=3):
            if sorted(set(z))!=list(range(max(z)+1)):continue
            members=tuple(sorted(t|1<<(7+i) for t,i in zip(a,z)))
            if members in seen:continue
            for p in autos:
                for q in permutations(range(max(z)+1)):
                    combined=list(p)+[7+v for v in q]
                    seen.add(tuple(sorted(relabel(t,combined) for t in members)))
            if all(admissible(t,h+members[:i],1) for i,t in enumerate(members)):
                yield members


def check(make=False):
    h=catalogue()[1][1]
    path=HERE/'seven_anchor.json'
    archive=[] if make else json.loads(path.read_text())
    count=0;open_=0
    for i,members in enumerate(triples(h)):
        # Mark the disjoint neighbor itself, with four fresh sites.
        size=max(members).bit_length()
        anchor=15<<size
        given=members+(anchor,)
        tr,gs=lift(h,(),given,False)
        if make:
            from scipy.optimize import linprog
            r=linprog([-1]*len(tr),A_ub=[[m>>j&1 for j in range(len(tr))] for m,c in gs],
                      b_ub=[c for m,c in gs])
            assert r.success
            y=[Fraction(max(0,-float(q))).limit_denominator(20000) for q in r.ineqlin.marginals]
            scale=lcm(*(q.denominator for q in y))
            terms=[(j,int(scale*q)) for j,q in enumerate(y) if q]
            archive.append([members,scale,terms])
        ids,scale,terms=archive[i];assert tuple(ids)==members and type(scale)==int and scale>0
        assert all(type(j)==int and 0<=j<len(gs) and type(q)==int and q>0 for j,q in terms)
        assert all(sum(q for j,q in terms if gs[j][0]>>k&1)>=scale for k in range(len(tr)))
        upper=14+sum(gs[j][1]*q for j,q in terms)//scale
        if upper>=57:print('remaining',members,upper,flush=True);open_+=1
        count+=1
    assert count==len(archive)
    if make:path.write_text(json.dumps(archive,separators=(',',':'))+'\n')
    print('boards',count,'remaining',open_)


if __name__=='__main__':check(sys.argv[1:]==['--generate'])
