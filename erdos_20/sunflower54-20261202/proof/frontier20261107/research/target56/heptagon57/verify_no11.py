"""Generate or check exact terminal upper covers; check mode uses the standard library."""

import argparse
import json
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import lcm
from eleven_ambient import admissible, extend, matching_permutations, WITNESS
from eleven_lp import HERE, linear_inequalities, models
from marked_pool import MODELS, inequalities, placements
from single_case import construct


def local_facts():
    ext = []
    faces=[sum(1<<i for i in q) for q in combinations(range(4),3)]
    for n in range(1,5):
        for counts in combinations_with_replacement((1,2),n):
            site=3 if n==1 else 4
            b=[]
            for m,face in zip(counts,faces):
                for _ in range(m):
                    b.append(face | (1<<site))
                    site+=1
            pool=[q for q in range(1<<site) if q.bit_count()==4 and admissible(q,b,2)]
            extend(b,pool,ext)
    assert len(ext)==3 and all(next(matching_permutations(v,WITNESS),None) is not None for v in ext)
    more=[u for u in range(256) if u.bit_count()<=4 and admissible(u,WITNESS,1)]
    assert more==[195,201,202,212,228,240]
    tet=[sum(1<<i for i in q) for q in combinations(range(4),3)]
    r16=tet+[(1<<v)|(1<<i)|(1<<j) for v in range(4)
             for i,j in combinations(range(4,7) if v<2 else range(7,10),2)]
    marked=0
    for core in combinations(r16,8):
        if not all(u&v for u,v in combinations(core,2)):continue
        deg=[sum(r>>i&1 for r in core) for i in range(10)]
        if sorted(d for d in deg if d)!=[1,1,4,4,4,5,5]:continue
        marked+=1
        leaves=sum(1<<i for i,d in enumerate(deg) if d==1)
        assert all((leaves|(1<<i)) in r16 for i,d in enumerate(deg) if d==5)
    assert marked==2


def terminal_boards():
    for s in ((),(212,)):
        for a in (6,7,8):
            for b in (6,7,8):
                if a<=6 or b>=7:
                    atoms,groups=inequalities(s,a,b)
                    yield ['simple',list(s),a,b],11+len(s),atoms,groups
                    continue
                for idx,model in enumerate(MODELS):
                    if len(model)!=a:continue
                    for f,g,tails in placements(s,model):
                        if not s and idx==7 and (f,g) in [(-1,5),(5,-1)]:continue
                        atoms,groups=inequalities(s,a,b,tails)
                        yield ['pool',list(s),a,b,idx,f,g],11+len(s),atoms,groups
    tr,groups=construct()
    for y,k in [(2,6),(8,6),(20,2),(36,2),(48,2)]:
        yield ['last',y,k],18,tr,groups+[(sum(1<<i for i,t in enumerate(tr) if t&63==y),k)]
    special=groups+[(sum(1<<i for i,t in enumerate(tr) if t&63==y),2) for y in (4,16,32)]
    yield ['last','opposite'],18,tr,special


def canonical_groups(groups):
    g={}
    for m,c in groups:
        if m:g[m]=min(g.get(m,c),c)
    return sorted(g.items())


def integer_cover(atoms,groups):
    import numpy as np
    from scipy.optimize import linprog
    a=np.array([[m>>i&1 for i in range(len(atoms))] for m,c in groups])
    result=linprog(-np.ones(len(atoms)),A_ub=a,b_ub=[c for m,c in groups])
    assert result.success
    dual=[Fraction(max(0.,-float(v))).limit_denominator(10000) for v in result.ineqlin.marginals]
    scale=lcm(*(v.denominator for v in dual))
    return {'scale':scale,'terms':[[i,int(scale*v)] for i,v in enumerate(dual) if v]}


def check(atoms,groups,proof):
    scale,terms=proof['scale'],proof['terms']
    assert type(scale)==int and scale>0
    assert all(type(i)==int and 0<=i<len(groups) and type(w)==int and w>0 for i,w in terms)
    assert all(sum(w for i,w in terms if groups[i][0]>>j&1)>=scale for j in range(len(atoms)))
    return sum(groups[i][1]*w for i,w in terms)//scale


def verify_initial():
    records=json.loads((HERE/'eleven_certificates.json').read_text())
    assert [tuple(r['added']) for r in records]==list(models())
    survivors=[]
    for r in records:
        s=tuple(r['added'])
        tr,groups=linear_inequalities(s)
        ids={m:i for i,(m,c) in enumerate(groups)}
        record={'scale':r['scale'],'terms':[(ids[m],w) for m,w in r['terms']]}
        upper=11+len(s)+check(tr,groups,record)
        assert upper==r['upper']
        if upper>=57:survivors.append(s)
    assert survivors==[(),(212,)]
    print('eight-site boards',len(records),'requiring additional steps',survivors)


if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--generate',action='store_true')
    options=arg.parse_args()
    local_facts()
    verify_initial()
    path=HERE/'no11_terminals.json'
    archive=[] if options.generate else json.loads(path.read_text())
    maxima={}
    count=0
    for i,(label,fixed,atoms,prep) in enumerate(terminal_boards()):
        groups=canonical_groups(prep)
        if options.generate:
            cert=integer_cover(atoms,groups)
            archive.append({'label':label,**cert})
        record=archive[i]
        assert record['label']==label
        upper=fixed+check(atoms,groups,record)
        assert upper<=56,(label,upper)
        count+=1
        maxima[label[0]]=max(upper,maxima.get(label[0],0))
    assert count==len(archive)
    if options.generate:path.write_text(json.dumps(archive,separators=(',',':'))+'\n')
    print('verified',count,'terminal boards; upper bounds by stage',maxima)
