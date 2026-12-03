"""Branch on the exact size and shape of one outside trace, with integer replay."""
from collections import Counter
from functools import cache
from itertools import combinations,permutations
from math import lcm
from fractions import Fraction
from pathlib import Path
import json,sys
from pair_hull import HERE, catalogue, domain, bits, admissible
TYPES=catalogue()[1]
OUT=HERE

@cache
def edge_shapes(k):
    shapes=set()
    models=[[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]]
    models.extend([[(i,(i+1)%n) for i in range(n)] for n in (4,5)])
    for m in models:
        for E in combinations(m,k):
            nodes=sorted({a for uv in E for a in uv})
            def image(p):
                g=dict(zip(nodes,p))
                return tuple(sorted((1<<g[u])|(1<<g[v]) for u,v in E))
            shapes.add(min(image(p) for p in permutations(range(len(nodes)))))
    return sorted(shapes)

@cache
def shapes(t,k):
    if k==0:return [()]
    if t.bit_count()==1:
        return [tuple(map(int,row.split()[1:])) for row in
                (HERE.parent.parent/'low_moments/independent_models.txt').read_text().splitlines()
                if int(row.split()[0])==k and k<=8]
    if t.bit_count()==2:return edge_shapes(k)
    if t.bit_count()==4:return [(0,)] if k==1 else []
    if t.bit_count()==3:return [tuple(1<<i for i in range(k))] if k<=2 else []
    raise ValueError(t)

@cache
def initial(case,s):
    h=TYPES[case];ts,groups=domain(h,s)
    return tuple(ts),tuple(groups)

def build(case,s,empty,marked=(),caps=(),forbid_t=None):
    h=TYPES[case]; root=h+s; fixed=root+marked; n=max(h).bit_length()
    mask=(1<<n)-1; N=max(fixed).bit_length()
    ts,old=initial(case,s); idx={t:i for i,t in enumerate(ts)}
    capped=dict(caps)
    if empty:capped[0]=0
    if forbid_t is not None:capped[forbid_t]=sum(x&mask==forbid_t for x in marked)
    for t in capped:
        if capped[t]<sum(x&mask==t for x in marked):return [],[(0,-1)]
    typelimit={t:capped.get(t,99)-sum(x&mask==t for x in marked) for t in ts}
    if not marked:
        tr=list(ts)
    else:
        tr=[]
        for t in ts:
            if typelimit[t]==0:continue
            for k in range(5-t.bit_count()):
                for extra in combinations(range(n,N),k):
                    v=t|sum(1<<x for x in extra)
                    if v.bit_count()==4 and v in fixed:continue
                    if admissible(v | (((1<<(4-v.bit_count()))-1)<<N),fixed,0):tr.append(v)
    columns={t:0 for t in ts}
    for i,v in enumerate(tr):columns[v&mask]|=1<<i
    counts=Counter(v&mask for v in marked)
    groups={}
    def put(m,c):
        if m or c<0:groups[m]=min(c,groups.get(m,99))
    for m,c in old:
        flag=0
        for i in bits(m):flag |= columns[ts[i]]
        put(flag,c-sum(counts[ts[i]] for i in bits(m)))
    for t in capped:
        if t in columns:put(columns[t],typelimit[t])
    if marked:
        bypart={};byexact={}
        for i,t in enumerate(tr):
            bit=1<<i
            v=t
            while v:
                bypart[v]=bypart.get(v,0)|bit;v=(v-1)&t
            for j,r in enumerate(fixed):
                key=j,t&r
                byexact[key]=byexact.get(key,0)|bit
            k=t.bit_count()
            c=(20,16,6,2,1)[k]
            if any(t&r==t for r in fixed):c=(20,8,3,1,1)[k]
            put(bit,c)
        for u,m in bypart.items():
            k=u.bit_count()
            if k<=3:put(m,(0,16,6,2)[k]-sum(v&u==u for v in fixed))
        for j,r in enumerate(fixed):
            put(((1<<len(tr))-1)^byexact.get((j,0),0),44-sum(bool(r&v) for v in fixed))
            u=r
            while u:
                u=(u-1)&r
                k=u.bit_count()
                put(byexact.get((j,u),0),(20,8,3,1)[k]-sum(v!=r and v&r==u for v in fixed))
    return tr,sorted(groups.items())

def dual(tr,groups):
    if any(c<0 for m,c in groups):
        j=next(j for j,(m,c) in enumerate(groups) if c<0)
        return [-1,j]
    if not tr:return [1,[]]
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    indices=[];ptr=[0]
    for mask,c in groups:
        indices.extend(bits(mask));ptr.append(len(indices))
    mat=csr_matrix((np.ones(len(indices)),indices,ptr),shape=(len(groups),len(tr)))
    r=linprog(-np.ones(len(tr)),A_ub=mat,b_ub=[c for m,c in groups],method='highs')
    if not r.success:raise ValueError(r.message)
    y=[Fraction(max(0.,-float(x))).limit_denominator(1000000) for x in r.ineqlin.marginals]
    d=lcm(*(u.denominator for u in y));return [d,[(j,int(d*v)) for j,v in enumerate(y) if v]]

def checked(tr,gs,cert):
    scale,terms=cert
    if scale==-1:
        assert gs[terms][1]<0;return -10000
    assert type(scale)==int and scale>0
    cov=[0]*len(tr);cost=0
    for j,v in terms:
        assert type(j)==int and 0<=j<len(gs) and type(v)==int and v>0
        m,c=gs[j];cost+=c*v
        for i in bits(m):cov[i]+=v
    assert all(v>=scale for v in cov)
    return cost//scale

def cut(case,s,empty,t,k,caps,proofs=None,exact=False):
    n=max(TYPES[case]).bit_length()
    ps=[];largest=0
    for j,graph in enumerate(shapes(t,k)):
        marked=tuple(t|(e<<n) for e in graph)
        fixed=TYPES[case]+s
        if not all(admissible(x,fixed+marked[:i],0) for i,x in enumerate(marked)):
            continue
        tr,g=build(case,s,empty,marked,tuple(sorted(caps.items())),t if exact else None)
        cert=dual(tr,g) if proofs is None else proofs[len(ps)]
        upper=len(fixed)+k+checked(tr,g,cert)
        if upper>=57:return None,upper
        largest=max(largest,upper);ps.append(cert)
    if proofs is not None:assert len(ps)==len(proofs)
    return ps,largest

def propagate(case,s,empty,rounds=4):
    ts,_=initial(case,s);caps={}
    marks=[]
    for rnd in range(rounds):
        improved=False
        for t in sorted([t for t in ts if t],key=lambda t:(t.bit_count()==1,t)):
            k=min(caps.get(t,99),[0,8,6,2,1][t.bit_count()])
            while k>=1:
                ps,u=cut(case,s,empty,t,k,caps)
                if ps is None:break
                marks.append((t,k,ps));caps[t]=k-1;improved=True
                k-=1
        tr,gs=build(case,s,empty,(),tuple(sorted(caps.items())))
        cert=dual(tr,gs);upper=len(TYPES[case])+len(s)+checked(tr,gs,cert)
        p=OUT/f'cut_{case}_{sum(s)}_{int(empty)}.json'
        p.write_text(json.dumps([marks,cert,upper],separators=(',',':'))+'\n')
        print(case,s,empty,rnd,len(marks),upper,caps,flush=True)
        if upper<57 or not improved:break

def replay(path):
    case,add,ne=map(int,path.stem.split('_')[1:]);s=(add,) if add else ();caps={}
    marks,cert,expected=json.loads(path.read_text())
    for t,k,proofs in marks:
        assert k==min(caps.get(t,99),[0,8,6,2,1][t.bit_count()])
        out,_=cut(case,s,ne,t,k,caps,proofs)
        assert out is not None;caps[t]=k-1
    tr,gs=build(case,s,ne,(),tuple(sorted(caps.items())))
    assert expected==len(TYPES[case])+len(s)+checked(tr,gs,cert)
    print(case,s,ne,len(marks),expected,flush=True)

if __name__=='__main__':
    if sys.argv[1]=='replay':
        for path in sorted(HERE.glob('cut_*.json')):replay(path)
    else:
        case,s,ne=map(int,sys.argv[1:4])
        propagate(case,(s,) if s else (),bool(ne))
