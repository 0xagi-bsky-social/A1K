"""Independent projections, exact arithmetic certificate checks, and support counting."""
from pathlib import Path
from functools import cache,lru_cache
from itertools import combinations,permutations,product
from math import comb
from collections import Counter
import json,sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent))
from leaf_replay import condition,by_n
from catalogue_domains import orbit,components,fileints
from supports import shape
def un(xs):return sum(1<<x for x in xs)
def faces(m,sites):return tuple(un(t) for i,t in enumerate(combinations(sites,3)) if m>>i&1)
def graph(edges,v):return {x^(1<<v) for x in edges if x>>v&1}
def vertices(edges):return sorted({i for e in edges for i in range(e.bit_length()) if e>>i&1})
def action(e,mp):return un(mp[i] for i in vertices((e,)))
def shape_edges(label):return tuple(sorted(un(t) for t in shape[label]))
SOURCE_MODEL=[('9','9'),('10','8a'),('10','8b'),('10','q')]
TARGET_MODEL=None
MIN_CODEG=2
BASE=36
PAIR_ORDER=None
def roles_read(filename="roles.txt",model=SOURCE_MODEL):
    roles=[]
    for row in (H/filename).read_text().splitlines():
        i,kind,near,v,far,k=row.split();assert int(i)==len(roles);roles.append((int(kind),near,int(v),far,int(k)))
    for source in range(len(model)):
        classes=[]
        models=model[source]
        for side in set(models):
            ff=shape_edges(side);au=orbit(ff)[1]
            for i in vertices(ff):
                classes.append((side,min(pi[i] for pi in au)))
        rr={(a,min(pi[v] for pi in orbit(shape_edges(a))[1])) for s,a,v,f,k in roles if s==source}
        assert set(classes)==rr and len(rr)==sum(s==source for s,a,v,f,k in roles)
    return roles
def domain(left,right):
    _,kind,root,far,k=left
    edges=shape_edges(kind);others=vertices(edges);old=graph(edges,root)
    w=vertices(old);free=[i for i in others if i not in w and i!=root]
    map1={x:i for i,x in enumerate(w+free)}
    first=sorted([action(e,map1) for e in edges if not(e>>root&1)]+[e<<(len(w)+len(free)) for e in shape_edges(far)])
    shared={action(e,map1) for e in old}
    _,sk,r,sf,kk=right;ef=shape_edges(sk);g=graph(ef,r);ww=vertices(g)
    if k!=kk or k<MIN_CODEG or len(ww)!=len(w):return None
    sh=[i for i in vertices(ef) if i!=r]
    patterns=set()
    nx=len(sh);tri={un(t):i for i,t in enumerate(combinations(range(nx),3))}
    for perm in permutations(range(nx)):
        pi=dict(zip(sh,perm))
        if {action(e,pi) for e in g}==shared:
            patterns.add(sum(1<<tri[action(e,pi)] for e in ef if not e>>r&1))
    if not patterns:return None
    near_group={tuple(free.index(g[x]) for x in free) for g in orbit(edges)[1] if g[root]==root and all(g[x]==x for x in w)}
    fg=orbit(shape_edges(far))[1]
    return len(w),len(free),len(vertices(shape_edges(far))),near_group,fg,sorted(shared),first,sorted(patterns),len(sh)-len(w),len(vertices(shape_edges(sf)))
@lru_cache(maxsize=100000)
def allowed(n,first,b):
    traces,allmask,_=by_n(n)
    for a in first:allmask&=~(condition(n,a&b,True)&condition(n,a^b,False))
    return allmask
def maskbits(m):
    while m:
        u=m&-m;m-=u;yield u.bit_length()-1
def verify_prices(R,T,ub,obj,goal,degree=18,disjoint_witness=False):
    assert len(T)==len(ub) and obj['goal']==goal
    den=obj['den'];total=0;sums=[0]*len(T)
    adj=[sum(1<<j for j,v in enumerate(R) if i!=j and (v&u)) for i,u in enumerate(R)]
    @cache
    def clique(m):
        if not m:return 0
        v=(m&-m).bit_length()-1;left=m^(1<<v)
        # R is partitioned into two cliques; the usual deletion recurrence is enough after memoization.
        return max(clique(left),1+clique(left&adj[v]))
    for indices,price in obj['prices']:
        assert price>=0 and len(indices)==len(set(indices)) and all(0<=j<len(T) for j in indices)
        ts=[T[j] for j in indices];rhs=sum(ub[j] for j in indices)
        for j in indices:sums[j]+=price
        common=ts[0]
        for t in ts:common&=t
        for k in range(1,min(3,common.bit_count())+1):
            for sites in combinations(maskbits(common),k):
                u=un(sites);rhs=min(rhs,{1:degree,2:6,3:2}[k]-sum(r&u==u for r in R))
        for r in R:
            if all(not r&t for t in ts):rhs=min(rhs,20-sum(not r&e for e in R))
        if all(t&s or (disjoint_witness and any(not(r&t) and not(r&s) for r in R)) for t,s in combinations(ts,2)):
            potential=un(i for i,r in enumerate(R) if all(r&t for t in ts))
            rhs=min(rhs,20-clique(potential))
        total+=rhs*price
    assert all(x>=den for x in sums) and total<=obj['cost']<goal*den
def read_prices(folder,count):
    return [json.loads(s) for s in (folder/'tight.jsonl').read_text().splitlines()]
def verify():
    roles=roles_read(model=SOURCE_MODEL);tasks={x.split()[0]:x.split()[1:] for x in (H/'tasks.txt').read_text().splitlines()}
    cnt=Counter()
    target=roles_read("target_roles.txt",TARGET_MODEL) if TARGET_MODEL else roles
    pairs=[(a,b) for a in range(len(roles)) for b in range(len(target)) if TARGET_MODEL or b>=a]
    if PAIR_ORDER:pairs.sort(key=lambda ab:PAIR_ORDER(roles[ab[0]],ab,tasks))
    for a,b in pairs:
        left,right=roles[a],target[b]
        name=f'{a}_{b}'
        d=domain(left,right)
        if d is None:assert name not in tasks;continue
        assert name in tasks
        D=H/name;g,r,s,pg,fg,shared,first,patterns,wanted_n,wanted_f=d
        assert sorted(fileints(D/'shared'))==shared and sorted(fileints(D/'fixed'))==first and sorted(fileints(D/'near'))==patterns
        first=tuple(first)
        known={tuple(map(int,v.split()[1:4])):int(v.split()[4]) for v in (D/'results.log').read_text().splitlines() if v.startswith('open ')}
        receipts={tuple(o['case']):o for o in read_prices(D,len(known))} if known else {}
        assert set(known)==set(receipts)
        keyset=set();weight=Counter();reopened=0
        for bid,line in enumerate((D/'boards').read_text().splitlines()):
            n,*labs=map(int,line.split());aa,bb=labs[:g+wanted_n],labs[g+wanted_n:]
            assert aa[:g]==list(range(g)) and len(bb)==wanted_f and len(labs)==len(set(labs)) and set(range(g+r+s))|set(labs)==set(range(n))
            colors=tuple(int(x in aa)+2*int(x in bb) for x in range(g,g+r+s))
            v1,v2=colors[:r],colors[r:]
            o1={tuple(v1[i] for i in h) for h in pg};o2={tuple(v2[i] for i in h) for h in fg}
            key=(min(o1),min(o2));assert key not in keyset;keyset.add(key)
            weight[colors.count(1),colors.count(2)]+=len(o1)*len(o2)
            TT,whole,_=by_n(n)
            nopts=[faces(i,aa) for i in patterns];fopts=[faces(i,bb) for i in fileints(H.parent/f'orient_{right[3]}.txt')]
            def survive(rows):
                S=whole
                for edge in rows:S&=allowed(n,first,edge)
                return S
            nf=[survive(o) for o in nopts];ff=[survive(o) for o in fopts]
            for j,oo in enumerate(nopts):
                for l,fff in enumerate(fopts):
                    mask=nf[j]&ff[l];assert not mask&1
                    G=[TT[t] for t in maskbits(mask)]
                    packed=first+tuple(shared)+oo+fff
                    def cap(t,sg):
                        k=t.bit_count()
                        return 1 if k==4 else max(0,{1:sg,2:6,3:2}[k]-sum(r&t==t for r in packed))
                    u=BASE-len(shared)+sum(cap(t,20) for t in G);case=bid,j,l
                    if u<55:assert case not in known;continue
                    assert known[case]==u;reopened+=1;obj=receipts[case]
                    if 'prices' not in obj:cnt['remaining']+=1;continue
                    R=[e|(1<<25) for e in first]+[e|(3<<25) for e in shared]+[e|(1<<26) for e in oo+fff]
                    T=sorted(t for t in G if cap(t,18)>0);ub=[cap(t,18) for t in T]
                    verify_prices(R,T,ub,obj,55-len(R));cnt['certificates']+=1
        assert weight=={(u,v):comb(r+s,u)*comb(r+s-u,v) for u in range(wanted_n+1) for v in range(wanted_f+1) if u+v<=r+s}
        assert len(known)==reopened;cnt['role_pairs']+=1;cnt['boards']+=len(keyset)
        print(name,len(known),'verified',dict(cnt),flush=True)
    assert cnt['role_pairs']==len(tasks)
if __name__=='__main__':verify()
