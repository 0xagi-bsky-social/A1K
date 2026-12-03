"""Cover seven-site assignments by pairs of physical maximum-degree neighbours."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,permutations,product
from pathlib import Path
import sys,json
from six_reciprocal_roles import here,shapes,rs

def vertices(m):
    return tuple(i for i in range(m.bit_length())if m>>i&1)
def graph(K,j):
    return tuple(e^(1<<j)for e in K if e>>j&1)
roles=defaultdict(list)
for i,K in enumerate(shapes[15]):
    raw=list(rs.marked(K))
    for j in range(max(K).bit_length()):
        b=1<<j
        ports=tuple(sorted((t,m[b])for t,m in raw if b in m))
        roles[ports].append((i,j))

@cache
def isom(A,B):
    GA={};GB={}
    for G,P in ((GA,A),(GB,B)):
        for e in P:
            u,v=vertices(e);G.setdefault(u,set()).add(v);G.setdefault(v,set()).add(u)
    if sorted(map(len,GA.values()))!=sorted(map(len,GB.values())):return ()
    labels=sorted(GA,key=lambda x:-len(GA[x]));ans=[]
    def go(ix,mapping,used):
        if ix==len(labels):
            ans.append(tuple(sorted(mapping.items())));return
        y=labels[ix]
        for v in GB:
            if v in used or len(GB[v])!=len(GA[y]):continue
            if any((p in GA[y])!=(q in GB[v])for p,q in mapping.items()):continue
            mapping[y]=v;go(ix+1,mapping,used|{v});del mapping[y]
    go(0,{},set());return tuple(ans)

@cache
def canonical(edges,marked):
    labels=set(v for e in edges for v in vertices(e));comps=[]
    while labels:
        comp={next(iter(labels))}
        while True:
            bigger=set.union(comp,*(set(vertices(e))for e in edges if any(e>>w&1 for w in comp)))
            if bigger==comp:break
            comp=bigger
        labels-=comp;es=[e for e in edges if any(e>>w&1 for w in comp)]
        named=[(i,z)for i,z in enumerate(marked)if z in comp]
        fixed=[z for _,z in named];spare=comp-set(fixed)
        options=[]
        for tail in permutations(spare):
            o=(*fixed,*tail);options.append(tuple(sorted(sum(1<<j for j,v in enumerate(o)if e>>v&1)for e in es)))
        comps.append((tuple(i for i,_ in named),min(options)))
    return tuple(sorted(comps))

@cache
def at(i,y,z,ports):
    K=shapes[7][i];g=graph(K,y)
    common=sorted({v for e in K if e>>y&1 and e>>z&1 for v in vertices(e) if v not in (y,z)})
    out=defaultdict(set)
    for t,x in roles[ports]:
        L=shapes[15][t]
        for coding in isom(g,graph(L,x)):
            m=dict(coding);u=m[z]
            code=canonical(graph(L,u),(x,*(m[v] for v in common)))
            out[code].add((t,u))
    return out

@cache
def pair(i,y,z,py,pz):
    a=at(i,y,z,py);b=at(i,z,y,pz)
    return frozenset(tuple(sorted((t,u))) for k in a.keys()&b.keys() for t in a[k]for u in b[k])

def read():
    domains={};limits={};bad=0
    for line in (here/'seven_port_states.jsonl').open():
        try:i,s=json.loads(line)
        except json.JSONDecodeError:break
        st={v.bit_length()-1:(d,tuple(map(tuple,w)))for v,d,w in s};candidates=[]
        for y,z in combinations(sorted(st),2):
            if st[y][0]!=15 or st[z][0]!=15 or not any(e>>y&1 and e>>z&1 for e in shapes[7][i]):continue
            py,pz=st[y][1],st[z][1];cost=len(roles[py])*len(roles[pz]);candidates.append((cost,y,z,py,pz))
        if not candidates:bad+=1;continue
        opts=[]
        for _,y,z,py,pz in sorted(candidates)[:6]:
            bins=pair(i,y,z,py,pz);opts.append(bins)
            if not bins:break
        # Record all distinct logical clauses, so duplicate colorings cost storage once.
        k=tuple(sorted(set(opts),key=lambda v:(len(v),sorted(v))))
        domains[k]=domains.get(k,0)+1;limits[i]=limits.get(i,0)+1
    kept=set();profile=Counter()
    for opts,n in sorted(domains.items(),key=lambda p:(len(p[0][0]),-p[1])):
        best=min(opts,key=lambda v:(len(v-kept),len(v),sorted(v)))
        kept|=best;profile[len(best)]+=n
    print('complete colorings with pairs',sum(domains.values()),'without a pair',bad,'distinct clauses',len(domains),'root counts',limits,flush=True)
    types={tuple(sorted((a,b))) for ((a,_),(b,_)) in kept}
    print('selected marked bins',len(kept),'unmarked pairs',len(types),'chosen bin counts',dict(sorted(profile.items())),flush=True)
    (here/'seven_marked_roles.txt').write_text(''.join(f'{a} {u} {b} {v}\n'for ((a,u),(b,v)) in sorted(kept)))
if __name__=='__main__':read()
