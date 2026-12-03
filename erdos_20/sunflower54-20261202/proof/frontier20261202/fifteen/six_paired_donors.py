"""Build rooted neighboring degree-fifteen template pairs compulsory around a six-site."""
from collections import defaultdict, Counter
from functools import cache
from itertools import permutations,product,combinations
import json
from pathlib import Path
from six_reciprocal_roles import shapes,rs,here

six=shapes[6][231]
half=six[:3]
def vertices(w):
    return [i for i in range(w.bit_length())if w>>i&1]
roles=defaultdict(list)
for index,K in enumerate(shapes[15]):
    marks=list(rs.marked(K))
    for j in range(max(K).bit_length()):
        port=tuple(sorted((t,m[1<<j])for t,m in marks if 1<<j in m))
        if len(port)==2:
            roles[port].append((index,j))

@cache
def common(K,z,x,third):
    # Pair-graph invariant with the x--third edge distinguished. Distinguish
    # x, but permit unlabeled permutations on all other vertices of each component.
    g=[r^(1<<z)for r in K if r>>z&1];labels=set(v for e in g for v in vertices(e))
    groups=[]
    while labels:
        comp={next(iter(labels))}
        while True:
            larger=set.union(comp,*(set(vertices(e)) for e in g if any(e>>j&1 for j in comp)))
            if larger==comp:break
            comp=larger
        labels-=comp
        edges=[e for e in g if e&(1<<min(comp)) or any(e>>j&1 for j in comp)]
        order=sorted(comp);marked=[t for t in (x,third) if t in comp]
        free=[t for t in order if t not in marked]
        words=[]
        for rest in permutations(free):
            o=tuple(marked)+rest;words.append(tuple(sorted(sum(1<<i for i,t in enumerate(o)if e>>t&1)for e in edges)))
        groups.append((int(x in comp),int(third in comp),min(words)))
    return tuple(sorted(groups))

@cache
def pairs_at(y,z,w,ports):
    result=defaultdict(set)
    targ=[r^(1<<y)for r in half if r>>y&1]
    for typ,x in roles[ports]:
        K=shapes[15][typ]
        actual=[r^(1<<x)for r in K if r>>x&1]
        if actual[0]&actual[1]:continue
        for permutation in permutations(actual):
            for swaps in product((0,1),repeat=2):
                coord={}
                for e,r,s in zip(targ,permutation,swaps):
                    a=vertices(e);b=vertices(r);coord[a[0]]=b[s];coord[a[1]]=b[1-s]
                outcome=common(K,coord[z],x,coord[w])
                result[outcome].add((typ,coord[z]))
    return result

states=json.loads((here/'six_port_states.json').read_text())
kept=set();counts=Counter();manifest=[]
for i,state in enumerate(states):
    options=[]
    for off in (0,6):
        halfstate={v.bit_length()-1-off:(d,tuple(map(tuple,p)))for v,d,p in state if off<=v.bit_length()-1<off+6}
        for y,z in combinations((2,4,5),2):
            dy,py=halfstate[y];dz,pz=halfstate[z]
            if (dy,dz)!=(15,15):continue
            w=next(i for r in half if r>>y&1 and r>>z&1 for i in vertices(r) if i not in (y,z))
            a,b=pairs_at(y,z,w,py),pairs_at(z,y,w,pz)
            keys=set()
            for k in a.keys()&b.keys():
                for t,lab in a[k]:
                    for u,l2 in b[k]:keys.add(tuple(sorted(((t,lab),(u,l2)))))
            options.append((len(keys-kept),len(keys),off,y,z,keys))
    assert options
    _,_,off,y,z,keys=min(options,key=lambda c:c[:5])
    kept|=keys;counts[len(keys)]+=1;manifest.append([i,off,y,z,sorted(keys)])
types=sorted({tuple(sorted((ta,tb))) for ((ta,pa),(tb,pb)) in kept})
print('states',len(states),'marked pair bins',len(kept),'ordinary template pairs',len(types),'color cover sizes',counts)
print('pairs',types)
(here/'six_pair_cover.json').write_text(json.dumps(manifest)+'\n')
(here/'six_pair_roles.txt').write_text(''.join(f'{t} {q} {u} {p}\n' for ((t,q),(u,p))in sorted(kept)))
