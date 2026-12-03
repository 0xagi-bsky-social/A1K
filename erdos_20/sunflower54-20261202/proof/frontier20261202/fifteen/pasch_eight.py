"""Enumerate the rare four-row Pasch component containing no pair of degree >=14 on a row."""
from pathlib import Path
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,permutations
import json,sys
import numpy as np
from six_reciprocal_roles import rs,here,shapes,weight

V=int(sys.argv[1]);K=shapes[8][6940];component=K[:4]
assert not any(a&b for a in component for b in K[4:])
cells=np.fromfile(here.parents[1]/'frontier20261127/triple_moments/cells_55_15_18.bin',dtype='uint8').reshape(-1,16).astype('int32')
D=np.stack([cells[:,[(m>>j)&1==1 for m in range(16)]].sum(1)for j in range(4)],axis=1)
ok=(D.min(1)==8)&((D>=14).sum(1)<=1)
for i,j in combinations(range(4),2):
    b=(1<<i)|(1<<j);co=cells[:,[(m&b)==b for m in range(16)]].sum(1);ok&=D[:,i]+D[:,j]>=np.maximum(19,16+co)
for i in range(4):ok&=(2*cells[:,0]+sum(cells[:,1<<j]for j in range(4)if j!=i))<=60
allowed=defaultdict(set)
for c,d in zip(cells[ok],D[ok]):
    tags=[[int(c[(1<<i)|(1<<j)]+4*c[15^(1<<j)])if i!=j else 0 for j in range(4)]for i in range(4)]
    tt=[rs.tid[int(d[i]),*sorted(tags[i][j] for j in range(4)if j!=i)]for i in range(4)]
    for x in range(4):
        if d[x]!=8:continue
        for pp in permutations(set(range(4))-{x}):
            a=tuple(tags[x][j] for j in pp);b=tuple((tt[j],tags[j][x])for j in pp)
            allowed[a].add(b)
donors=defaultdict(set)
for d in range(11,16):
    for i,L in enumerate(shapes[d]):
        if max(L).bit_length()>=V:continue
        mr=list(rs.marked(L))
        for y in range(max(L).bit_length()):
            b=1<<y;edges=[z^b for z in L if z&b]
            if len(edges)!=2 or edges[0]&edges[1]:continue
            slots=tuple(sorted((t,marks[b])for t,marks in mr if b in marks));donors[slots].add((d,i,y))
finite=set(donors)
part={u for w in finite for u in w}
touched=tuple(sorted({v for e in component for v in rs.coordinates(e)}));assert len(touched)==6
tables=[]
for e,(lo,marks) in zip(K,rs.marked(K)):
    if e not in component:continue
    vs=tuple(marks);cs=[tuple(zip(vs,pat))for pat in allowed[tuple(marks[v]for v in vs)] if all(z in part for z in pat)];tables.append(cs)
print('local option counts',list(map(len,tables)),flush=True)
states=[{}]
for opts in sorted(tables,key=len):
    nexts={}
    for s in states:
        for pat in opts:
            new=s.copy()
            for v,a in pat:
                prev=s.get(v,());word=tuple(sorted((*prev,a)))
                if len(word)==2 and word not in finite:break
                new[v]=word
            else:nexts[tuple(sorted(new.items()))]=new
    states=list(nexts.values())
    print('partial',len(states),flush=True)
print('complete half port words',len(states),flush=True)
profiles=Counter()
with (here/f'pasch_eight_{V}.jsonl').open('w')as f:
    for s in states:
        ds=tuple(sorted(rs.D[p[0][0]]for p in s.values()));profiles[ds]+=1
        f.write(json.dumps(sorted(s.items()),separators=(',',':'))+'\n')
print('neighbor grade inventories',profiles,flush=True)
