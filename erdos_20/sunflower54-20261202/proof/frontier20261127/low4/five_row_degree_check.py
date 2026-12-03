"""Literal five incident rows with ambient degrees shared at identical physical points."""
from pathlib import Path
from itertools import permutations
from collections import Counter
import struct
here=Path(__file__).resolve().parent;old=here.parents[1]/'frontier20261120_push/next'
tokens=[tuple(map(int,l.split())) for l in (old/'tokens.txt').open()];ids={r:i for i,r in enumerate(tokens)}
degree=[r[0] for r in tokens];trip=[sum(j//4 for j in r[1:]) for r in tokens]
single=[r[0]-1-trip[i]-sum(j%4 for j in r[1:]) for i,r in enumerate(tokens)]
weight=[3*(v+u)-r for v,u,r in zip(degree,single,trip)]
rules=[tuple(map(int,l.split()[:4])) for l in (here.parent/'structure/opposite_pair_cases.txt').open()]
raw=(here.parent/'support26/all56_cap18.bin').read_bytes();stored={}
for q in struct.iter_unpack('<4H',raw):
    ds=[degree[t] for t in q]
    if 5 not in ds or max(ds)>16 or ds.count(16)>1 or min(ds)<5:continue
    u=sorted((single[t] for t in q),reverse=True)
    g=57-sum(weight[t] for t in q)//6
    if sum(u[:3])+2*g>62 or sum(u[:2])>16 or u[0]>=9 and u[1]>=8:continue
    if sum(sorted(ds)[:2])<18:continue
    if any(g==h and u[0]>=a and u[1]>=b and u[2]>=c for a,b,c,h in rules):continue
    low=ds.index(5);t=q[low];other=q[:low]+q[low+1:];stored.setdefault(t,set()).update(permutations(other))
shapes=[list(map(int,l.split()))[1:] for l in (old/'all_links.txt').open() if l.startswith('5 ')]
print('ordinary point inequality and finished cell exclusions',len(shapes),'unlabeled physical five-stars')
for m in (15,16):
    rows_pass=[];coherent=[]
    for idx,K in enumerate(shapes):
        tables=[]
        for e in K:
            v=[1<<j for j in range(e.bit_length()) if e>>j&1]
            hits=Counter(e&f for f in K if e!=f)
            tags=[4*hits[e^b]+hits[b] for b in v]
            root=ids[5,*sorted(tags)]
            choices=set()
            for a in stored.get(root,()):
                if max(degree[t] for t in a)>m:continue
                total=(trip[root]+sum(trip[t] for t in a))//3
                if all(total-trip[t]==tag//4 and 4*(total-trip[root])+tag%4 in tokens[t][1:]
                       for tag,t in zip(tags,a)):
                    choices.add(tuple(zip(v,(degree[t] for t in a))))
            tables.append(choices)
        if not all(tables):continue
        rows_pass.append(idx)
        partial={()}
        for choices in sorted(tables,key=len):
            nxt=set()
            for acc in partial:
                slots=dict(acc)
                for option in choices:
                    if any(v in slots and slots[v]!=D for v,D in option):continue
                    new=slots|dict(option)
                    if sum(D==16 for D in new.values())<2:nxt.add(tuple(sorted(new.items())))
            partial=nxt
        if partial:coherent.append((idx,len(partial)))
    print('maximum',m,'all five row choices',rows_pass,'globally compatible neighbor degrees',coherent,flush=True)
# Only shapes 14 and 75 survive even the row-local test in the larger sector.
# Reconstruct the complete donor role for each of their neighbors, using raw
# source masks and no incidence-domain pruning from the primary checker.
from functools import cache
needed={i for tables in stored.values() for row in tables for i in row}
donors=set()
for line in (old/'all_links.txt').open():
    D,*F=map(int,line.split())
    if D<13 or D>16:continue
    profiles=[]
    for e in F:
        marks={}
        for y in range(e.bit_length()):
            b=1<<y
            if b&e:marks[b]=sum(int((e&f)==b)+4*int((e&f)==(e^b)) for f in F if f!=e)
        token=ids[D,*sorted(marks.values())]
        profiles.append((token,marks))
    labels=set().union(*(set(m) for _,m in profiles))
    for b in labels:
        es=[e for e in F if e&b]
        if len(es)>2 or (len(es)==2 and es[0]&es[1]!=b):continue
        ports=tuple(sorted((t,m[b]) for t,m in profiles if b in m))
        if all(t in needed for t,j in ports):donors.add((D,ports))
for m in (15,16):
    for key in (14,75):
        K=shapes[key];multiplicity=Counter(1<<j for e in K for j in range(e.bit_length()) if e>>j&1)
        options=[]
        for e in K:
            pts=[1<<j for j in range(e.bit_length()) if e>>j&1]
            tags=[sum(int((e&f)==v)+4*int((e&f)==(e^v)) for f in K if f!=e) for v in pts]
            x=ids[5,*sorted(tags)];allowed=set()
            for ts in stored.get(x,()):
                total=(trip[x]+sum(trip[t] for t in ts))//3
                item=[]
                for v,j,t in zip(pts,tags,ts):
                    c=4*(total-trip[x])+j%4
                    if degree[t]>m or total-trip[t]!=j//4 or c not in tokens[t][1:]:break
                    if multiplicity[v]==1 and (degree[t],((t,c),)) not in donors:break
                    item.append((v,degree[t],t,c))
                else:allowed.add(tuple(item))
            options.append(allowed)
        found=0;nodes=0
        def visit(i,tab):
            global found,nodes
            nodes+=1
            if i==len(options):found+=1;return
            for choice in options[i]:
                nxt=tab.copy()
                for v,D,t,c in choice:
                    if v in nxt:
                        other,terms=nxt[v]
                        if other!=D or (D,tuple(sorted((*terms,(t,c))))) not in donors:break
                    terms=nxt[v][1] if v in nxt else ()
                    nxt[v]=(D,(*terms,(t,c)))
                else:
                    if sum(D==16 for D,_ in nxt.values())<=1:visit(i+1,nxt)
        options.sort(key=len);visit(0,{})
        print('maximum',m,'five points of incidence at root',key,'row capacities',list(map(len,options)),
              'visited',nodes,'compatible physical donor assignments',found,flush=True)
        assert found==0
