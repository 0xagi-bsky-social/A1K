"""Glue the two compulsory opposite high stars at a five-row joint fiber."""
from collections import Counter,defaultdict
from itertools import permutations,product,combinations
from pathlib import Path
from eight_local import sf,expansion
P=Path(__file__).resolve().parent;R=15;S=51;FRAME=63
def fresh(rows):
    used=0
    for r in rows:used|=r&~FRAME
    return [1<<j for j in range(used.bit_length()) if used>>j&1]
def signature(x,rows):
    return tuple(sorted(r&FRAME for r in rows if r&x))
def remap(rows,mp):
    return tuple(sorted((r&FRAME)|sum(b for a,b in mp.items() if r&a) for r in rows))
def normalize(rows):
    groups=defaultdict(list)
    for x in fresh(rows):groups[signature(x,rows)].append(x)
    labels=[];sources=[];j=6
    for pat,group in sorted(groups.items()):
        dest=[1<<k for k in range(j,j+len(group))];j+=len(group);labels.append(dest);sources.append(group)
    return min(remap(rows,{i:v for src,dst in zip(sources,choice) for i,v in zip(src,dst)}) for choice in product(*(permutations(v) for v in labels)))
def align(f,g,first,second):
    shared=tuple(t for t in f if t&second);other=tuple(t for t in g if t&first)
    if len(shared)!=5 or len(other)!=5:return
    ax,bx=fresh(shared),fresh(other)
    if len(ax)!=len(bx):return
    aa,bb=fresh(f),fresh(g);nextlabel=1<<max(t.bit_length() for t in f)
    dest=defaultdict(list);src=defaultdict(list)
    for x in ax:dest[signature(x,shared)].append(x)
    for x in bx:src[signature(x,other)].append(x)
    if set(src)!=set(dest) or any(len(src[k])!=len(d) for k,d in dest.items()):return
    keys=sorted(src);free=[x for x in bb if x not in bx];targets=[x for x in aa if x not in ax]
    def extend(i,mp,opt,z):
        if i==len(free):yield remap(g,mp);return
        t=free[i];mp[t]=z;yield from extend(i+1,mp,opt,z<<1)
        for x in opt:
            mp[t]=x;yield from extend(i+1,mp,[y for y in opt if y!=x],z)
        del mp[t]
    for perm in product(*(permutations(dest[k]) for k in keys)):
        mp={x:y for k,choices in zip(keys,perm) for x,y in zip(src[k],choices)}
        if remap(other,mp)!=shared:continue
        yield from extend(0,mp,targets,nextlabel)
def run():
    options=defaultdict(set)
    for l in (P/'lowtwo_eight_stars.txt').open():
        s,*f=map(int,l.split())
        if s in (2,4):options[s].add(normalize(tuple(f)))
    print('fixed-label star representatives',[(s,len(fp)) for s,fp in options.items()],flush=True)
    stats=Counter();done=set();kept=[]
    for F,G in product(sorted(options[2]),sorted(options[4])):
        for g in align(F,G,4,16):
            stats['placements']+=1
            if (F,g) in done:continue
            done.add((F,g));stats['distinct']+=1;rows=tuple(sorted(set(F+g+(R,S))))
            if any(sf(a,b,c) for a,b,c in combinations(rows,3)):continue
            stats['no_sunflower']+=1
            found, nodes=expansion(rows)
            stats['transversal_nodes']+=nodes
            if found==8:kept.append(rows)
    print('pair calculation',dict(stats),'compatible eight-row packs',len(kept),flush=True)
    with (P/'lowtwo_eight_pair_survivors.txt').open('w') as out:
        for rr in kept:print(*rr,file=out)
if __name__=='__main__':run()
