"""Prove a covering set of second stars by contradiction using incident-row marginals."""
from collections import defaultdict
import json
import sys
from row_consistency import here,load_root,trial


def table(i):
    orbit=None;costs={}
    for line in (here/'donor_costs.txt').open():
        a,b,*sp=line.split()
        if int(a)!=i:continue
        if b=='orbit':orbit=list(map(int,sp));continue
        d,w,c=sp;costs[int(b),int(d),int(w)]=float(c)
    assert orbit and costs
    data=load_root(i)
    if len(data)!=3:return (list(range(17)),{},'root eliminated')
    sites,rows,edgecols=data
    keep=set()
    for j in range(len(orbit)):
        for d,w in set(tuple(t) for t in sites[j][:,:2].tolist()):
            if d>=11:
                k=(orbit[j],d,w)
                assert k in costs,(i,j,k)
                keep.add(k)
    return orbit,{k:costs[k] for k in keep},'ready'


def predicate(i,orbit,s,high=False):
    ban=defaultdict(list)
    for j,d,w in s:ban[j].append(d*2048+w)
    masks=[ban[orbit[j]] if j<len(orbit) else [] for j in range(17)]
    return trial(i,15,ban=masks,force_high=high)


def cover(i,high=False):
    orbit,costs,ok=table(i)
    if high:
        from row_consistency import all_roots
        l=all_roots()[i]
        costs={k:v for k,v in costs.items() if k[1]>=12 and sum((x>>k[0])&1 for x in l)>=3}
    ordered=sorted(costs,key=lambda x:(costs[x],x));ct=len(ordered)
    if not ct:
        print(i,ok,flush=True);return
    def dead(sub):
        r=predicate(i,orbit,sub,high)
        return r[1]==0,r
    lo=0;hi=ct
    found,ev=dead(ordered)
    if not found:
        print(i,'insufficient even at full cover',ev,flush=True);return
    while lo+1<hi:
        mid=(lo+hi)//2;ans,ev=dead(ordered[:mid])
        if ans:hi=mid
        else:lo=mid
    keep=set(ordered[:hi]);print('cover',i,'threshold',hi,'of',ct,'cost',sum(costs[k] for k in keep),flush=True)
    # Drop expensive consecutive blocks if this preserves coverage. A failed
    # attempt only worsens run time and never changes the certificate.
    for scale in (8,32):
        chunk=max(1,hi//scale)
        for end in range(hi,0,-chunk):
            tags=keep.intersection(ordered[max(0,end-chunk):end])
            if tags and dead(keep-tags)[0]:keep.difference_update(tags)
    groups=defaultdict(set)
    for k in keep:groups[k[:2]].add(k)
    for g in sorted(groups.values(),key=lambda x:-sum(costs[k] for k in x)):
        if g and dead(keep-g)[0]:keep.difference_update(g)
    isdead,ev=dead(keep);assert isdead
    prefix='high_donors' if high else 'donors'
    with (here/f'{prefix}_{i}.txt').open('w') as f:
        for t in sorted(keep):print(*t,file=f)
    print('certified',i,'groups',len(keep),'cost',sum(costs[k] for k in keep),ev,flush=True)
    load_root.cache_clear()


def verify(i,high=False):
    orbit,costs,_=table(i)
    prefix='high_donors' if high else 'donors'
    tags={tuple(map(int,l.split())) for l in (here/f'{prefix}_{i}.txt').read_text().splitlines()}
    assert tags.issubset(costs)
    r=predicate(i,orbit,tags,high)
    print(i,len(tags),r)
    assert r[1]==0
    load_root.cache_clear()


if __name__=='__main__':
    action=verify if sys.argv[1]=='verify' else cover
    for x in sys.argv[2:]:action(int(x))
