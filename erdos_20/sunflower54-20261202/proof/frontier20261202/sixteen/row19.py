"""Equate the three views of each complete row in the sixteen-link."""
from pathlib import Path
from functools import cache
import sys
import numpy as np
from coverage import ord17,base,here


@cache
def words():
    items=np.loadtxt(ord17/'anchor_pair19.txt',dtype='int16')
    items=items[items[:,3]<=19]
    assert np.all(items[:,3:].sum(axis=1)==39)
    tags=64*items[:,0]+8*items[:,1]+items[:,2]
    return {int(k):items[tags==k,3:].astype('int64') for k in np.unique(tags)}


@cache
def all_roots():
    return [tuple(map(int,l.split()[1:])) for l in (base/'all_links.txt').open() if l.startswith('16 ')]


def weight(link,e):
    return 3*len(link)+sum(3 if not (f&e) else -1 if (f&e).bit_count()==2 else 0 for f in link)


@cache
def load_root(root):
    link=all_roots()[root]
    sites=[];edges=[];edgecols=[[] for e in link]
    with (here/f'projections_{root}.txt').open() as f:
        for v in range(17):
            j,n,*orientations,count=map(int,next(f).split());assert j==v and len(orientations)==3*n
            arr=np.loadtxt(f,dtype='int64',max_rows=count,ndmin=2) if count else np.empty((0,2+3*n),dtype='int64')
            assert len(arr)==count and arr.shape[1]==2+3*n
            if not len(arr):return (0,0,0,'empty initial group')
            sites.append(arr)
            for ix in range(n):
                e,x,y=orientations[3*ix:3*ix+3]
                assert (1<<v | 1<<x | 1<<y)==link[e]
                edgecols[e].append((v,x,y,4+3*ix))
        assert not f.read()
    rows=[]
    for e,coords in enumerate(edgecols):
        assert len(coords)==3
        vs=sorted(t[0] for t in coords);r=link[e]
        tag=0
        for v in vs:
            d=sum(((f&r)==(1<<v))+4*((f&r)==(r^(1<<v))) for f in link if f!=r)
            tag=8*tag+d
        src=words().get(tag)
        if src is None:return (0,0,0,'row unavailable')
        code=[]
        for v,x,y,_ in coords:
            a,b,c=(1<<vs.index(k) for k in (v,x,y))
            parts=[a,a|b,a|c,a|b|c]
            code.append(src[:,parts]@np.array([32**3,32**2,32,1],dtype='int64'))
        rows.append(np.unique(np.stack(code,axis=1),axis=0))
    return sites,rows,edgecols


def trial(root,cap,return_domains=False,restricted_min_co=1,ban=None,force_high=False,profiles=None):
    data=load_root(root)
    if len(data)!=3:return data
    original_sites,original_rows,edgecols=data
    link=all_roots()[root];sites=[];rows=original_rows.copy()
    for i,group in enumerate(original_sites):
        group=group.copy() if profiles is None else group[profiles[i]]
        if (group.shape[1]-2)//3>=restricted_min_co:group=group[group[:,0]<=cap]
        if ban is not None and len(group):
            filtered=ban[i]
            if len(filtered):group=group[~np.isin(2048*group[:,0]+group[:,1],filtered)]
        if not len(group):return (0,0,0,'empty initial group')
        sites.append(group)
    rounds=0;score=sum(weight(link,e) for e in link)
    def grade_bounds():
        # Maximize the total point weight using the actual point degree sum.
        parts=[]
        for group in sites:
            parts.append({int(d):int(group[group[:,0]==d,1].max()) for d in np.unique(group[:,0])})
        if force_high:
            # A prior integer certificate requires a degree >=12 neighbor
            # in at least three root rows. Remember whether one has appeared.
            def step(A,B):
                C={}
                for (a,f),w in A.items():
                    for (b,g),z in B.items():
                        if a+b<=204:
                            k=(a+b,max(f,g));C[k]=max(C.get(k,-10**7),w+z)
                return C
            flags=[(s.shape[1]-2)//3>=(3 if force_high is True else force_high) for s in sites]
            options=[{(d,int(f and d>=12)):w for d,w in g.items()} for f,g in zip(flags,parts)]
            left=[{(0,0):0}];right=[{(0,0):0}]
            for g in options:left.append(step(left[-1],g))
            for g in reversed(options):right.append(step(right[-1],g))
            upper=score+left[-1].get((204,1),-10**7)
            if upper<12216:return upper
            for j,g in enumerate(parts):
                rest=step(left[j],right[16-j]);lookup=np.full(16,10**7,dtype='int64')
                for d in g:
                    z=rest.get((204-d,1),-10**7)
                    if flags[j] and d>=12:z=max(z,rest.get((204-d,0),-10**7))
                    lookup[d]=12216-score-z
                sites[j]=sites[j][sites[j][:,1]>=lookup[sites[j][:,0]]]
            return upper
        def combine(A,B):
            C={}
            for a,w in A.items():
                for b,z in B.items():
                    k=a+b
                    if k<=204:C[k]=max(C.get(k,-10**7),w+z)
            return C
        right=[{0:0}];left=[{0:0}]
        for p in parts:left.append(combine(left[-1],p))
        for p in reversed(parts):right.append(combine(right[-1],p))
        upper=score+left[-1].get(204,-10**7)
        if upper<12216:return upper
        for i in range(17):
            others=combine(left[i],right[16-i])
            lookup=np.full(16,10**7,dtype='int64')
            for d in parts[i]:lookup[d]=12216-score-others.get(204-d,-10**7)
            sites[i]=sites[i][sites[i][:,1]>=lookup[sites[i][:,0]]]
        return upper
    while True:
        before=sum(map(len,sites))+sum(map(len,rows));rounds+=1
        for e,mapping in enumerate(edgecols):
            r=rows[e]
            for j,(v,x,y,col) in enumerate(mapping):
                r=r[np.isin(r[:,j],np.unique(sites[v][:,col]))]
            if not len(r):return (rounds,0,0,'row failed')
            rows[e]=r
            for j,(v,x,y,col) in enumerate(mapping):
                sites[v]=sites[v][np.isin(sites[v][:,col],np.unique(r[:,j]))]
                if not len(sites[v]):return (rounds,0,0,'point failed')
        max_w=grade_bounds()
        if max_w<12216:return (rounds,0,0,f'weight {max_w}')
        after=sum(map(len,sites))+sum(map(len,rows))
        if before==after:break
    if return_domains:return sites,rows,edgecols
    return rounds,sum(map(len,sites)),sum(map(len,rows)),max_w


if __name__=='__main__':
    cap=int(sys.argv[1])
    for i in map(int,sys.argv[2:]):
        print(i,cap,*trial(i,cap),flush=True)
