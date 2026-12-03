"""Affine integer inequalities for complete external-point links, allowing unused support positions."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from math import gcd
from pathlib import Path
import sys,json
from local_geometry import admissible,TOP,H

def eight(F):
    edges=[sum(1<<j for j,t in enumerate(F) if i!=j and t&r) for i,r in enumerate(F)]
    def search(m,k):
        if k==0:return True
        while m.bit_count()>=k:
            v=m&-m;m-=v
            if search(m&edges[v.bit_length()-1],k-1):return True
        return False
    return search((1<<len(F))-1,8)
def vectors(data,N,limit=62,min_ext=0):
    found={(0,0,0,0)}
    for s in data.splitlines():
        d,*F=map(int,s.split());assert d==len(F)
        if d<min_ext:continue
        if limit==60 and N==56 and d<9:continue
        if d>14 or (d>=8 and eight(F)) or not admissible(F,-1,N,limit):continue
        z=Counter((u&v).bit_count() for u,v in combinations(F,2))
        found.add((2*z[0],2*z[1],2*z[2],d))
    return sorted(found)
def det(mat):
    if not mat:return 1
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in mat[1:]]) for i,x in enumerate(mat[0]))
def facets(data,N,check=True,positive=False,limit=62,min_ext=0):
    V=vectors(data,N,limit,min_ext)
    if positive:V.remove((0,0,0,0))
    path=H/(f'outer_hull_{N}'+('_positive' if positive else '')+('_h60' if limit==60 else '_h61' if limit==61 else '')+(f'_ext{min_ext}' if min_ext else '')+'.json')
    if check:
        o=json.loads(path.read_text());assert o['vectors']==len(V);faces=o['facets']
    else:
        from scipy.spatial import ConvexHull
        hull=ConvexHull(V);faces=set()
        for simplex in hull.simplices:
            w=[(*V[i],1) for i in simplex]
            normal=tuple((-1)**j*det([r[:j]+r[j+1:] for r in w]) for j in range(5));g=gcd(*normal)
            if not g:continue
            a=tuple(i//g for i in normal);vals=[sum(x*y for x,y in zip(v,a))+a[-1] for v in V]
            if max(vals)>0:
                assert min(vals)>=0;a=tuple(-i for i in a)
            faces.add(a)
        faces=sorted(faces);path.write_text(json.dumps(dict(vectors=len(V),facets=faces),separators=(',',':'))+'\n')
    for a in faces:assert max(sum(x*y for x,y in zip(v,a))+a[-1] for v in V)<=0
    return [(a[:4],-a[4]) for a in faces]
if __name__=='__main__':
    data=(TOP/'complete_through15.txt').read_text();N=int(sys.argv[1]);c=facets(data,N,'--check' in sys.argv,'--positive' in sys.argv,60 if '--c60' in sys.argv else 61 if '--c61' in sys.argv else 62,10 if '--ext10' in sys.argv else 8 if '--min8at55' in sys.argv else 0)
    print('order',N,'integer faces',len(c),'allowance per anonymous site',dict(Counter(v for a,v in c)))
