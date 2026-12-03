"""Order-56 first census at an ordinary degree-nine neighbor of a seventeen-point."""
from collections import Counter
from functools import cache
from pathlib import Path
from itertools import product
from exterior_next import cat,vertices,union,joint
def budget(F,p,cap,external=None):
    sites=sorted(set(vertices(union(F)))-{p})
    outside=16-len(sites)
    if outside<0:return False
    V={v:min([4]+[h for t,h in zip(F,cap) if t>>v&1]) for v in sites}
    spare=5*outside if external is None else external
    if spare+sum(V.values())<26:return False
    if spare>=26:return True
    sites.sort(key=lambda v:(V[v],-sum(t>>v&1 for t in F)))
    a=[tuple(i for i,t in enumerate(F) if t>>v&1) for v in sites]
    @cache
    def go(i,R,need):
        if need<=0:return True
        if i==len(sites):return False
        bounds=[min([V[sites[j]]]+[R[k] for k in a[j]]) for j in range(i,len(sites))]
        if sum(bounds)<need:return False
        return any(go(i+1,tuple(y-x if k in a[i] else y for k,y in enumerate(R)),need-x) for x in range(bounds[0],-1,-1))
    return go(0,tuple(cap),26-spare)
def run():
    stats=Counter();out=[]
    for F in cat:
        if len(F)!=9:continue
        w={t:sum((t&r).bit_count() for r in F if r!=t) for t in F}
        for p in vertices(union(F)):
            lim=[5+3*bool(t>>p&1)-w[t] for t in F]
            if min(lim)<0:continue
            stats['weight']+=1
            if not budget(F,p,lim):continue
            stats['deficit']+=1
            if not joint(F,p):continue
            out.append([p,*F]);stats['joint']+=1
    print(dict(stats),'case N56 d9 sharing p',flush=True)
    (Path(__file__).resolve().parent/'near_nine_56_remaining.txt').write_text(''.join(' '.join(map(str,row))+'\n' for row in out))
def only_last():
    from low_roles import common,shape
    from forbidden_flips import root
    K=root(9);counts=Counter();out=[]
    H=Path(__file__).resolve().parent
    for line in (H/'near_nine_56_remaining.txt').read_text().splitlines():
        p,*F=map(int,line.split())
        limits=[5+3*(t>>p&1)-sum((t&r).bit_count() for r in F if r!=t) for t in F]
        spare=17-union(F).bit_count()
        if not any(shape(common(K,q))==shape(common(F,p)) for q in range(12)):continue
        counts['matchable']+=1
        if budget(tuple(F),p,limits,4*spare+min(spare,1)):
            counts['pointwise total']+=1;out.append([p,*F])
    (H/'near_nine_9_only.txt').write_text(''.join(' '.join(map(str,row))+'\n' for row in out))
    print('last degree-seventeen class',counts)
if __name__=='__main__':
    import sys
    if '--last' in sys.argv:only_last()
    else:run()
