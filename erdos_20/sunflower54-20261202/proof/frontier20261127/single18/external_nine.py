"""Mark a disjoint secondary nine-triple intersecting sublink at a degree-eighteen root."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from math import comb
import sys
H=Path(__file__).resolve().parent;BASE=H.parent/'nonadj18';sys.path.insert(0,str(BASE/'sixteen17'))
from domains import autos,vertices,bit
from independent import fileints,faces,by_n,allowed,maskbits
def expand(e,g):
    r=0
    while e:
        t=e&-e;e-=t;r|=1<<g[t.bit_length()-1]
    return r
def charts(f,w):
    v=vertices(f);n=len(v);G=autos(tuple(f));free={m for m in range(1<<n) if m.bit_count()<=w};c=Counter();out=[]
    while free:
        s=min(free);o={expand(s,g) for g in G};assert o<=free;free-=o;c[s.bit_count()]+=len(o)
        pts=vertices((s,));end=n+w-len(pts);out.append((end,tuple(pts+list(range(n,end)))))
    assert all(c[k]==comb(n,k) for k in range(w+1));return out
def go(a,mark="9"):
    first=fileints(BASE/f'first_{a}.txt');n0=len(vertices(first));FF=fileints(BASE/f'orient_{mark}.txt')
    d=H/(f'root_{a}' if mark=='9' else f'root_{a}_{mark}');d.mkdir(exist_ok=True);ch=charts(first,7 if mark=='q' else 6)
    stats=Counter();peak=0
    with (d/'candidates.txt').open('w') as out:
        for b,(n,spots) in enumerate(ch):
            T0,space,_=by_n(n)
            for j,i in enumerate(FF):
                other=faces(i,spots);rows=tuple(first)+other;ok=space
                for g in other:ok&=allowed(n,first,g)
                stats['layouts']+=1
                if ok&1:
                    assert all(x&y for x in first for y in other);stats['impossible cliques']+=1;continue
                coords=[]
                for i in maskbits(ok):
                    t=T0[i];k=t.bit_count();cap=1 if k==4 else {1:15,2:6,3:2}[k]-sum(t&r==t for r in rows)
                    if cap>0:coords.append((t,cap))
                u=sum(c for t,c in coords);peak=max(peak,u)
                if u>=22:
                    print(b,j,u,*[x for pair in coords for x in pair],file=out);stats['open']+=1
    print(a,'boards',len(ch),'counts',dict(stats),'peak',peak,flush=True)
if __name__=='__main__':
 for token in sys.argv[1:]:
    aa,*ss=token.split(',');go(int(aa),*ss)
