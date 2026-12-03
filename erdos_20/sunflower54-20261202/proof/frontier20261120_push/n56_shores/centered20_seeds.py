"""Embed all three intersecting eight-triple shapes in the two named P10 components."""
from pathlib import Path
from itertools import permutations,product
from functools import cache
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'stars'))
from star_autos import autos
MODEL=ROOT.parent.parent/'frontier20261107/research/target56/low_moments/independent_models.txt'
all_rows=[(int(l.split()[0]),tuple(map(int,l.split()[1:]))) for l in MODEL.read_text().splitlines()]
P10=next(x for n,x in all_rows if n==10)
P9=P10[1:]
group=autos(P10)
small_group=autos(P9)

@cache
def images(k,short=False):
    todo=set(permutations(range(6),k));reps=[]
    while todo:
        p=min(todo);reps.append(p)
        for g in (small_group if short else group):todo.discard(tuple(g[j] for j in p))
    return reps

def family(f,map_):
    return tuple(sorted(sum(1<<map_[i] for i in range(len(map_)) if t>>i&1) for t in f))

def seeds(h=20):
    out=set()
    for n,f in all_rows:
        if n!=8:continue
        d=max(f).bit_length()
        for side in range(1<<d):
            if h==20 and side&1:continue    # swapping the two P10 domains
            A=[i for i in range(d) if not side>>i&1]
            B=[i for i in range(d) if side>>i&1]
            if len(A)>6 or len(B)>6:continue
            for a,b in product(images(len(A)),images(len(B),h==19)):
                im=[-1]*d
                for i,v in zip(A,a):im[i]=v
                for i,v in zip(B,b):im[i]=v+6
                out.add(family(f,im))
    return sorted(out)

if __name__=='__main__':
    from sys import argv
    h=19 if '--nineteen' in argv else 20
    data=''.join(' '.join(map(str,s))+'\n' for s in seeds(h))
    where=ROOT/f'centered{h}_seeds.txt'
    if '--check' in argv:assert where.read_text()==data
    else:where.write_text(data)
    print('P10 automorphisms',len(group),'ordered marked useful-eight seeds',len(data.splitlines()))
