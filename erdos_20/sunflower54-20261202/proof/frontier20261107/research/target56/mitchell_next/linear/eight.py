"""All linear eight-row cores on at most nineteen ground sites and their ambient LP."""
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from collections import defaultdict
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'overlap2'))
from lifts import masks,price,seek,sunflower
def inds(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m^=b

def canonical(rows):
    # Individualizing a vertex before equitable refinement reduces permutation work.
    degrees=[r.bit_count() for r in rows]
    choices=[]
    n=len(rows)
    for root in [i for i,x in enumerate(degrees) if x==min(degrees)]:
        cls=[(i!=root,degrees[i]) for i in range(n)]
        while True:
            colors={c:j for j,c in enumerate(sorted(set(cls)))}
            now=[colors[c] for c in cls]
            nxt=[(now[i],tuple(sorted(now[j] for j in inds(r)))) for i,r in enumerate(rows)]
            if len(set(nxt))==len(colors):break
            cls=nxt
        blocks=[[i for i,c in enumerate(now) if c==j] for j in range(len(colors))]
        for z in product(*(permutations(b) for b in blocks)):
            order=sum(z,());new={old:j for j,old in enumerate(order)}
            choices.append(tuple(sum(1<<new[k] for k in inds(rows[i])) for i in order))
    return min(choices)

@cache
def cores():
    layer=[(0,)]
    for n in range(1,8):
        out=set()
        for rs in layer:
            for a in range(1<<n):
                if any(rs[j]&a for j in inds(a)):continue
                new=tuple(s+((1<<n) if a>>j&1 else 0) for j,s in enumerate(rs))+(a,)
                if min(x.bit_count() for x in new)+(7-n)<3:continue
                if sum(x.bit_count() for x in new)>30:continue
                out.add(canonical(new))
        layer=sorted(out)
    return layer

def decode(graph):
    rs=[0]*8;k=0
    for i,j in combinations(range(8),2):
        if not graph[i]>>j&1:
            rs[i]|=1<<k;rs[j]|=1<<k;k+=1
    for i,x in enumerate(rs):
        for _ in range(4-x.bit_count()):
            rs[i]|=1<<k;k+=1
    assert all(x.bit_count()==4 for x in rs) and k<=19
    assert all((x&y).bit_count()<=1 for x,y in combinations(rs,2))
    assert not any(sunflower(*q) for q in combinations(rs,3))
    return rs

def constraints(rows,n=19):
    tri=[(a|b,a&b) for a,b in combinations(rows,2)]
    pool=[x for x in masks(n,4) if x not in rows and not any(x&u==h for u,h in tri)]
    gs=[]
    def add(indices,c):
        if len(indices)>c:gs.append((indices,c))
    for k,cap in ((1,16),(2,6),(3,2)):
        for m in masks(n,k):add([j for j,x in enumerate(pool) if x&m==m],cap-sum(r&m==m for r in rows))
    for a in rows:
        pp=defaultdict(list)
        for i,x in enumerate(pool):pp[x&a].append(i)
        add([i for i,x in enumerate(pool) if x&a],44-sum(bool(x&a) for x in rows))
        for z in sorted(set(pp)|{r&a for r in rows if r!=a}):
            c=[20,8,3,1,0][z.bit_count()]
            add(pp[z],c-sum(z==(r&a) for r in rows if r!=a))
    return pool,gs

def main(check):
    filename=HERE/'eight.json'
    output=[] if not check else json.loads(filename.read_text())
    for i,g in enumerate(cores()):
        h=decode(g);pool,cons=constraints(h)
        if check:
            G,H,size,scale,ys,val=output[i]
            assert list(g)==G and h==H and size==len(pool)
        else:ys,scale=seek(len(pool),cons)
        upper=len(h)+price(len(pool),cons,ys,scale)//scale
        if check:assert val==upper
        else:output.append((g,h,len(pool),scale,ys,upper))
        print(i,max(h).bit_length(),len(pool),upper,flush=True)
    if check:assert len(output)==len(cores())
    else:filename.write_text(json.dumps(output,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1:]==['check'])
