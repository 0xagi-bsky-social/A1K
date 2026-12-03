"""All relative support colorings and orientations for two noncooccurring eighteen-stars."""
from itertools import combinations,permutations,product
from pathlib import Path
from functools import cache
import sys
P=Path(__file__).resolve().parent
ten={tuple(map(int,t)) for t in '012 015 023 034 045 124 134 135 235 245'.split()}
shape={'10':ten,'9':ten-{(0,1,2)},'8a':ten-{(0,1,2),(0,3,4)},'8b':ten-{(0,1,2),(0,1,5)}}
shape['q']={tuple(sorted((a,b,c))) for a in (0,1) for b,c in combinations((2,3,4),2)}|{(0,1,5),(0,1,6)}
model=(('9','9'),('10','8a'),('10','8b'),('10','q'))
def size(s):return 1+max(x for face in shape[s] for x in face)
def perm(f,g):return frozenset(tuple(sorted(g[v] for v in t)) for t in f)
@cache
def aut(s):return [g for g in permutations(range(size(s))) if perm(shape[s],g)==shape[s]]
@cache
def colors(s):
    todo=set(product(range(3),repeat=size(s))); reps=[]
    while todo:
        w=min(todo);reps.append(w);todo.difference_update(tuple(w[i] for i in g) for g in aut(s))
    return reps
def generate():
    for s in shape:
        n=size(s);order=list(combinations(range(n),3));ori={sum(1<<order.index(e) for e in perm(shape[s],g)) for g in permutations(range(n))}
        print('component',s,'automorphisms',len(aut(s)),'orientations',len(ori),'support colorings',len(colors(s)),flush=True)
        (P/f'orient_{s}.txt').write_text(''.join(f'{w}\n' for w in sorted(ori)))
    for k,(h,j) in enumerate(model):
        na=size(h);nb=size(j)
        central=[sum(1<<x for x in r) for r in sorted(shape[h])]+[sum(1<<(na+x) for x in r) for r in sorted(shape[j])]
        (P/f'first_{k}.txt').write_text(' '.join(map(str,central))+'\n')
        for b in [6,7]:
            count=0
            with (P/f'boards_{k}_{b}.txt').open('w') as out:
                for u,v in product(colors(h),colors(j)):
                    if h==j and u>v:continue
                    w=u+v;a1=[i for i,c in enumerate(w) if c==1];a2=[i for i,c in enumerate(w) if c==2]
                    if len(a1)>6 or len(a2)>b:continue
                    used=na+nb
                    left=a1+list(range(used,used+6-len(a1)));used+=6-len(a1)
                    right=a2+list(range(used,used+b-len(a2)));used+=b-len(a2)
                    print(used,*left,*right,file=out);count+=1
            print('covers',k,b,count,flush=True)
if __name__=='__main__':generate()
