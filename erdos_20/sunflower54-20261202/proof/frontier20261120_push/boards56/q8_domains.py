"""Rebuild the six/seven-board embeddings for a high point and an eighteen-link P10 plus Q8."""
from pathlib import Path
from itertools import combinations,permutations,product
H=Path(__file__).resolve().parent
F={tuple(map(int,h)) for h in '012 015 023 034 045 124 134 135 235 245'.split()}
def image(f,g):return {tuple(sorted(g[i] for i in t)) for t in f}
full=[g for g in permutations(range(6)) if image(F,g)==F];damaged=[g for g in full if set(g[i] for i in (0,1,2))=={0,1,2}];assert len(full)==60 and len(damaged)==6

def orbits_colors(group):
    todo=set(product(range(3),repeat=6));out=[]
    while todo:
        c=min(todo);out.append(c);todo.difference_update(tuple(c[g[i]] for i in range(6)) for g in group)
    return out

def main():
    nonadj=[]
    for a in orbits_colors(full):
        for b in orbits_colors(damaged):
            colors=a+b;free=12;parts=[]
            for col,n in ((1,6),(2,7)):
                used=[i for i,v in enumerate(colors) if v==col]
                if len(used)>n:break
                parts.extend(used+list(range(free,free+n-len(used))));free+=n-len(used)
            else:nonadj.append([free,*parts]);
    adj=[];todo={s for k in range(7) for s in combinations(range(6),k)}
    while todo:
        u=min(todo,key=lambda z:(len(z),z));todo.difference_update(tuple(sorted(g[i] for i in u)) for g in full);end=18-len(u);adj.append([end,*[5+i for i in u],*range(11,end)])
    q8=set();tr=list(combinations(range(7),3))
    for hub in combinations(range(7),2):
        for mid in combinations(sorted(set(range(7))-set(hub)),3):
            leaves=set(range(7))-set(hub)-set(mid);t=[tuple(sorted((a,b,c))) for a in hub for b,c in combinations(mid,2)]+[tuple(sorted((*hub,a))) for a in leaves];q8.add(sum(1<<tr.index(x) for x in t))
    assert len(q8)==210 and len(adj)==8
    for name,rows in [('nonadj-6-7.txt',nonadj),('adj-6-7.txt',adj),('q8-orient17.txt',[(w,) for w in sorted(q8)])]:
        (H/name).write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
    print('boards',len(nonadj),len(adj),'orientations',len(q8))
if __name__=='__main__':main()
