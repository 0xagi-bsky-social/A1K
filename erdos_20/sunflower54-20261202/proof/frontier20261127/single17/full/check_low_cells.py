"""Inspect every threshold-degree physical link and recompute the opposite cell arithmetic."""
from pathlib import Path
from itertools import combinations,product,permutations
from collections import Counter
H=Path(__file__).resolve().parent
def vertices(mask):return [i for i in range(mask.bit_length()) if mask>>i&1]
def graph(F,q):return tuple(t^(1<<q) for t in F if t>>q&1)
def canonical(E):
    labels=sorted({v for t in E for v in vertices(t)})
    return min(tuple(sorted(sum(1<<pp[labels.index(i)] for i in vertices(t)) for t in E)) for pp in permutations(range(len(labels))))
def run():
    cat=[list(map(int,l.split())) for l in (H.parents[1]/'single18/complete_through15.txt').read_text().splitlines()]
    for N in (55,56):
        d=N-50; patterns=Counter();extra=Counter()
        for count,*F in cat:
            if count!=d:continue
            V=sorted({v for t in F for v in vertices(t)})
            for p in V:
                through=[t for t in F if t>>p&1];free=[t for t in F if not(t>>p&1)]
                if not all(sum((a&b).bit_count() for b in F if a!=b)+2*N-59<=2*d+42+3*bool(a>>p&1) for a in F):continue
                k,m=len(through),len(free);patterns[k,m]+=1
                if m==2:
                    assert (free[0]&free[1]).bit_count()==1
                    assert all(not(t&e) for t in through for e in free)
                else:
                    assert (N,k,m)==(55,4,1)
                    assert all(not(t&free[0]) for t in through)
                    extra[canonical(graph(F,p))]+=1
        sites=[]
        if N==55:
            for typ in range(11):
                root=list(map(int,(H.parent/f'first_{typ}.txt').read_text().split()))
                for q in range(max(root).bit_length()):
                    if canonical(graph(root,q)) in extra:sites.append((typ,q))
            assert sites==[(0,12)]
        print(N,'eligible physical labelled center roles',dict(patterns),'one-free roles in full root',sites)
    allowed=set()
    for x,y,t in product(range(4),repeat=3):
        if x>y:continue
        a,b,c=12-x-y,13-x-t,13-y-t;g=12+x+y+t
        if max(a,b,c)<=8 and g<=20:allowed.add(tuple(sorted((a,b,c),reverse=True))+(g,))
    assert allowed=={(8,8,8,19),(8,7,7,20),(8,8,6,20)}
    print('two free rows',sorted(allowed))
    B=H.parents[1]/'board17_general'
    assert 'relaxed neighborhoods 0' in (B/'orbits_global_8_8_8_19.log').read_text()
    assert 'relaxed neighborhoods 0' in (B/'ordinary21_8_7_7_20.log').read_text()
    census=(B/'updated_shore_8_8_6.log').read_text().splitlines()
    assert 'domain 6631 covered 6627 remain 4' in census[0]
    last={int(s.split()[0]) for s in (B/'shore_terminal_8_8_6.log').read_text().splitlines() if s.endswith('result closed')}
    assert last==set(map(int,census[1].split())) and len(last)==4
    print('all three neighborhood classes excluded; last four',sorted(last))
    one=set()
    for D in [(14,14,14),(13,14,14)]:
        for x,y,t,e in product(range(4),range(4),range(4),range(2)):
            a,b,c=D[0]-1-x-y-e,D[1]-1-x-t-e,D[2]-1-y-t-e
            g=53-sum(D)+x+y+t+2*e
            if max(a,b,c)>8 or g>20 or a+b+c+2*g>62:continue
            key=tuple(sorted((a,b,c),reverse=True))+(g,)
            if key not in allowed:one.add((D,e,key))
    assert one=={((14,14,14),0,(8,8,7,19)),((14,14,14),0,(7,7,7,20))}
    print('55 one-free layouts after pruning',sorted(one))
if __name__=='__main__':run()
