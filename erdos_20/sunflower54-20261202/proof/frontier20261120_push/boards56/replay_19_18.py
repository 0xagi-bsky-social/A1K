"""Verify overlap-domain coverage, the common graphs, and all integer bounds at the 55 threshold."""
from itertools import combinations,permutations,product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from adj_terminal56 import census
H=Path(__file__).resolve().parent;OLD=H.parent.parent/'frontier20261107/research/target56/two_large_roots'
def normal(f,p):return frozenset(tuple(sorted(p[i] for i in s)) for s in f)
def calc_inputs():
    F=frozenset(tuple(map(int,z)) for z in '012 015 023 034 045 124 134 135 235 245'.split());Q=frozenset(tuple(sorted((a,b,c))) for a in (0,1) for b,c in combinations((2,3,4),2))|{(0,1,5),(0,1,6)}
    def orientations(f,n):
        edges=list(combinations(range(n),3));return {sum(1<<edges.index(s) for s in normal(f,p)) for p in permutations(range(n))}
    assert orientations(F,6)==set(map(int,(OLD/'p10_shapes.txt').read_text().split()))
    assert orientations(Q,7)==set(map(int,(H/'q8-orient17.txt').read_text().split()))
    permutations6=list(permutations(range(6)));G=[p for p in permutations6 if normal(F,p)==F];D=[p for p in G if set(p[:3])=={0,1,2}];assert (len(G),len(D))==(60,6)
    cycles={};
    for p in permutations6:
        z=normal(F,p);cycle=frozenset(tuple(j for j in t if j!=0) for t in z if 0 in t);cycles.setdefault(cycle,set()).add(z)
    assert len(cycles)==12 and all(len(v)==1 for v in cycles.values())
    paths={}
    for c in cycles:
        for e in c:paths.setdefault(c-{e},set()).add(c)
    assert all(len(v)==1 for v in paths.values())
    for i in range(7):
        link=[set(s)-{i} for s in Q if i in s];vertices=set().union(*link)
        assert (len(link),len(vertices)) in {(5,6),(4,4),(1,2)}
    def colors(group):
        return {min(tuple(colors[j] for j in p) for p in group) for colors in product(range(3),repeat=6)}
    first,second=colors(G),colors(D)
    def read(path):return {tuple(map(int,r.split())) for r in path.read_text().splitlines()}
    for k,nonadj,adj in [(6,OLD/'nineteen_boards.txt',OLD/'adjacent_domains.txt'),(7,H/'nonadj-6-7.txt',H/'adj-6-7.txt')]:
        inputs=set()
        for a,b in product(first,second):
            x=a+b;L=[j for j,c in enumerate(x) if c==1];R=[j for j,c in enumerate(x) if c==2]
            if len(L)>6 or len(R)>k:continue
            e=18-len(L);n=e+k-len(R);inputs.add((n,*L,*range(12,e),*R,*range(e,n)))
        assert inputs==read(nonadj)
        subsets=set()
        for size in range(7):
            for subset in combinations(range(6),size):subsets.add(min(tuple(sorted(p[j] for j in subset)) for p in G))
        rows={(11+k-len(s),*(5+j for j in s),*range(11,11+k-len(s))) for s in subsets};assert rows==read(adj)
    return 'face lists, unique path completion, Q8 incompatibility and all support orbits verified'

def main():
    print(calc_inputs(),flush=True)
    with TemporaryDirectory() as folder:
        tmp=Path(folder)
        work=[('near18_nonadj',[OLD/'nineteen_boards.txt',OLD/'p10_shapes.txt',0,6000,55],'nonadj-sixblocks.log'),('near18_adj',[OLD/'adjacent_domains.txt',OLD/'p10_shapes.txt',55],'adjacent-sixblocks.log'),('q8_nonadj',[H/'nonadj-6-7.txt',OLD/'p10_shapes.txt',H/'q8-orient17.txt',0,6000,55],'nonadj-q8.log'),('q8_adj',[H/'adj-6-7.txt',H/'q8-orient17.txt',55],'adjacent-q8.log')]
        for name,args,log in work:
            exe=tmp/name;run(['g++','-std=c++20','-O3','-Wno-return-type',H/(name+'.cpp'),'-o',exe],check=True);result=run([str(exe),*map(str,args)],capture_output=True,text=True,check=True).stdout;assert result==(H/log).read_text();print(name,result.strip().splitlines()[-1],flush=True)
    hit=census(6,4,0,6,-1,55);assert hit=={'marked':33,'required':22,'trace_slots':36,'nodes':125,'completion':False};print('last labelled board',hit,flush=True)
if __name__=='__main__':main()
