"""Reconstruct exterior points' marked eights, all residual transversal bounds and rank-three implications."""
from itertools import combinations,permutations
from fractions import Fraction
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from external8_transversals import H,D
from fullstars56 import F,bit,im,P
from flag_facets import has_eight
def check():
    triples6=list(combinations(range(6),3));triples7=list(combinations(range(7),3));G=[p for p in permutations(range(6)) if {im(s,p) for s in F}==set(F)];B=[p for p in G if im(F[0],p)==F[0]]
    def orbits(G):
        todo=set(range(64));out=[]
        while todo:
            h=min(todo);o={im(h,g) for g in G};out.append(min(tuple(i for i in range(6) if s>>i&1) for s in o));todo-=o
        return out
    def readrows(f):return {tuple(map(int,l.split())) for l in f.read_text().splitlines()}
    print('two unique six-site eights and a seven-site eight',flush=True)
    for k in [6,7]:
        v=triples6 if k==6 else triples7;location={bit(z):j for j,z in enumerate(v)}
        designs={sum(1<<location[im(s,g)] for s in f) for f in (D[:2] if k==6 else D[2:]) for g in permutations(range(k))};shape=H/('external8-shapes6.txt' if k==6 else 'q8-orient17.txt');assert designs==set(map(int,shape.read_text().split()))
        supp=H/f'external8-boards{k}.txt';orig=[tuple(map(int,z.split())) for z in supp.read_text().splitlines()];U=set()
        for a in orbits(G):
            for b in orbits(B):
                if len(a)+len(b)>k:continue
                n=12+k-len(a)-len(b);U.add((n,*a,*(6+i for i in b),*range(12,n)))
        assert len(U)==len(orig) and U==set(orig)
        with TemporaryDirectory() as folder:
            exe=Path(folder)/'outer';run(['g++','-O3','-std=c++20','-Wno-return-type',str(H/'external8.cpp'),'-o',str(exe)],check=True);s=run([exe,supp,shape,str(k),'55','16'],check=True,capture_output=True,text=True).stdout
        assert s==(H/f'external8-{k}.log').read_text()
        survivors={int(z.split()[1]) for z in s.splitlines() if z.startswith('open')};assert all(sum(x<12 for x in orig[i][1:])<=1 for i in survivors)
        print(s.splitlines()[-1],'all residual supports overlap in at most one label',flush=True)
    actual=[tuple(map(int,row.split())) for row in (P/'density/all_low_8.txt').read_text().splitlines()]
    forms=[f for f in actual if all(r&s for r,s in combinations(f,2))]
    assert len(forms)==3
    tests=set()
    for f in forms:
        v=max(f).bit_length();matches={i for i,t in enumerate(D) if max(t).bit_length()==v and any({im(x,g) for x in f}==set(t) for g in permutations(range(v)))}
        assert len(matches)==1;tests.update(matches)
    assert tests=={0,1,2}
    root=F+tuple(s<<6 for s in F[1:])
    for j in range(-1,12):
        avoid=[r for r in root if j<0 or not(r>>j&1)]
        assert all(any(not(t&r) for r in avoid) for t in range(4096) if t.bit_count()<=4)
    print('no four labels hit all nineteen selected root triples avoiding a designated ordinary site',flush=True)
    z=run(['python3',str(H/'external8_transversals.py'),'check'],check=True,capture_output=True,text=True).stdout;assert z==(H/'external8-transversals.log').read_text();print(z,flush=True)
    for d in (15,16):
        f=[tuple(map(int,s.split())) for s in (P/'stars'/f'eligible_{d}.txt').read_text().splitlines()];assert all(has_eight(r) for r in f);print('all',len(f),'no-I9 links at degree',d,'have an eight',flush=True)
if __name__=='__main__':check()
