"""Rebuild all supports, certificates for remaining states, isolation and reciprocal six-site bounds."""
from itertools import combinations,permutations
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
from replay_19_18 import OLD,H
from q8_domains import F
def bit(s):return sum(1<<i for i in s)
def same(a,b,c):return (a&b)==(a&c)==(b&c)
def run_check():
    f={bit(z) for z in F};p9=f-{7}
    cand={bit(z) for z in combinations(range(9),3)}-p9
    assert {t for t in cand if t&63 and all(not same(a,b,t) for a,b in combinations(p9,2))}=={7}
    covers=[s for s in range(64) if all(s&r for r in p9)];triples=[s for s in covers if s.bit_count()==3]
    assert len(triples)==11 and all(any(t&s==t for t in triples) for s in covers) and sum(2-(t in p9) for t in triples)==13
    def image(s,g):return bit(g[i] for i in range(6) if s>>i&1)
    G=[g for g in permutations(range(6)) if {image(s,g) for s in f}==f];D=[g for g in G if image(7,g)==7]
    def orbits(group):
        o=set(range(64));ret=[]
        while o:
            u=min(o);orb={image(u,g) for g in group};o-=orb;ret.append(min(tuple(i for i in range(6) if s>>i&1) for s in orb))
        return ret
    A=orbits(G);B=orbits(D);expected=set()
    for x in A:
        for y in B:
            if len(x)+len(y)>6:continue
            u=18-len(x)-len(y);expected.add((-1,u,*x,*(6+i for i in y),*range(12,u)))
    for q in (0,6,9):
        for s in B if q==0 else A:
            off=6 if q==0 else 0;u=18-len(s);expected.add((q,u,*(off+i for i in s),*range(12,u)))
    got=[tuple(map(int,s.split())) for s in (H/'second9-domains.txt').read_text().splitlines()]
    assert len(got)==129 and set(got)==expected
    core=[bit(z) for z in combinations(range(6),3)]
    shapes=sorted({sum(1<<core.index(image(s,g)) for s in f) for g in permutations(range(6))})
    assert sorted(map(int,(OLD/'p10_shapes.txt').read_text().split()))==shapes
    print('designs',len(shapes),'marked supports',len(got),'P9 isolation and 13-transversal bound checked',flush=True)
    with TemporaryDirectory() as folder:
        exe=Path(folder)/'second9';run(['g++','-std=c++20','-O3','-Wno-return-type',str(H/'second9.cpp'),'-o',str(exe)],check=True)
        result=run([str(exe),str(H/'second9-domains.txt'),str(OLD/'p10_shapes.txt'),'55'],capture_output=True,text=True,check=True).stdout;assert result==(H/'second9-55.log').read_text();print(result.splitlines()[-1],flush=True)
    result=run(['python3',str(H/'second9_linear.py'),'check'],capture_output=True,text=True,check=True).stdout;assert result==(H/'second9-linear-replay.log').read_text();print(result.splitlines()[-1],flush=True)
    result=run(['python3',str(H/'second9_side.py')],capture_output=True,text=True,check=True).stdout;assert result==(H/'second9-side.log').read_text();print(result,flush=True)
if __name__=='__main__':run_check()
