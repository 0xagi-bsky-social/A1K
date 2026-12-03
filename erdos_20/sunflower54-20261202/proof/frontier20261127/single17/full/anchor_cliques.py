"""Add exact, pointwise checked literal cliques conditioned on a chosen exterior row."""
from collections import Counter
from itertools import combinations
from math import lcm
from pathlib import Path
import subprocess
from finite_board import binom

def sunflower(a,b,c):
    return (a&b)==(a&c)==(b&c)

def add(B,root,Y,relevant,ix,units,canon,fw,sc,cut,limit=40):
    n=max(root).bit_length()
    low=(1<<n)-1
    data=[f'{n} {B} {limit}']
    data.extend(' '.join(map(str,[len(xs),*xs])) for xs in (root,Y,relevant))
    check=subprocess.run(['/tmp/sf17_anchor_cliques'],input='\n'.join(data)+'\n',text=True,check=True,stdout=subprocess.PIPE)
    covered=set();counts=Counter()
    for line in check.stdout.splitlines():
        r,sz,*rows=map(int,line.split());assert len(set(rows))==sz==len(rows)
        k=4-r.bit_count();A=(1<<k)-1
        R=r|(A<<n)
        assert r in relevant and R not in rows
        assert all(v.bit_count()==4 and v&low in Y and v<(1<<(n+B)) and not any(sunflower(R,v,f) for f in root) for v in rows)
        assert all(any(sunflower(u,v,f) for f in (*root,R)) for u,v in combinations(rows,2))
        weighted=Counter()
        for v in rows:
            u=v&low;h=(A&(v>>n)).bit_count();l=4-u.bit_count()
            edge=fw.get((r,canon[r][u],h))
            if edge is not None:
                a=binom(k,h)*binom(B-k,l-h);assert a>0
                weighted[edge,a]+=1
        if not weighted:continue
        D=lcm(*(a for edge,a in weighted))
        expr=Counter({ix[r]:-units[r]*D})
        for (edge,a),count in weighted.items():expr[edge]+=count*(D//a)*sc[edge]
        cut(expr,0);covered.add(r);counts['cliques']+=1;counts['pairs checked']+=sz*(sz-1)//2
    counts['anchor orbits']=len(covered)
    return dict(counts)
