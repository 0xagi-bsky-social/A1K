"""Retain precisely the pure triple links with no intersecting nine."""
from pathlib import Path
from collections import Counter
import sys
P=Path(__file__).resolve().parent;R=P.parents[1];nextdir=R/'next';sys.path.insert(0,str(nextdir))
from catalogue import physical
tok=[tuple(map(int,l.split())) for l in (nextdir/'tokens.txt').open()];ids={r:i for i,r in enumerate(tok)};g=set();counts=[]
for d in range(1,17):
    if d<=9:F=physical(d)
    else:F=[tuple(map(int,l.split()))for l in (R/'stars'/f'eligible_{d}.txt').open()]
    n=0
    for rows in F:
        if d==9 and all(r&s for r in rows for s in rows):continue
        n+=1;ts=[];w=0
        for r in rows:
            hit=Counter(r&s for s in rows if r!=s)
            sig=tuple(sorted(4*hit[r^(1<<j)]+hit[1<<j]for j in range(r.bit_length())if r>>j&1));ts.append(ids[d,*sig]);w+=3*d+3*hit[0]-sum(v//4 for v in sig)
        g.add((d,max(rows).bit_length(),w,tuple(sorted(ts))))
    counts.append(n)
with (P/'stars.txt').open('w')as f:
    for d,span,w,ts in sorted(g): print(d,span,w,*ts,file=f)
print('physical',counts,'signature classes',len(g),flush=True)
