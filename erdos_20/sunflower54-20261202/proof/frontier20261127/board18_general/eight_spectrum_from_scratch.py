"""Enumerate spectra directly, without inheriting any earlier spectrum file or low-site count ceiling."""
from pathlib import Path
from collections import Counter
from functools import lru_cache
import json

root=Path(__file__).resolve().parent
histrows=json.loads((root/'refined_eight_after19_low48.json').read_text())
assert not histrows['587'] and not histrows['1602']
allowed={tuple(hist[:8]) for peak,hist,count in histrows['6940'] if not peak and count}
marks=[tuple(map(int,l.split())) for l in (root/'independent_two_marks.txt').open()]
maxpos={d:max(n for a,s,w,n in marks if a==d) for d in range(8,16)}
def spectra(d,n,s,q):
    if d==15:
        if s==n*15:yield (*q,n)
        return
    for k in range(int(d==8),n+1):
        if d*k>s:break
        if s-d*k < (d+1)*(n-k) or s-d*k>15*(n-k):continue
        yield from spectra(d+1,n-k,s-d*k,(*q,k))
for h in range(1,11):
    counts=Counter(); remain=[]
    for q in spectra(8,18,224,()):
        if q[7]!=h:continue
        counts['all']+=1
        profiles=[v for v in allowed if all(x<=y for x,y in zip(v,q))]
        if not profiles:continue
        counts['hist']+=1
        cap=tuple(q[i]*min(q[0],maxpos[i+8]) for i in range(8))
        states={(0,)*8}
        for i in range(q[0]):
            states={tuple(x+y for x,y in zip(t,v)) for t in states for v in profiles
                    if all(x+y<=z for x,y,z in zip(t,v,cap))}
        if states:remain.append(q)
    print('h',h,'all spectra containing an eight',counts['all'],'accepting one histogram',counts['hist'],
          'able to meet simultaneous 2K2 ceilings',len(remain),'examples',remain[:2],flush=True)
