"""Filter full degree populations by the occupied-site assignment of every degree seven."""
from collections import defaultdict,Counter
from pathlib import Path
import sys
p=Path(__file__).resolve().parent
words=[list(map(int,l.split())) for l in (p/'seven_reciprocal_profiles.txt').open()]
current={11,17,20,21,23,24,31,32,33,34,35}
profiles=[list(map(int,l.split())) for l in (p/'spectra_surviving.txt').open()]
for l in (p/'token_roots.txt').open():
    i,w,*rest=map(int,l.split());
    if i not in current:continue
    cells=Counter(rest[:17]); seen=Counter(); out=[];cache={}
    for H in profiles:
        if H[0]:
            key=tuple(H[5:10]);mask=cache.get(key)
            if mask is None:
                mask=set()
                for id,*z in words:
                    if all(n<=h for n,h in zip(z[:5],key)):mask.add(z[5]);
                cache[key]=mask
            if sum(cells[k] for k in mask)<H[0]:seen['rejected']+=1;continue
        out.append(H)
    with (p/f'spectra_reciprocal_{i}.txt').open('w') as ff:
        for H in out:print(*H,file=ff)
    print('root',i,'degree seven physically filtered',seen['rejected'],'of',len(profiles),'remaining',len(out),flush=True)
