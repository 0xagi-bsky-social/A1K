"""Point-link costs and corner signatures for unrestricted four-set families at sizes 55–56."""
from collections import Counter
from pathlib import Path
from itertools import combinations
import json
P=Path(__file__).resolve().parent
def physical(d):
    if d==1:return [(7,)]
    if d<=9:files=[P.parent/'density'/f'all_low_{d}.txt']
    else:
        files=[P/'nine'/f'eligible_{d}.txt']
        if d<=16:files.append(P.parent/'stars'/f'eligible_{d}.txt')
    return [tuple(map(int,l.split())) for fn in files for l in fn.open()]
def run():
    tok=set();stars=set();stats=[]
    for d in range(1,21):
        count=0;peak=0;peakbound=0
        for f in physical(d):
            assert len(f)==d
            count+=1;tr=dis=0;tokens=[];span=max(f).bit_length()
            for r in f:
                hits=Counter(r&x for x in f if x!=r)
                sig=tuple(sorted(4*hits[r^(1<<i)]+hits[1<<i] for i in range(span) if r>>i&1))
                t=(d,*sig);tokens.append(t);tok.add(t)
                dis+=hits[0];tr+=sum(c for m,c in hits.items() if m.bit_count()==2)
            W=3*d*d+3*dis-tr;peak=max(W,peak)
            stars.add((d,span,W,tuple(sorted(tokens))))
        stats.append((d,count,peak))
    names={t:i for i,t in enumerate(sorted(tok))}
    (P/'tokens.txt').write_text(''.join(' '.join(map(str,t))+'\n' for t in sorted(tok)))
    with (P/'stars.txt').open('w') as out:
        for d,span,w,t in sorted(stars):print(d,span,w,*(names[q] for q in t),file=out)
    print('physical classes and maximum W per degree',stats,'point signatures',len(tok),'star records',len(stars),flush=True)
if __name__=='__main__':run()
