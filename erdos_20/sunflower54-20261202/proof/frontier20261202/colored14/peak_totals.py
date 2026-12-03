"""Price the union of all peak stars and return exact upper/lower intervals for remaining branches."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent;sys.path.insert(0,str(p.parent/'fourteen'))
from moment import profiles
for c in (3,4):
    lines=[list(map(int,l.split()))for l in (p/f'peak{c}.txt').open()]
    for h in range(5,14):
        table={}
        for k,n1,n2,n3,n4,unused,w in lines:
            if k!=h:continue
            charge=12*n1+6*n2+4*n3+3*n4
            table[charge]=max(w,table.get(charge,-100000))
        rounds={0:0}
        for i in range(h):
            more={}
            for j,v in rounds.items():
                for b,w in table.items():
                    if j+b<=660:more[j+b]=max(more.get(j+b,-100000),v+w)
            rounds=more
        best=max(rounds.values(),default=-100000)
        # For a complete family the sum of charges is twelve times a row count.
        best=max((w for k,w in rounds.items()if k%12==0),default=-100000)
        other=[sum(x*y for x,y in zip(spec,(359,442,533,636,741)))for spec in profiles(17)if spec[-1]==h]
        combined=max(other)+best
        print(c,h,'peak maximum',best,'whole maximum',combined,'spectra meeting 12540',sum(w+best>=12540 for w in other),'/',len(other),flush=True)
