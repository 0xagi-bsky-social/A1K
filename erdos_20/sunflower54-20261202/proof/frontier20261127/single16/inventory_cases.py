from pathlib import Path
import sys,json
from functools import reduce
from operator import or_
from low_marks import inventory,cards,K8,K16,disjoint_marks,cross
p=Path(__file__).resolve().parent
h=int(sys.argv[1]);dest=p/f'cases_h{h}.txt'
raw=None
if '--colored' in sys.argv:
    raw=json.loads((p.parent/'low4/hereditary56_16_histograms.json').read_text())
    assert len(raw)==20
    typed={}
    for i,entries in raw.items():
        for peak,hist,n in entries:
            assert n>0;typed.setdefault((int(i),peak.bit_length()-1),set()).add(tuple(hist))
with dest.open('w') as out:
    for step,H in enumerate(inventory(h)):
        high=sum(v>=11 for v in H);ne=H.count(8)
        options={(i,peak):kind for (i,peak),kind in cards.items() if reduce(or_,K8[i]).bit_count()+(peak==-1)<=high}
        if raw is not None:
            possible=tuple(H.count(v)-(v==8) for v in range(8,17))
            options={k:g for k,g in options.items() if any(all(x<=y for x,y in zip(his,possible)) for his in typed.get(k,()))}
        kinds=tuple(sorted(set(options.values())));eights=sorted({i for i,peak in options})
        roots=sorted(j for j in cross if not ne or disjoint_marks(j,kinds)>=ne)
        if roots:print(step,*(H.count(k) for k in range(8,17)),len(eights),*eights,len(roots),*roots,file=out)
print('hist remaining',len(dest.read_text().splitlines()),'of',len(list(inventory(h))))
