from pathlib import Path
from collections import Counter
from itertools import product
import json
p=Path(__file__).resolve().parent
basis=p.parent/'board17_general'
a0=0;n0=0
for a,b,c in ((7,7,6),(8,6,6),(8,7,5),(9,6,5),(9,7,4),(10,5,5),(10,6,4)):
    directory=next(d for d in [basis,basis/f'direct{a}_{b}'] if (d/f'pair_portfolio_{a}_{b}.txt').exists())
    total=sum(1 for _ in (directory/f'pair_portfolio_{a}_{b}.txt').open())
    first={i for i,source in json.loads((directory/f'actual19_{a}_{b}_{c}_20_evidence.json').read_text())}
    missing=set(range(total))-first
    distributions={(x,max(y,z),min(y,z)) for x,y,z in product(range(4),repeat=3) if x+y+z==7}
    assert distributions=={(3,3,1),(1,3,3),(3,2,2),(2,3,2)}
    for x,y,z in sorted(distributions):
        log=p/f'shift48_{a}_{b}_{c}_{x}{y}{z}_t1.log'
        lines=[r.split() for r in log.read_text().splitlines()]
        assert len(lines)==len(missing)
        assert {int(r[0]) for r in lines}==missing
        assert all(r[-1]=='closed' for r in lines)
    print('singletons',a,b,c,'raw',total,'first-stage',len(first),'residual',len(missing),'all four pair assignments exhausted',flush=True)
    n0+=total;a0+=len(missing)
print('total placements',n0,'residual',a0,'individual zero checks',4*a0,'all 28 chart assignments closed')
