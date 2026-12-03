from unique14_h61_check import p,source,feasible
from pathlib import Path
base=p/'low_boundary/i51_544_67dcaf190079/boundary';allowed_base={tuple(map(int,l.split())) for l in (base/'rows.txt').open()}
a='            v=tuple(map(int,l.split()));';assert source.count(a)==1
source=source.replace(a,'            v=tuple(map(int,l.split()))\n            if v not in allowed_base:continue\n            ')
scope={'feasible':feasible,'allowed_base':allowed_base};exec(source,scope)
if __name__=='__main__':
 raw=scope['load_physical']();scope['check'](p/'high_h61_small/i51_544_ec94d7d0576e',raw)
