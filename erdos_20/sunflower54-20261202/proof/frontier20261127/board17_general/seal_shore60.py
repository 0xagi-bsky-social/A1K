"""Check exact geometry coverage for four order-twenty neighborhood cases at threshold sixty."""
from pathlib import Path
import json,re
from collections import Counter
from pair_residuals import search_log
p=Path(__file__).resolve().parent
settings=[(p/'direct10_6',10,6,5,3169),(p,8,7,6,46173),(p/'direct9_6',9,6,6,27324),(p/'direct7_7',7,7,7,85907)]
for path,a,b,c,n in settings:
 assert sum(1 for _ in (path/f'pair_portfolio_{a}_{b}.txt').open())==n
 checked=(path/f'pair_portfolio_{a}_{b}_checked.log').read_text()
 assert f'cell sizes {a} {b} coverage by physical type' in checked
 fields=checked.split('coverage by physical type ')[1].split(' orbits by support overlap ')[0]
 import ast
 assert sum(q[1] for q in ast.literal_eval(fields))==n
 done={}
 for patt in [f'quickshore_{a}_{b}_{c}_*.log',f'shore_joint_{a}_{b}_{c}_*.log']:
  for f in sorted(path.glob(patt)):
   for i,z in search_log(f).items():
    if z=='closed':done.setdefault(i,f.name)
 assert set(done)==set(range(n)),(a,b,c,len(done))
 ident=f'shore_{a}_{b}_{c}_at20'
 (path/f'{ident}_evidence.json').write_text(json.dumps(sorted(done.items()))+'\n')
 counts=Counter(done.values());receipt=f'pair placement domain {n} covered {len(done)} unresolved 0\n'+''.join(f'{k} {v}\n' for k,v in counts.items())
 (path/f'{ident}_complete.log').write_text(receipt)
 print(a,b,c,20,receipt.strip().replace('\n',' | '),flush=True)
