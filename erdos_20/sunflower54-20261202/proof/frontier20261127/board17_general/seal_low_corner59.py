"""Check the disjoint covering of every minimal twenty-neighbor violation at a low corner."""
from collections import Counter
from pathlib import Path
import ast,json,re,sys
from pair_residuals import search_log
p=Path(__file__).resolve().parent
settings=[(7,7,6,85907),(8,6,6,156771),(8,7,5,46173),(9,6,5,27324),(9,7,4,8144),(10,5,5,2810),(10,6,4,3169)]
for a,b,c,n in settings:
 q=p if (p/f'pair_portfolio_{a}_{b}.txt').exists() else p/f'direct{a}_{b}'
 book=q/f'pair_portfolio_{a}_{b}.txt';assert sum(1 for _ in book.open())==n
 creation=(q/f'pair_portfolio_{a}_{b}.log').read_text()
 assert f'complete ordered cell sizes {a} {b} pair orbits {n}' in creation or any(l.startswith('complete ordered') and str(n) in l for l in creation.splitlines())
 checked=q/f'pair_portfolio_{a}_{b}_checked.log';tag='construction checked'
 if checked.is_file() and 'coverage by physical type ' in checked.read_text():
  raw=checked.read_text().split('coverage by physical type ')[1].split(' orbits by support overlap ')[0]
  assert sum(t[1] for t in ast.literal_eval(raw))==n;tag='independently covered'
 key=f'actual19_{a}_{b}_{c}_20';done={}
 for mode in ('quick','joint'):
  for f in sorted(q.glob(f'{key}_{mode}_*.log')):
   for i,state in search_log(f).items():
    if state=='closed':done.setdefault(i,f.name)
 before=len(done)
 axes=q/('axes332_residual_19.log' if (a,b,c)==(7,7,6) else f'axes332_{a}_{b}_{c}_19.log')
 for i,state in search_log(axes).items():
  if state=='closed':done.setdefault(i,axes.name)
 assert set(done)==set(range(n)),(a,b,c,len(done),n)
 (q/f'low_corner_{a}_{b}_{c}_evidence.json').write_text(json.dumps(sorted(done.items()))+'\n')
 print(a,b,c,'placements',n,'unrestricted geometry',before,'large doubleton geometry',n-before,'unresolved',0,'domain',tag,flush=True)
print('seven of seven complete')
