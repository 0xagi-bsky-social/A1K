"""Assemble disjoint evidence, replaying each chosen arithmetic certificate exactly."""
from collections import Counter
from pathlib import Path
from pair_residuals import search_log
from check_pair_price import test
import sys,json
p=Path(__file__).resolve().parent
def inspect(a,b,N,verify):
 rows=(p/f'pair_portfolio_{a}_{b}.txt').read_text().splitlines()
 stats=Counter();missing=[];proofs=[]
 names=[f'outside_{a}_{b}_21_*_24.log',f'outside_{a}_{b}_20_*_24.log',f'outside_{a}_{b}_20_*_25.log',f'complete_{a}_{b}_21_*.log',f'budget_{a}_{b}_20_*.log']
 if N==56:names.append(f'outside_{a}_{b}_19_*_25.log')
 exact={}
 for glob in names:
  for f in sorted(p.glob(glob)):
   for i,v in search_log(f).items():
    if v=='closed':exact[i]=f.name
 for i,l in enumerate(rows):
  f=list(map(int,l.split()));s=f.index(-1);m=max(f).bit_length()
  expected=[15<<m,*[(1<<m)|r for r in f[:s]],*[(2<<m)|r for r in f[s+1:]]];success=False
  if i in exact:
   stats['literal']+=1;proofs.append((i,exact[i]));continue
  for stem in ('pair_prices55max17','pair_prices','pair_prices55_extra'):
   file=p/stem/f'{a}_{b}_{i}.json'
   if not file.exists():continue
   d=json.loads(file.read_text());cap=d['bound_including_base']
   if cap>=55:continue
   if verify:assert test(file,expected,m+4)==cap
   stats['price']+=1;proofs.append((i,str(file.relative_to(p))));success=True;break
  if not success:missing.append(i)
 if verify:(p/f'pair_evidence_{a}_{b}_{N}.json').write_text(json.dumps(proofs)+'\n')
 print('pair',a,b,'family',N,'full domain',len(rows),'certified',dict(stats),'unresolved',len(missing),flush=True)
 print('remaining ids',' '.join(map(str,missing)),flush=True)
if __name__=='__main__':inspect(*map(int,sys.argv[1:]))
