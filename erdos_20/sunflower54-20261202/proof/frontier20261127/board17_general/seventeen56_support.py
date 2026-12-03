"""Join the admissible degree-14 highest-weight first-star cases at seventeen sites."""
import json,re,sys
from collections import Counter
from pathlib import Path
from coverage import coverage
from sweep import physical,weight
p=Path(__file__).resolve().parent;required,full=coverage(56,14);assert required==set(range(200))
closing={i:'full degree interval' for i in full}
for i,lo,hi,stat in map(json.loads,(p/'prefix17_inferences.jsonl').read_text().splitlines()):
 assert 1<=lo<=8 and hi>=12 and i in required
 if stat['open']==0:closing.setdefault(i,'prefix interval')
for i,stat in map(json.loads,(p/'scalar17_results.jsonl').read_text().splitlines()):
 assert i in required
 if stat['open']==0:closing.setdefault(i,'scalar interval')
for i in (36,39):
 file=p/f'scalar17_separate{i}.log'
 if file.is_file() and re.search(fr'^result 56 14 {i} -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+$',file.read_text(),re.M):
  closing.setdefault(i,'separate scalar interval')
rest=sorted(required-closing.keys());print('17-site maximum-degree-fourteen first-star domain',len(required),'closed',len(closing),'remaining',rest,flush=True)
print('individual scopes',dict(Counter(closing.values())),'remaining weights',[(i,weight(physical(14)[i])) for i in rest])
if not rest:
 assert '200' in (p/'verify_nearregular56.log').read_text()
 assert all(coverage(56,d)[0]==coverage(56,d)[1] for d in (15,16,17,18))
 exact={}
 for file in sorted(p.glob('cases_56_14_*_*.jsonl')):
  for i,stat in map(json.loads,file.open()):
   if stat['open']==0 and closing[i]=='full degree interval':
    exact.setdefault(i,{'source':file.name,'scope':'unrestricted','result':stat})
 for i,lo,hi,stat in map(json.loads,(p/'prefix17_inferences.jsonl').open()):
  if closing[i]=='prefix interval' and stat['open']==0:exact[i]={'source':'prefix17_inferences.jsonl','scope':[lo,hi],'result':stat}
 for i,stat in map(json.loads,(p/'scalar17_results.jsonl').open()):
  if closing[i]=='scalar interval' and stat['open']==0:exact[i]={'source':'scalar17_results.jsonl','scope':[8,12],'result':stat}
 for i in (36,39):
  if closing.get(i)=='separate scalar interval':exact[i]={'source':f'scalar17_separate{i}.log','scope':[8,12]}
 assert set(exact)==required
 (p/'seventeen56_evidence.json').write_text(json.dumps(sorted(exact.items()))+'\n')
 print('actual support seventeen excluded at 56; smaller supports excluded independently')
sys.exit(bool(rest))
