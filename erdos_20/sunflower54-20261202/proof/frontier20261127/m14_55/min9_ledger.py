"""Compare the full low-root survivors by literal degrees and maximum-site positions."""
import json
from pathlib import Path
from collections import Counter
p=Path(__file__).resolve().parent
read=lambda fp:json.loads((p/fp).read_text())
A=read('all_eight_survivors.json');B=read('independent_eight_all.json');M=read('all_eight_marks.json')
left={(j,tuple(M[i]['high']),tuple(vector),tuple(c)):k for k,(j,i,pool,vector,c,n) in enumerate(A['open'])}
right={(j,tuple(h),tuple(d),tuple(c)) for j,r in B['surviving'] for h,d,c in r}
assert set(left)==right and len(left)==76 and A['tested']==B['colored']==28110
raw=read('assignment_raw_checked.json');assert raw['high']==247
checks={}
for a in read('eight_three_assignments.json'):
 k='-'.join(map(str,a['roots']));q=raw['cases'][k]
 assert q['allowed']==a['triples'] and a['upper']<a['required']
 assert (any(q['missing']) or q['max_hard']==1)
 checks[k]=a['upper']
scope=set()
for s in (p/'core_tests_all.jsonl').read_text().splitlines():
 q=json.loads(s)
 if q['closed']:scope.update(q['cases'])
assert sorted(set(range(76))-scope)==[0,6,31]
for k in (0,6,31):
 j,_,bs,ds,_,_=A['open'][k];assert j in (552,562,563) and bs==[[17,14]] and ds==[14]*14
cxx=set()
cx=p/'full_core_replay.jsonl'
if cx.exists():
 for s in cx.read_text().splitlines():
  q=json.loads(s)
  if q['closed']:cxx.update(q['cases'])
result={'raw_nonpasch_colored':28110,'rowwise':B['rowwise'],'identical_paired':len(left),'python_excluded':len(scope),'cpp_excluded':len(cxx),'last_indices':[0,6,31],'high_triples_raw':247,'ten_exact_uppers':checks}
(p/'minimum_nine_receipt.json').write_text(json.dumps(result,separators=(',',':'))+'\n');print(result,flush=True)
