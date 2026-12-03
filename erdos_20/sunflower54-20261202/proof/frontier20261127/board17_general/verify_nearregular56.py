"""Reconcile the complete desired root domain with fail-closed full and restricted receipts."""
from coverage import coverage
from sweep import HERE,physical
import json
req,general=coverage(56,14)
four=set()
for l in (HERE/'vega4_conditional.log').open():
    a=l.split()
    if not a or a[0]!='result':continue
    assert a[1:3]==['56','14'] and a[4]=='-1' and int(a[a.index('open')+1])==0
    four.add(int(a[3]))
assert four=={130,152,178,195}
special={}
for i,v in map(json.loads,(HERE/'nearregular56.jsonl').open()):
    assert i not in special and i in req and v['open']==0 and v['alignments']>0
    assert all(isinstance(y,int) and y>=0 for y in v.values());special[i]=v
total=general|four|set(special);assert req==total and len(req)==len(physical(14))==200
print('required',len(req),'full-domain closed roots',len(general),'extra conditional receipts',len(set(special)|four),'intersection with full receipts',len(general&(set(special)|four)),'covered',len(total),'open',len(req-total))
print('additional root identifiers',sorted(req-general));print('conditional leaves',sum(v['leaves'] for v in special.values()))
