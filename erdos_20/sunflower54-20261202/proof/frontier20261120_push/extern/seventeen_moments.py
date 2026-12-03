"""Recompute the 17-site, maximum-disjoint-degree-18 tail with raw point-weights."""
from collections import Counter
import json
from seventeen_ports import O,domain
_,stars,_,_,_=domain(18,None);bounds={d:max(w for k,w,t in stars if k==d)for d in sorted({d for d,w,t in stars})};assert min(bounds)==8
rows=json.loads((O/'bounds.json').read_text());priced=[]
for b,n in rows:
    if n[0]or n[1]:continue
    w=sum(v*bounds.get(d,0)for d,v in enumerate(n,6));priced.append([min(b,100000*w),n])
print('ceilings',bounds,'inventories',len(priced),'global maximum',max(priced),flush=True)
for e in (488,490,494,495,500,505,510,513):
    threshold=(19836-12*e)*100000;t=[q for q in priced if q[0]>=threshold];print('at most edges',e,'threshold',threshold,'profiles',len(t),flush=True)
(O/'max18_inventory.json').write_text(json.dumps(sorted((q for q in priced if q[0]>=13680*100000),reverse=True),separators=(',',':'))+'\n')
