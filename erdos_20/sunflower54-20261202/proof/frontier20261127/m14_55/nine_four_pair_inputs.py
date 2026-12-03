"""Make a fixed snapshot of the surviving exact graded nine-root types, with orbit witnesses."""
from pathlib import Path
from collections import Counter,defaultdict
import json
from nine_orbits import canonical
p=Path(__file__).resolve().parent;F=p/'nine_fullcore_ten/fours';O=json.loads((F/'origins.json').read_text());closed=set()
for f in [F,p/'nine_eight_ten/fours']:
 if not (f/'index.json').exists():continue
 I=json.loads((f/'index.json').read_text());closed.update(I['simple'])
 if not (f/'results.jsonl').exists():continue
 for l in (f/'results.jsonl').open():
  z=json.loads(l)
  if z['closed']:
   assert z['cases']==I['cases'][z['id']]
   closed.update(z['cases'])
E=[list(map(int,z.split()[1:])) for z in (p.parents[1]/'frontier20261120_push/next/all_links.txt').open() if z.startswith('9 ')]
allcases={t:(p/'nine_inv_raw'/(t+'.raw')).read_text().splitlines() for t,_ in set((t,0) for t,_ in O)}
for t,src in sorted(allcases.items()):
 out=p/('four_'+t);out.mkdir(exist_ok=True);directory={};members={};dlist=tuple(map(int,t.split('-')))[4:]
 for i,(tag,k) in enumerate(O):
  if i in closed or tag!=t:continue
  a,b=src[k].split('|');j,*ds=map(int,a.split());
  if j==12981 and ds==[14]*10:continue
  key=(j,canonical(E[j],ds))
  if key not in directory:directory[key]=(k,j,ds)
  kk=directory[key][0];members.setdefault(kk,[]).append(k)
 f=out/'models.txt'
 if f.exists():continue
 active=sorted(k for ix,(group,k) in enumerate(O) if group==t and ix not in closed)
 used=set(u for mem in members.values() for u in mem)
 ruled12981=sorted(set(active)-used)
 for k in ruled12981:
  assert src[k].split('|')[0].split()==['12981']+['14']*10
 (out/'coverage.json').write_text(json.dumps({'tag':t,'base_indices':[k for group,k in O if group==t],'strictly_excluded':sorted(k for ix,(group,k) in enumerate(O) if group==t and ix in closed),'already_excluded_by_12981':ruled12981,'in_orbits':sorted(used)},separators=(',',':'))+'\n')
 with f.open('w') as w:
  for k,j,ds in sorted(directory.values()):print(k,j,len(ds),*ds,*E[j],file=w)
 (out/'orbit_members.json').write_text(json.dumps(members,separators=(',',':'))+'\n');print(t,len(src),sum(map(len,members.values())),len(members),Counter(sum(v==14 for v in ds) for k,j,ds in directory.values()),flush=True)
