"""Recheck all completed whole template branches inherited by the marked lift."""
from pathlib import Path
import json
from coverage import here,key,digest
from global19_search import readprior

def snapshot(i):
 legacy,oldids,records,n,ct=readprior(i)
 base={'prior':str(legacy),'digest':digest(legacy).hex(),'max19':[]}
 for seg in sorted(here.glob(f'max19_{i}_*.segments')):
  fs=[Path(v)for v in seg.with_suffix('.inputs').read_text().splitlines()];assert fs[0].name in ('global19_11','global19_12')and len(fs)==20
  z=key(fs);assert z[:12] in seg.name and fs[17]==legacy and fs[18]==oldids
  assert seg.open().readline().strip()==f'{z} 55 16 {i} -1';base['max19'].append([str(seg),digest(seg).hex(),z])
 fixed=here/f'participant_origin_{i}.json'
 if fixed.exists():assert json.loads(fixed.read_text())==base
 else:fixed.write_text(json.dumps(base,indent=2)+'\n')
 ids={tuple(map(int,x.split()))for x in oldids.read_text().splitlines()};assert len(ids)==n
 for v,sha,z in base['max19']:
  p=Path(v)
  for row in p.read_text().splitlines()[1:]:
   y,h,*s=map(int,row.split());assert (y,h)not in ids and len(s)==6 and min(s)>=0 and s[4]==0;ids.add((y,h))
   for j in range(5):ct[j]+=s[j]
   ct[5]=max(ct[5],s[5])
 table=here/f'participant_keys_{i}.txt';raw=''.join(f'{v} {h}\n'for v,h in sorted(ids));
 if table.exists():assert raw==table.read_text()
 else:table.write_text(raw)
 return fixed,table,ct
