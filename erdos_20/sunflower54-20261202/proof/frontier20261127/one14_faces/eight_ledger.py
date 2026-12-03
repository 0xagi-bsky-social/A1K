"""Combine the restrictive degree-eight link and the 27 independently matched row/graph prices at eight maxima."""
from pathlib import Path
from itertools import combinations_with_replacement
import hashlib,json
p=Path(__file__).resolve().parent;U={8:288,9:359,10:442,11:533,12:636,13:741}
raw=[v for v in combinations_with_replacement(range(8,14),10) if sum(v)==112 and sum(U[d] for d in v)+8*858>=12480]
roots=json.loads((p/'h62/eight_peak_caps_verified.json').read_text())['extra_exclusions'];rows=[]
for i,v in enumerate(raw):
 scalar=8*854+sum(U[d] for d in v)
 if scalar<12492:continue
 if i in (0,1,2):
  addr=p/'h62/eight_peak_caps_verified.json';up=int(roots[str(i)]);required=12492
 else:
  addr=p/f'cap854/verified_8_{i}.json';data=json.loads(addr.read_text());up=data['upper'];price=json.loads((p/f'cap854/price_8_{i}.json').read_text());assert data['required']==price['required'] and up==price['upper'];required=12492*price['scale']
 assert up<required
 rows.append({'i':i,'ordinary':v,'proof':str(addr.relative_to(p)),'sha256':hashlib.sha256(addr.read_bytes()).hexdigest(),'upper':up,'required':required})
assert len(raw)==63 and len(rows)==30
(p/'h62/eight_complete.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
print('63 under old scalar, 33 excluded by new scalar, 3 excluded by three mandatory matching coordinates, 27 separately replayed cross-pair prices; open 0.')
