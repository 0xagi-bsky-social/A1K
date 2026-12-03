"""Count only directly printed untracked runs; checkpoint joins may contain other binaries."""
from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import ast,json
root=Path(__file__).resolve().parent
definitions={
 14:[('sweep_56_14.log','general'),('reverse_56_14.log','recip'),('price_56_14_mode_2.log','price')],
 15:[('price_56_15_mode_0.log','price'),('edge_56_15_reverse.log','edges')],
 16:[('price_56_16_0.log','price'),('edge_56_16_reverse.log','edges')],
 17:[('sweep_56_17.log','general'),('reverse_56_17.log','recip'),('price_56_17_8.log','price')],
 18:[('sweep_56_18.log','general')]
}
allrows={}
for d,runs in definitions.items():
 records={}
 for fname,exe in runs:
  raw=(root/fname).read_bytes();hits=[]
  for line in raw.decode().splitlines():
   if not line.startswith(f'56 {d} '):continue
   n,m,i,w,body=line.split(' ',4);data=ast.literal_eval(body)
   assert set(data)=={'threshold','alignments','pruned','leaves','colored','open'} and data['open']==0
   hits.append(int(i));records.setdefault(int(i),[]).append((fname,data))
  print(d,exe,fname,len(set(hits)),sha256(raw).hexdigest())
 expected={14:200,15:67,16:37,17:11,18:4}[d]
 missing=set(range(expected))-records.keys()
 print('degree',d,'verified against untracked output',len(records),'missing',sorted(missing))
 if d!=14:assert not missing
 if d==14:
  assert all(i in records for i in (130,152,178,195))
  print('dense roots',[(i,[f for f,record in records[i]])for i in (130,152,178,195)])
 allrows[d]=records
(root/'untracked17_provenance.json').write_text(json.dumps(allrows,sort_keys=True)+'\n')
