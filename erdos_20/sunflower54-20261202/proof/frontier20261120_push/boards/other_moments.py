"""Recost simpler 16-,17-,18-site moment profiles under certified universal prices."""
from collections import Counter
import sys,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent.parent/'density';sys.path.insert(0,str(ROOT))
from profiles import profiles
from verify_transport import SCALE,caps
bank=json.loads((ROOT/'pricebank_13224.json').read_text())
rebuild='check' in sys.argv
if rebuild:
 for k,s,rows in bank:
  for w,value in rows:assert tuple(value)==caps(tuple(w),s,19-k)
for v in (16,17,18):
 peak=0;hit=None;total=0
 for seq,b in profiles(v):
  total+=1;n=Counter(seq);ml=max((m for m in range(6,10) if n[m]),default=9); nh=sum(n[d] for d in range(19-ml,17))
  for spec in range(1+int(16 in seq)):
   mult=[n[d] for d in range(6,16)]+[spec,n[16]-spec];u=b*SCALE
   for k,s,data in bank:
    if s!=spec or 19-k<nh:continue
    for _,c in data:u=min(u,sum(q*x for q,x in zip(mult,c)))
   if u>peak:peak=u;hit=seq,spec,b
 print('support',v,'profile count',total,'peak W',peak,'denom',SCALE,'E>=',(19836*SCALE-peak+12*SCALE-1)//(12*SCALE),'highest',hit,flush=True)
