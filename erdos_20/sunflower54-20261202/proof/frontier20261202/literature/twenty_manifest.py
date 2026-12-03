"""Reconcile completed root and trace stages and record byte commitments."""
import hashlib,json,re
from pathlib import Path
p=Path(__file__).resolve().parent
catalog=p.parents[1]/'frontier20261120_push/next/all_links.txt'
from collections import Counter
nd=Counter()
for line in catalog.open():
 d,*t=map(int,line.split())
 if 8<=d<=11 and max(t).bit_length()<=13:nd[d]+=1
def digest(path):
 h=hashlib.sha256()
 with path.open('rb')as f:
  while b:=f.read(1<<20):h.update(b)
 return h.hexdigest()
def tail(path):
 with path.open('rb')as q:q.seek(max(0,path.stat().st_size-512));return q.read().decode().splitlines()[-1]
out={}
for d,name,ledger in [(9,'twenty_canonical9.log','price_stream9.log'),(11,'twenty_trial11.log','price_stream11.log')]:
 f,g=p/name,p/ledger
 a=re.fullmatch(r'degree (\d+) roots (\d+) immediate (\d+) nodes (\d+) witnesses (\d+)',tail(f))
 b=re.fullmatch(r'witnesses (\d+) closed (\d+) open (\d+) finished_input 1',tail(g))
 assert a and b and int(a[1])==d and int(a[2])==nd[d] and int(b[3])==0 and a[5]==b[1]==b[2]
 out[d]=dict(roots=nd[d],nodes=int(a[4]),witnesses=int(a[5]),traversal_sha256=digest(f),price_sha256=digest(g))
out['source_sha256']={f:digest(p/f)for f in ['shore20_independent.cpp','full_shore_filters.cpp','price_shores_fast.cpp','price_shores.cpp','twenty_manifest.py']}
out['catalogue_sha256']=digest(catalog)
(p/'twenty_completed.json').write_text(json.dumps(out,indent=2)+'\n')
