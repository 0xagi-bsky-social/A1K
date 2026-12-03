"""Reconcile projected-root closures without relying on overlapping diagnostic traversals."""
from pathlib import Path
import hashlib,json,re,sys
p=Path(__file__).resolve().parent
class_count=11390
eligible=set(int(x)for x in (p/'twenty_kept10.txt').read_text().split())
assert len(eligible)==class_count and 1 in eligible
assert 'w(p)=270' in (p/'ten_p10.log').read_text()
closed={1};seen={1};opens=[];tot=[0,0,0,0];commit=hashlib.sha256()
bounds=[(0,2000),(2000,2128),(2128,2514),(2514,11529)]
def hashfile(x):return hashlib.sha256(x.read_bytes()).hexdigest()
for lo,hi in bounds:
 folder=p/f'ten_shards_{lo}_{hi}'
 if not folder.is_dir():continue
 for rec in sorted(folder.glob('*.json')):
  r=json.loads(rec.read_text());base=rec.stem;f=rec.with_suffix('.ids');out=rec.with_suffix('.out')
  assert hashfile(f)==r['ids_sha256'] and hashfile(out)==r['secondary_sha256']
  ids=list(map(int,f.read_text().split()));these=set(ids)
  assert ids==sorted(these) and these<=eligible and all(lo<=i<hi for i in these) and not these&seen
  a=re.fullmatch(r'degree 10 roots (\d+) immediate (\d+) nodes (\d+) witnesses (\d+)',r['terminal'])
  b=re.fullmatch(r'witnesses (\d+) closed (\d+) open (\d+) finished_input 1',r['primary'])
  c=re.fullmatch(r'witnesses (\d+) closed (\d+) open (\d+) finished_input 1',r['secondary'])
  assert a and b and c and int(a[1])==r['root_count']==len(ids)
  assert int(a[4])==int(b[1])==int(b[2])+int(b[3]) and int(b[3])==int(c[1])==int(c[2])+int(c[3])
  lines=out.read_text().splitlines(); assert lines[-1]==r['secondary']
  residual=[]
  for line in lines:
   if line.startswith('open '):
    w=line.split();root=int(w[2]);assert root in these and len(w)==24;residual.append(root)
  assert len(residual)==int(c[3])
  seen|=these;closed|=these-set(residual);opens+=residual
  for k,n in enumerate([int(a[3]),int(a[4]),int(b[3]),int(c[3])]):tot[k]+=n
  commit.update((str(rec.relative_to(p))+' '+hashfile(rec)+'\n').encode())
result=dict(domain=len(eligible),covered=len(seen),closed=len(closed),open_roots=sorted(set(opens)),open_completions=tot[3],analytic_root=1,nodes=tot[0],completions=tot[1],passed_first_stage=tot[2],completed_receipts_sha256=commit.hexdigest())
print(json.dumps(result))
if '--commit' in sys.argv:
 assert closed==eligible and not opens
 result['source_sha256']={n:hashfile(p/n) for n in ['shore20_independent.cpp','price_shores_fast.cpp','price_closed_row.cpp','shore_shards.py','coverage10.py','check_double_p10.py','ten_p10.py','twenty_kept10.txt']}
 result['executed_binary_sha256']={n:hashfile(Path('/tmp')/n) for n in ['d2-shore-aut','d2-price-fast','d2-price-closed-row']}
 (p/'ten_complete.json').write_text(json.dumps(result,indent=2)+'\n')
