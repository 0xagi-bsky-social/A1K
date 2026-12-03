"""Reconcile each of the 65 eighteen-site degree inventories against checked certificates."""
import hashlib,json
from pathlib import Path
from collections import Counter
from price import here

def inspect(k=544,independent=False):
 rows={r['inventory']:r for r in json.loads((here/'neighborhood_counts.json').read_text()) if r['sites']==18};sp=here/f'neighbor_caps/cap{k}.txt';coarse={int(y[0]):int(y[1]) for l in sp.open() if (y:=l.split())};assert set(rows)==set(coarse)
 ret={}
 def add(i,c,p):ret[i]=[c,str(p.relative_to(here)),hashlib.sha256(p.read_bytes()).hexdigest()]
 profiles={i:ns for i,n,ns in __import__('price').cases() if n==18}
 for i,r in rows.items():
  if not independent and any(profiles[i][d] for d in (6,7)):add(i,'minimum degree eight',here/'MINIMUM_EIGHT.md');continue
  if not independent and i==44 and (receipt:=here/'tight_global/i44_544/verified.json').exists():
   v=json.loads(receipt.read_text());assert v['closed'] and v['strict_gap']==9878693;add(i,'opposite-corner boundary equations',receipt);continue
  if not independent and k<544:
   ref=here/'coverage18_e544.json';parent=json.loads(ref.read_text())['certificates'][str(i)]
   if parent[0]!='unresolved':ret[i]=['unconditional at 544',*parent[1:]];continue
  if r['edges_at_least']>k:add(i,'separate degree caps',here/'neighborhood_counts.json');continue
  if coarse[i]:add(i,'physical whole-neighbor matching',sp);continue
  for f in [here/f'capscan/bank{i}_{k}.txt',here/f'narrow_caps/bank{i}_{k}.txt',here/f'edges_le_{k}/bank{i}.txt']:
   if f.exists() and f.stat().st_size==0:add(i,'six-graph saturation',f);break
  if i in ret:continue
  if k==544 and (f:=here/f'anchor{i}_6/exclusion.json').exists():
   cc=json.loads(f.read_text());assert not cc['pending'] and not cc['remaining'];add(i,'complete physical six-star pricing',f);continue
  for f in (here/'cap_roots').glob(f'i{i}_e{k}*/coverage.json'):
   c=json.loads(f.read_text());
   if not c['pending'] and not c['remaining']:add(i,'complete named-star pricing',f);break
   if not c['pending'] and c['remaining'] and all((z:=f.parent/f'component{j}.json').exists() and json.loads(z.read_text())['closed'] for j in c['remaining']):add(i,'complete signed and discrete root tables',f);break
  if i in ret:continue
  for f in (here/'cap_roots').glob(f'i{i}_e{k}_saturate*/bank{i}_{k}.txt'):
   if not f.stat().st_size:add(i,'named prices and saturation',f);break
  if i not in ret:
   candidates=[here/f'cap_prices/i{i}_e{k}/verified.json',*list((here/'separated_prices').glob(f'{i}_{k}_*/i{i}_e{k}/verified.json')),*list((here/'direct_cap_prices').glob(f'i{i}_e{k}_*/verified.json'))]
   if not independent:
    for folder in ['h63_prices','h62_prices']:candidates.extend((here/folder).glob(f'i{i}_e{k}_*/verified.json'))
    for folder in ['high_marked','high_partial','low_marked','low_boundary','low_partial','high_boundary','high_h61_small']:candidates.extend((here/folder).glob(f'i{i}_{k}_*/verified.json'))
   for price in candidates:
    if price.exists():
     val=json.loads(price.read_text());assert val['upper']<val['required'];add(i,'opposite-corner signed global price',price);break
  if i not in ret:ret[i]=['unresolved']
 out={'edge_cap':k,'counts':dict(Counter(v[0] for v in ret.values())),'certificates':ret,'remaining':sorted(i for i,v in ret.items() if v[0]=='unresolved')};(here/f"coverage18_e{k}{'_independent' if independent else ''}.json").write_text(json.dumps(out,separators=(',',':'))+'\n');print(k,out['counts'],'remaining',out['remaining'])
if __name__=='__main__':
 import sys
 for k in map(int,sys.argv[1:]):inspect(k)
