"""Freeze the original 25 roots and the two independent additions before using a nineteen-shore."""
from pathlib import Path
from collections import Counter
import json
from hashlib import sha256
from coverage import here,b18,ord17,rec,q,shore,key,read_result,journal,digest
from global19_search import readprior
initial=(0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,18,22,25,26,27,28,29,30,36)
extra=(11,19); explicit={0:'framed_0_b05c78ce73c7',4:'covered_4_b4b33b6f76bc',11:'max19_11_6df85cd6daaf',19:'max19_19_0bdf36edad8c'}
for i in (2,3,5,6,8,25,28,29,30):explicit[i]=f'root55_{i}_81455da5618e'
for i,short in ((1,'51d8ef50e3a3'),(7,'5bc4dbc3bd0a'),(9,'dd7c02358b34'),(10,'a41898295eb8'),(12,'62463b718b18'),(13,'6e16a73468bc'),(14,'30408c424aaa'),(15,'3e63991334d7'),(16,'fc6f9fb4bfab'),(18,'ceedd2a812fb'),(22,'1227028d78d2'),(26,'3ad65850c5c6')):explicit[i]=f'priority_{i}_{short}'
for i in (27,36):explicit[i]=f'board18_55_16_{i}_bf3faaec2d7c'
assert set(explicit)==set(initial+extra)
common=[here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',ord17/'anchor_pair19.txt',ord17/'shared_pair19.txt',b18/'role_score_low.txt',b18/'all_links.txt',rec/'edge_scores.txt',*(rec/f'reciprocal_15{x}.txt'for x in('','_graphs','_corners','_weights'))]
products={};entries={}
def reg(f):
 f=Path(f);s=str(f);h=digest(f).hex();assert products.setdefault(s,h)==h;return s
for i in initial+extra:
 prefix=(shore if i in (27,36)else here)/explicit[i];out=prefix.with_suffix('.out');seg=prefix.with_suffix('.segments');args=prefix.with_suffix('.inputs');nested=True
 if args.exists():fs=[Path(v) for v in args.read_text().splitlines()];reg(args)
 elif i in(27,36):
  fs=[q/'.compiler_tmp/ordinary55sixteen18',b18/'role_score_low.txt',ord17/'anchor55.txt',*(b18/x for x in('all_links.txt','all_two_marks18.txt','roles_two_marks18.txt'))];nested=False
 elif i==0:fs=[here/'framed',here/'donors_0.txt',here/'frames_0.txt',*common]
 elif i==4:fs=[here/'covered',here/'donors_4.txt',*common]
 else:fs=[here/'order55_12',*(b18/'pairwide_links.txt' if f==b18/'all_links.txt' else f for f in common)]
 commitment=key(fs,nested);assert prefix.name.endswith('_'+commitment[:12]),(i,commitment,prefix); _,tot=read_result(out,55,i);count=journal(seg,55,i,commitment,tot);before=0;prior=[];extra_hashes=[]
 if i in extra:
  meta,ids,upstreams,n,ct=readprior(i);assert [meta,ids]==fs[17:19];previous={tuple(map(int,l.split()))for l in ids.open()};new={tuple(map(int,l.split()[:2]))for l in seg.read_text().splitlines()[1:]};assert len(previous)==n and not previous&new
  for u in upstreams:
   assert key([Path(v) for v in u['files']])==u['input_sha'];j=Path(u['journal']);assert reg(j)in products and products[str(j)]==u['sha'];prior.append({'journal':str(j),'commitment':u['input_sha'],'inputs':[reg(t)for t in u['files']]});reg(j.with_suffix('.inputs'))
  def cap(f):return {s:(k,m)for s,k,m in(map(int,l.split())for l in Path(f).open())}
  base=cap(fs[3]);ref=cap(fs[19]);oldbox=cap(here/f'row_bound_{i}.txt');assert len(base)==len(ref)==2380 and base.keys()==ref.keys();changed=[]
  for point,(k,m) in base.items():
   assert ref[point][0]==k==oldbox[point][0];v=min(19,ref[point][1]);assert v==min(19,m,oldbox[point][1]);
   if v<min(19,m):changed.append((point,v));assert v==-1
  assert len(changed)==(0 if i==11 else 30)
  conf=here/('proof_'+fs[19].stem+'.json');reg(conf);extra_hashes=[reg(x)for x in json.loads(conf.read_text())];assert all(products[x]==json.loads(conf.read_text())[x]for x in extra_hashes)
  if i==19:assert (here/'early_rebuilt_cells19.txt').read_bytes()==(here/'row_bound_19.txt').read_bytes()
  before=n;count+=n;tot=[tot[j]+ct[j]for j in range(5)]+[max(tot[5],ct[5])]
 entries[i]=dict(file=reg(out),journal=reg(seg),input_files=[reg(f)for f in fs],input_key=commitment,inherited_journals=prior,refinement_sources=extra_hashes,branches=count,inherited_branches=before,placements=tot[2],open=tot[4]);assert not tot[4]
for f in ('outside_cells.cpp','outside_cells','mate_caps.cpp','check_mates.cpp','frozen_donor_floor.log','verify_four.log','large_co.log','group_19.txt','pair_orbits_19.bin','early_rebuilt_cells19.log','early_rebuilt_cells19.txt'):reg(here/f)
for i in extra:reg(here/f'global19_{11}.cpp');reg(here/f'class_keys_{i}.json')
reg(here/'frame_cover.py');reg(here/'global19_caps.hpp');reg(here/'global19_shared.hpp');reg(q/'triple_moments/cells_55_16_18.bin');reg(here.parent/'literature/NO_TWENTY_AT55.md')
record={'pre_k9_k10_k11':list(initial),'added_prior_to_compulsory_19':list(extra),'receipt':entries,'sha256':products};path=here/'frozen_pre19_receipts.json';raw=json.dumps(record,sort_keys=True,indent=2)+'\n';
if path.exists():assert path.read_text()==raw
else:path.write_text(raw)
for a in(initial,extra):print('roots',list(a),'placements',sum(entries[i]['placements']for i in a),'branches',sum(entries[i]['branches']for i in a),'remaining extensions',sum(entries[i]['open']for i in a))
print('committed files',len(products),'first-stage roots',len(initial),'additional roots',len(extra),'manifest',sha256(raw.encode()).hexdigest())
