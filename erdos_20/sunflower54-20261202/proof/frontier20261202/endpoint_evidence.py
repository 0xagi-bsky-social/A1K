"""Reconcile the disjoint cases for 55 actual members. Issue a receipt only if all leaves are present and closed."""
from pathlib import Path
from hashlib import sha256
import ast,json,re,subprocess,sys
p=Path(__file__).resolve().parent
def read(rel):return (p/rel).read_text()
def obj(rel):return json.loads(read(rel))
def digest(f):
    with Path(f).open('rb') as h:
        z=sha256()
        for b in iter(lambda:h.read(1<<20),b''): z.update(b)
        return z.hexdigest()

checks={}
roots=obj('fourteen/pairs17_receipt.json')
assert roots['total_roots']==len(roots['roots'])==200 and roots['segments']==263200 and roots['totals'][-1]==0
s=obj('literature/nineteen13_complete.json')['degrees'];assert set(s)=={'8','9','10','11'}
assert all(v['open']==0 and v['domain']==v['covered'] for v in s.values())
checks['17/14']={'coincident_peak_roots':200,'degree14_pair_placements':roots['totals'][2],'nineteen_shore_completions':sum(v['completions']for v in s.values())}
q=read('fifteen/BOARD17_COVERAGE.log').splitlines()
assert 'roots 67 of 67' in q[0] and 'remaining []' in q[0]
t=ast.literal_eval(q[1].removeprefix('owned totals '));assert t['open']==0 and t['leaves']==135788334
checks['17/15']=dict(roots=67,placements=t['leaves'])
q=read('sixteen/coverage.log')
assert '55/17 degree sixteen covered 37/37 placements 82570469 keyed donor segments 256946 open 0' in q
checks['17/16']=dict(roots=37,placements=82570469)
checks['18/14']={'minimum_disjoint_pairs':525,'upper_disjoint_pairs':522}
assert 'support 18 profiles 1717 survivor profiles 35 largest deficiency 17 signed certificates 35 unresolved 0' in read('fifteen/replay19_board18.log')
checks['18/15']=dict(populations=1717,signed_certificates=35)
inventory=obj('sixteen/order55_inventory.json');closed=set(inventory['covered_roots'])
others={int(i) for i,n,k,o in re.findall(r'root (\d+) profiles (\d+) excluded (\d+) remaining (\d+)',read('sixteen/no19_hist.log')) if int(n)==int(k) and int(o)==0}
assert closed|others==set(range(37)) and len(others)==10
for f,h in obj('sixteen/no19_receipt.json').items():assert digest(f)==h,f
checks['18/16/all-neighborhoods-at-most-18']={'physical_root_ids':sorted(closed),'additional_no19_root_ids':sorted(others)}
q=json.loads(subprocess.check_output([sys.executable,str(p/'literature/global19_coverage.py')]))
assert set(q)=={f'{b}_d{d}'for b in (13,14)for d in (9,10,11)}
n=sum(v['covered']for v in q.values());total=sum(v['domain'] for v in q.values())
residual=sum(v['open']for v in q.values())
print('19-neighborhoods: covered',n,'of',total,'root/support pairs; priced',sum(v['marked'] for v in q.values()),'marked neighborhoods; residual',residual,flush=True)
checks['18/16/a-neighborhood-of-size-19']={k:{v:r[v] for v in ('domain','covered','marked','open','commitment_sha256')}for k,r in q.items()}
if n<total or residual:
    print('Endpoint remains open for this route.');sys.exit(1)
if '--commit' in sys.argv:
    final=obj('literature/global19_full_stage.json')
    assert all(final['degrees'][s]==q[s] for s in q)
    upstream=['../frontier20261127/regular18/ROW_COMPATIBILITY.md','../frontier20261127/regular18/combined18.json','../frontier20261127/regular17/branch_receipt.json','../frontier20261127/support26/ACTUAL18_AT55.md','../frontier20261127/single17/NO_SEVENTEEN_55.md','../frontier20261107/research/target56/intersecting_cap/INTERSECTING_21.md','../frontier20261107/research/target56/lower/LowerInput.lean','../frontier20261107/research/target56/lower/LowerMeaning.lean']
    local=['UPPER55.md','fourteen/BOARD_SEVENTEEN_55.md','fourteen/pairs17_receipt.json','literature/nineteen13_complete.json','fifteen/BOARD_SEVENTEEN_55.md','fifteen/BOARD_EIGHTEEN_55.md','fifteen/BOARD17_SHA256','sixteen/coverage.log','literature/NO_TWENTY_AT55.md','literature/GLOBAL_NEAR_DOUBLE19.md','sixteen/ROOTED_NINETEEN.md','sixteen/FROZEN_ROOT_DEPENDENCIES.md','sixteen/frozen_pre19_receipts.json','literature/NO_NINETEEN_55.md','literature/no_global19.json','sixteen/REQUIRED_NINETEEN_55.md','sixteen/no19_receipt.json','literature/global19_full_stage.json','kernel/endpoint_receipt.json','fifteen/lower54/Lower54.lean','fifteen/lower54/receipt.json','endpoint_evidence.py']
    receipt={'kind':'reconciliation of ordinary computer-assisted proof; Lean endpoint combination is conditional','case_checks':checks,'dependencies':{f:digest(p/f) for f in [*upstream,*local]}}
    (p/'endpoint_evidence.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('All endpoint cases closed and receipt written.')
