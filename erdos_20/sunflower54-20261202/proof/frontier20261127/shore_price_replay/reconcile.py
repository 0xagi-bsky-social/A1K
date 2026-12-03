"""Reconcile completed solver outputs after the overlapping-deficit correction."""
from collections import Counter,defaultdict
from pathlib import Path
from hashlib import sha256
import json,re
from fourteen import checked_thresholds

here=Path(__file__).resolve().parent;q=here.parent
records={}
def remember(file):records[str(file.relative_to(q))]=sha256(file.read_bytes()).hexdigest()
zero=re.compile(r'result (55|56) (14|16|17) (\d+) -1 threshold (\d+) alignments (\d+) pruned (\d+) leaves (\d+) colored (\d+) open 0 peak pool (\d+)')
def result(file):
    if not file.is_file():return None
    lines=file.read_text().splitlines()
    m=zero.fullmatch(lines[-1]) if lines else None
    if m:
        remember(file)
        return tuple(map(int,m.groups()))

covered=checked_thresholds()
additional=set()
for f in sorted(here.glob('board17_m14_*.out')):
    v=result(f)
    if v:
        assert v[:2]==(56,14)
        covered.add(v[2]);additional.add(v[2])
assert covered==set(range(200))
for f in ('seventeen56_evidence.json','untracked17_provenance.json','nearregular56.jsonl'):
    remember(q/'board17_general'/f)
print('56 members on seventeen sites, maximum fourteen: all',len(covered),'covered, replacement roots',sorted(additional))

base=q/'single17/inventory55/conservative';groups=defaultdict(dict)
for f in sorted(base.glob('*.out')):
    v=result(f)
    if not v:continue
    site,order,idx,*_=f.stem.split('_')
    assert v[:3]==(55,17,int(idx))
    flags=base/f'{site}_{order}.flags'
    assert 'TRACK_SHORE_PRICES' not in flags.read_text().split()
    remember(flags);groups[int(site),order][v[2]]=v[6]
for site in (16,17,18):
    universe=set(groups[site,'standard'])|set(groups[site,'reverse'])
    assert universe==set(range(11))
    print('55 members, site degree seventeen, board',site,'all physical roots',len(universe),
          'standard',len(groups[site,'standard']),'reverse',len(groups[site,'reverse']))
for name in ('ACCOUNTING.log','fourteen.py','check_accounting.py','reconcile.py'):
    remember(here/name)
(here/'RESTORED_SHA256').write_text(''.join(f'{v}  {k}\n' for k,v in sorted(records.items())))
