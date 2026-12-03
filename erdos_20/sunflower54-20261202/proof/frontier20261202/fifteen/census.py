"""Reconcile the three physical logs with every degree-fifteen link in the source catalogue."""
import hashlib
import json
import re
from pathlib import Path

here=Path(__file__).resolve().parent
board=here.parents[1]/'frontier20261127/board18_general'
roots=[]
for line in (board/'all_links.txt').open():
    d,*edges=map(int,line.split())
    if d==15:
        assert len(set(edges))==15 and max(edges).bit_length()<=17
        assert all(e.bit_count()==3 for e in edges)
        roots.append(edges)
assert len(roots)==67
rows=[json.loads(line) for line in (board/'eighteen_D15_roots.jsonl').open()]
assert sorted(r[0] for r in rows)==list(range(len(roots)))
log=(board/'higher15_work.log').read_text().splitlines()
counts=[0]*5
inventory=[]
for key,threshold,align,pruned,leaves,colored,unresolved,pool in rows:
    assert unresolved==0
    file=board/f'case_56_15_{key}.log'
    expected=f'result 56 15 {key} -1 threshold {threshold} alignments {align} pruned {pruned} leaves {leaves} colored {colored} open {unresolved} peak pool {pool}'
    assert file.read_text().splitlines()==[expected] and log.count(expected)==1
    for i,x in enumerate((align,pruned,leaves,colored,unresolved)):
        counts[i]+=x
    inventory.append(file)
print('all 67 maximal-weight root classes on 18 points verified; summed alignments, pruned, leaves, colored, open:',*counts)
files=[board/x for x in ('higher18.cpp','build_higher18.py','higher18_jobs.py','all_links.txt','all_two_marks18.txt','roles_two_marks18.txt','role_score_low.txt','higher15_work.log','eighteen_D15_roots.jsonl','verified_marks18.log')]
files.extend([here/'flags.txt',here/'higher18_rebuilt',here/'header_dependencies.txt',*inventory])
files.extend(Path(k) for k in (here/'header_dependencies.txt').read_text().replace('\\\n',' ').split()[1:])
with (here/'FIFTEEN_SHA256').open('w') as f:
    for p in sorted(set(files)):
        print(hashlib.sha256(p.read_bytes()).hexdigest(),p.relative_to(here.parents[2]),sep='  ',file=f)
