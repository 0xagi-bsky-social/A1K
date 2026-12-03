"""Unique full sixteen-link closures on the 56-member eighteen-site board."""
from pathlib import Path
import json,re
here=Path(__file__).resolve().parent;front=here.parents[1]
exp=re.compile(r'result 56 16 (\d+) -1 threshold (\d+) alignments (\d+) pruned (\d+) leaves (\d+) colored (\d+) open (\d+) peak pool (\d+)(?: wall (\d+))?')
records={}
print('HISTORICAL full-root receipts. Tracked-price engines await corrected replay; the initial eighteen-site board disabled the switch.')
def add(i,source,vals):
    assert 0<=i<37 and vals[4]==0
    records.setdefault(i,[]).append([source,*vals])
for line in (front/'board18_general/eighteen_D16_roots.jsonl').read_text().splitlines():
    i,t,a,p,l,c,o,m=json.loads(line);add(i,'initial eighteen-site board',(a,p,l,c,o,m))
for f in sorted(here.parent.glob('exchange_root*_*.out')):
    for line in f.read_text().splitlines():
        if not line.startswith('result '):continue
        m=exp.fullmatch(line);assert m,(f,line)
        i,t,a,p,l,c,o,b=map(int,m.groups()[:8]);assert f.name.startswith('exchange_root'+str(i)+'_')
        if not o:add(i,f.name,(a,p,l,c,o,b))
for fn in ['UNIVERSAL_SEARCH.log','PRECISE_SEARCH.log','FULL_COORD_SEARCH.log',*(p.name for p in sorted(here.glob('QUEUE*_SEARCH.log')))]:
    for line in (here/fn).read_text().splitlines():
        if not line.startswith('result '):continue
        m=exp.fullmatch(line);assert m,line
        i,t,a,p,l,c,o,b,sec=map(int,m.groups());add(i,fn,(a,p,l,c,o,b))
for i,V in sorted(records.items()):
    print('root',i,'complete receipts',len(V),'placements',','.join(str(x[3]) for x in V),'open',0,'sources',','.join(x[0] for x in V))
print('historical complete',len(records),'of',37,'historical remaining',sorted(set(range(37))-set(records)))
unaffected={i for i,V in records.items() if any(x[0]=='initial eighteen-site board' for x in V)}
for f in sorted(here.glob('SAFE*_SEARCH.log')):
    for line in f.read_text().splitlines():
        if not line.startswith('result '):continue
        m=exp.fullmatch(line);assert m,(f,line)
        i,t,a,p,l,c,o,b=map(int,m.groups()[:8])
        print('untracked complete',i,'source',f.name,'placements',l,'open',o)
        if not o:unaffected.add(i)
print('closed without suspect pricing',len(unaffected),sorted(unaffected),'awaiting clean receipts',sorted(set(range(37))-unaffected))
