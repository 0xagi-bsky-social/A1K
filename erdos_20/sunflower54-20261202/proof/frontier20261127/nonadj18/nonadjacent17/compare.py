"""Summarize completed type pairs and compare available independent full-census receipts."""
from pathlib import Path
from collections import Counter
import sys
H=Path(__file__).resolve().parent
summary=Counter();pending=[];pending_replay=[]
for a in range(11):
    row=[]
    for b in range(a,11):
        primary=[];replays=[]
        for prefix in ('batch','first'):
            f=H/f'{prefix}_{a}_{b}.log'
            if not f.exists():continue
            text=f.read_text().splitlines()
            if not text or not text[-1].startswith('summary'):continue
            line=text[-1].split()
            assert int(line[13])==0
            primary.append(tuple(int(line[i]) for i in (2,3,5,7,9,11,15,17)))
        for prefix in ('multiverify','verify'):
            f=H/f'{prefix}_{a}_{b}.log'
            if f.exists() and f.stat().st_size:
                replays.append(tuple(map(int,f.read_text().split())))
        if not primary:pending.append((a,b));row.append(None);continue
        assert len(set(primary))==1
        e=primary[0];row.append(e[6])
        for x in replays:assert x==e[:7],(a,b,x,e)
        if replays:summary['replayed']+=1
        else:pending_replay.append((a,b))
        for k,x in zip(('boards','layouts','traces','retained','outside','open55'),e[2:]):
            if k=='outside':summary[k]=max(summary[k],x)
            else:summary[k]+=x
        summary['pairs']+=1
    print(a,row)
print(dict(summary))
if pending:print('pending primary',pending)
if pending_replay:print('pending second computation',pending_replay)
if '--full' in sys.argv:
    assert not pending and not pending_replay and summary['open55']==0
