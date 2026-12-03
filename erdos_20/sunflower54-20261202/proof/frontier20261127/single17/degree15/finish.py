"""Reconcile complete degree-fifteen pair charts, capacity replays, and refined price files."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import json,sys
from sweep import H,setup

def reconcile(a):
    roles,domains=setup(a)
    base=H/f'root_{a}'
    shape_ids=sorted(set.union(*(set(d) for d in domains.values())))
    chart={}
    for l in (H/f'charts{a}.log').read_text().splitlines():
        tag,counts=l.split(' adjacent ')
        i=int(tag.split()[-1]);assert i not in chart
        chart[i]=literal_eval(counts)
    assert sorted(chart)==shape_ids
    grand=Counter()
    for i in shape_ids:
        d=base/f'point_{i}';summary=Counter()
        tasks=[z.split() for z in (d/'tasks.txt').read_text().splitlines()]
        checked=[z.split() for z in (d/'checked.log').read_text().splitlines()]
        assert len(tasks)==len(checked)
        want={j for j in domains if i in domains[j]}
        assert {int(row[0].split('_')[1]) for row in tasks}==want
        for (tag,far,na,nb),receipt in zip(tasks,checked,strict=True):
            assert tag==receipt[0]
            tallies={receipt[k]:int(receipt[k+1]) for k in range(1,len(receipt),2)}
            summary.update(roles=1,boards=tallies['boards'],layouts=tallies['layouts'])
            grand.update(tallies)
            path=d/tag
            raw=(path/'results.log').read_text().splitlines()[-1].split()
            assert raw[:2]==['summary',tag]
            raw_counts={raw[k]:int(raw[k+1]) for k in range(2,len(raw),2)}
            for k in ('boards','layouts'):assert raw_counts[k]==tallies[k]
            assert raw_counts['open55']==tallies['open_reconstructed']
            assert tallies['integer_covers']+tallies['rational_rows']==tallies['open_reconstructed']
            hard={tuple(map(int,l.split()[:3])) for l in (path/'strong_hard.txt').read_text().splitlines()}
            assert len(hard)==tallies['rational_rows']
            if hard:
                zlist=[json.loads(l) for l in (path/'priced.jsonl').read_text().splitlines()]
                assert len(zlist)==len(hard)
                for z in zlist:
                    hard.remove((z['b'],z['j'],z['h']))
                    assert z['closed_at']==55 and z['cost']<z['goal']*z['den']
            assert not hard
        assert chart[i]==dict(summary)
    expected={55:grand['rational_rows']} if grand['rational_rows'] else {}
    assert (H/f'final_prices{a}.log').read_text().strip()==f'exact price replay {a} {expected}'
    print('complete 17-link',a,'ordinary point roles',len(roles),'compatible complete 15-link shapes',len(shape_ids))
    print('independent geometry, C++ capacity reconstruction and integer price re-evaluation',dict(grand))
    print('Every target marked ordinary-site role has degree at most fourteen at order 55.')
if __name__=='__main__':reconcile(int(sys.argv[1]))
