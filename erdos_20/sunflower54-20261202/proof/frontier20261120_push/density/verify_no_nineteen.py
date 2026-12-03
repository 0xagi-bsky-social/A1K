"""Verify the final nineteen-root certificate on the complete seventeen-site domain."""
from pathlib import Path
from subprocess import run
import json,sys
from verify_nineteen import expected
from nineteen_coverage import zero
from check_maxeight import parse
ROOT=Path(__file__).resolve().parent

def pinned(k):
    domain=expected(k)
    assets=json.loads((ROOT/f'nineteen_{k}_labels12_cap0.json').read_text())
    seen=set()
    for name,rows in assets:
        assert 'cap14' not in name and 'small' not in name and 'twelvesupport' not in name
        assert len(rows)==len(set(rows)) and not seen.intersection(rows)
        assert set(rows)<=zero(ROOT/name)
        seen.update(rows)
    assert domain==seen
    print('maximum',k,'complete input',len(seen),'open 0',flush=True)

if __name__=='__main__':
    run([sys.executable,ROOT/'nineteen_seven.py'],check=True)
    for k in range(8,17):pinned(k)
    first=parse((ROOT/'nineteen_fresh10.log').read_text())
    tail=parse((ROOT/'nineteen_fresh10_tail.log').read_text())
    assert first.keys()==expected(10)
    assert tail.keys()=={i for i,(_,_,cap,witnesses) in first.items() if cap or witnesses}
    assert all(c==w==0 for _,_,c,w in tail.values())
    print('independent uniform peak ten',len(first),'first nodes',sum(x[1] for x in first.values()),
          'retried',len(tail),'tail nodes',sum(x[1] for x in tail.values()),'open 0')
