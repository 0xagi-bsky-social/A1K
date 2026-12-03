"""Verify the per-role count increments of the two independent-census traversal orders."""
import ast,sys
from collections import Counter
from pathlib import Path
H=Path(__file__).resolve().parent
def run(full=False):
    domains={}
    for line in (H/'tasks.txt').read_text().splitlines():
        name=line.split()[0];seq=(H/name/'results.log').read_text().splitlines()[-1].split()
        assert seq[:2]==['summary',name]
        domains[name]=Counter(role_pairs=1,boards=int(seq[5]),certificates=int(seq[-1]))
    seen={}
    for name in ('replay.log','priority_replay.log'):
        prev=Counter();own=set()
        for line in (H/name).read_text().splitlines():
            key,n,_,raw=line.split(maxsplit=3)
            current=Counter(ast.literal_eval(raw))
            assert key in domains and key not in own and int(n)==domains[key]['certificates']
            assert current==prev+domains[key] and current.get('remaining',0)==0
            own.add(key);seen[key]=name;prev=current
    totals=sum((domains[k] for k in seen),Counter())
    print('distinct independent role receipts',dict(totals))
    if full:assert len(seen)==len(domains)
    elif len(seen)!=len(domains):print('awaiting',sorted(set(domains)-set(seen)))
    return totals
if __name__=='__main__':run('--full' in sys.argv)
