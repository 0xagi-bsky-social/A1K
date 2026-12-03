"""Check the complete reduction of a twelve-fold point on a 19-shore at N=55."""
from collections import Counter
from pathlib import Path
from itertools import chain
import json, sys

HERE = Path(__file__).resolve().parent
SHORES = HERE.parent.parent / 'frontier20261120_push/n56_shores'
sys.path.insert(0, str(SHORES))
from check_fast_shore import verify
from high_shore_prices import model, optimized
from joint_shore import rows, price
from empty_split import system
from integer_tail import tableau, upper
from product_prices import setup
from fibre_prices import bound
from shore_isomorphism import iso

def records(s):
    return [json.loads(l) for l in (SHORES / s).read_text().splitlines()]

def unique(records):
    assert len({tuple(r[:-2]) for r in records}) == len(records)
    return {tuple(r[:-2]): r[-2:] for r in records}

def certify_tree(node, limits, inequalities):
    count = Counter()
    def check(node, lo, hi):
        kind = node[0]
        count[kind] += 1
        if kind == 'branch':
            _, i, v, left, right = node
            assert 0 <= i < len(lo) and lo[i] <= v < hi[i]
            a = hi.copy(); a[i] = v
            b = lo.copy(); b[i] = v + 1
            check(left, lo, a); check(right, b, hi)
        elif kind == 'upper':
            _, scale, dual = node
            assert type(scale) is int and scale > 0
            assert all(0 <= j < len(inequalities) for j,w in dual)
            assert upper(limits, inequalities, lo, hi, scale, dual) < 35
        else:
            raise ValueError(f'Unexpected or unfinished integer branch: {kind}')
    check(node, [0] * len(limits), limits)
    return count

def run():
    prefix = 'pair_12_19'
    shores = [v[1] for v in records(prefix+'_reps.jsonl')]
    assert len(shores) == 1444
    stage = set()
    with (SHORES / (prefix+'_fast.txt')).open() as fast:
        for i,(h,line) in enumerate(zip(shores,fast,strict=True)):
            j,cap = verify(h, list(map(int,line.split())))
            assert j == i
            if cap >= 35: stage.add((i,))
    print('greedy exact covers, 1444 ->',len(stage),flush=True)
    tail = unique(records(prefix+'_tail.jsonl')); assert set(tail) == stage
    for (i,), (cap, dual) in tail.items():
        _,u,c = model(shores[i]); assert optimized(u,c,dual)[0] == cap
    stage = {i for i,(cap,_) in tail.items() if cap >= 35}
    print('trace duals,', len(tail), '->',len(stage),flush=True)
    joint = unique(records(prefix+'_joint.jsonl')); assert set(joint) == stage
    for (i,), (cap,dual) in joint.items():
        _,u,c = rows(shores[i]); assert price(u,c,dual)[0] == cap
    stage = {i[0] for i,(cap,_) in joint.items() if cap >= 35}
    print('joint duals,',len(joint),'->',sorted(stage),flush=True)
    empty = unique(records(prefix+'_empty.jsonl'))
    states = [(e,q) for e in range(14) for q in ([4] if e==0 else range((3 if e==1 else 2 if e<=5 else 1)+1))]
    assert set(empty) == {(i,e,q) for i in stage for e,q in states}
    pending = set()
    for i in sorted(stage):
        h = shores[i]; x,u,c = rows(h)
        for e,q in states:
            cap, dual = empty[i,e,q]
            box, group = system(h,x,u,c,e,(1<<q)-1)
            assert price(box,group,dual)[0] == cap
            if cap >= 35: pending.add((i,e,q))
    print('empty/core cases',len(empty),'remaining',len(pending),
          'on', sorted({i for i,e,q in pending}),flush=True)
    # These bijections act on the entire shore. They transport existence of
    # an extension, irrespective of which degree-12 point was distinguished.
    equivalences = {684:301,1437:302,1438:673,1439:682}
    for src,dst in equivalences.items():
        perm = iso(shores[src],shores[dst]); assert perm is not None and len(set(perm)) == len(perm)
        assert {sum(1<<perm[k] for k in range(len(perm)) if r>>k&1) for r in shores[src]} == set(shores[dst])
    assert {equivalences.get(i,i) for i,e,q in pending} == {301,302,673,682,1436}
    assert not any(i==301 for i,e,q in pending)
    count = Counter(); trees = 0
    for i,e,q in sorted(pending):
        if i not in (302,673,682): continue
        _,u,c = tableau(shores[i],e,q,'fibre')
        tree = json.loads((SHORES / f'integer_{i}_{e}_{q}_fibre.json').read_text())
        count.update(certify_tree(tree,u,c)); trees += 1
    assert trees == 11
    print('literal shore isomorphisms',sorted(equivalences.items()),'integer trees',trees,dict(count),flush=True)
    for kind in ('core','joint'):
        u,c,cost = setup(kind=='joint')
        claim, dual = json.loads((SHORES / f'product_prices_{kind}.json').read_text())
        assert bound(u,c,cost,dual)[0] == claim == 31 < 35
        print('board 1436',kind,'exact upper',claim,'constraints',len(c),flush=True)
    print('two-transversal 12-fold shores at size 19, complete unresolved count 0',flush=True)

if __name__ == '__main__':
    run()
