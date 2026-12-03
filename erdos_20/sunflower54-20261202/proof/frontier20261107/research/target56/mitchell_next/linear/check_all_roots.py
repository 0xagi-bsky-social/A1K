"""Check independent coverage of ground-site orbits and terminal statuses of all eight-core searches."""
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
import json

base = Path(__file__).resolve().parent
boards = json.loads((base / 'eight.json').read_text())
chosen = defaultdict(set)
calls = 0
for stem in ['all_roots', 'finish']:
    inputs = (base / (stem + '.inputs')).read_text().splitlines()
    outputs = (base / (stem + '.log')).read_text().splitlines()
    for prompt, answer in zip(inputs, outputs, strict=True):
        i, n, p, threshold, limit, *core = map(int, prompt.split())
        j, v, q, target, nodes, leaves, found, unfinished, peak, terminal = map(int, answer.split())
        assert (i, n, p, threshold) == (j, v, q, target)
        assert n == 19 and target == 14 and nodes <= limit and found == unfinished == 0
        assert core == boards[i][1] and p not in chosen[i]
        chosen[i].add(p)
        calls += nodes
for i, (_, core, *details) in enumerate(boards):
    # A row permutation extends to a site permutation exactly when it preserves
    # the multiplicities of the site incidence types. Sites of one type may swap.
    signatures = [tuple(j for j,r in enumerate(core) if r >> p & 1) for p in range(19)]
    count = Counter(signatures)
    images = {s: set() for s in count}
    for perm in permutations(range(8)):
        mp = {}
        for s, mult in count.items():
            new = tuple(sorted(perm[j] for j in s))
            if count[new] != mult: break
            mp[s] = new
        else:
            for s in count: images[s].add(mp[s])
    for s in signatures:
        assert sum(signatures[p] in images[s] for p in chosen[i]) == 1
    print('type', i, 'point orbits', len(chosen[i]))
print('completed point orbits', sum(map(len,chosen.values())), 'rooted search calls', calls)
