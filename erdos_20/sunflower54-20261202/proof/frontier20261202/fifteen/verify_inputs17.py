"""Recompute every terminal physical journal's full digest from its current input bytes."""
import hashlib
import re
import sys
from collections import Counter
from pathlib import Path

p = Path(__file__).resolve().parent
b = p.parents[1] / 'frontier20261127/board17_general'
q = p.parents[1] / 'frontier20261120_push/next'
physical = [b / name for name in ('pairwide_links.txt', 'all_two_marks17.txt', 'roles_two_marks17.txt', 'role_score_low.txt')]
reciprocal = [b / name for name in ('edge_scores.txt', 'reciprocal_15.txt', 'reciprocal_15_graphs.txt', 'extended_tables/reciprocal_15_corners.txt', 'extended_tables/reciprocal_15_weights.txt')]
anchor = p / 'anchor55_15.txt'
cells = p / 'cells55_m15_d19.bin'
suites = {
    'forced': [p / 'forced55_17', anchor, *physical, p / 'mandatory.txt', *reciprocal],
    'degree': [p / 'degreecover55_17', anchor, *physical, p / 'role_cover17.txt', *reciprocal],
    'isolated': [p / 'isolated_board17', anchor, p / 'role_cover17.txt', cells, *physical, *reciprocal],
    'propagated': [p / 'fast17', p / 'cover521.txt', cells, anchor, *physical, *reciprocal],
}

def digest(files):
    h = hashlib.sha256()
    for f in files:
        with f.open('rb') as fp:
            for buf in iter(lambda: fp.read(1 << 20), b''):
                h.update(buf)
    return h

bases = {name: digest(fs) for name, fs in suites.items()}
counts = Counter()
covered = set()
for pattern in ('55_17_*_*.out', 'no_pair_17_*_*.out', 'fast17_*_*.out'):
    for out in sorted(p.glob(pattern)):
        terminal = re.fullmatch(r'result 55 15 (\d+) -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+\s*', out.read_text())
        if not terminal:
            continue
        i = int(terminal[1])
        with out.with_suffix('.segments').open() as fp:
            sha, n, maximum, root, mode = fp.readline().split()
        assert (n, maximum, root, mode) == ('55', '15', str(i), '-1')
        assert sha.startswith(out.stem.rsplit('_', 1)[1]) and len(sha) == 64
        if pattern.startswith('fast'):
            name = 'propagated'
            h = bases[name].copy()
            h.update((p / f'marked_domains17_{i}.txt').read_bytes())
            assert h.hexdigest() == sha
        else:
            choices = [name for name, h in bases.items() if h.hexdigest() == sha]
            assert len(choices) == 1, (out, sha, {k: h.hexdigest() for k, h in bases.items()})
            name = choices[0]
        counts[name] += 1
        covered.add(i)
print('receipt inputs', dict(counts), 'distinct roots', len(covered))
for name, h in bases.items():
    print(name, 'base', h.hexdigest(), 'files', len(suites[name]))
if len(sys.argv) > 1 and sys.argv[1] == 'complete':
    assert len(covered) == 67
    files = set(sum(suites.values(), []))
    files.update([q/'tokens.txt', q/'all_links.txt', q/'pairwide_links.txt', p/'cells55_m15_d19_c1.bin', p/'role_domains17', p/'check_role_sym', p/'check_charges17', p/'cover521'])
    files.update(p/f'marked_domains17_{i}.txt' for i in sorted(covered))
    for pattern in ('55_17_*_*.out', 'no_pair_17_*_*.out', 'fast17_*_*.out'):
        for out in p.glob(pattern):
            if re.search(r'open 0 peak pool \d+\s*$', out.read_text()):
                files.update([out, out.with_suffix('.segments')])
    with (p/'BOARD17_SHA256').open('w') as fp:
        for f in sorted(files):
            print(digest([f]).hexdigest(), str(f.relative_to(p.parents[1])), sep='  ', file=fp)
