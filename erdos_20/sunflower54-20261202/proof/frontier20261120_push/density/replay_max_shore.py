"""Rebuild the maximum-point search and require an exhaustive zero answer."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import argparse

ROOT = Path(__file__).resolve().parent

def indices(k, v):
    file = ROOT / f'all_low_{k}.txt' if k < 10 else ROOT.parent / 'stars' / f'eligible_{k}.txt'
    expected = set()
    for index, line in enumerate(file.read_text().splitlines()):
        link = tuple(map(int, line.split()))
        if max(link).bit_length() > v - 5:
            continue
        if k == 9 and all(a & b for a in link for b in link):
            continue
        expected.add(index)
    return expected

def inspect(data, expected):
    totals = [0, 0, 0]
    seen = set()
    for line in data.splitlines():
        fields = line.split()
        assert len(fields) == 14 and fields[2::2] == ['pool','nodes','prefix','complete','live','budget']
        index = int(fields[1])
        assert index not in seen and fields[11] == fields[13] == '0'
        seen.add(index)
        for j, column in enumerate((5, 7, 9)):
            totals[j] += int(fields[column])
    assert seen == expected, (len(seen), len(expected), sorted(expected - seen)[:10])
    return totals

def main(k, v, stored, budget):
    expected = indices(k, v)
    if stored:
        totals = inspect((ROOT / stored).read_text(), expected)
    else:
        with TemporaryDirectory(prefix='a1k_max_shore_replay_') as tmp:
            exe = Path(tmp) / 'check'
            opens = Path(tmp) / 'extensions'
            run(['g++','-O3','-mpopcnt','-std=c++20',str(ROOT/'max_shore.cpp'),'-o',exe], check=True)
            p = run([exe,ROOT,str(k),str(budget),opens,'0','100000','cap' if k >= 9 else 'off',str(v)],
                    capture_output=True, text=True, check=True)
            totals = inspect(p.stdout, expected)
            assert opens.stat().st_size == 0
    print('support',v,'maximum',k,'classes',len(expected),'nodes, prefix cuts, interior leaves',totals,
          'surviving 0, exhausted 0')

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('maximum',type=int)
    p.add_argument('support',type=int)
    p.add_argument('--stored')
    p.add_argument('--budget',type=int,default=500000)
    a = p.parse_args()
    main(a.maximum,a.support,a.stored,a.budget)
