"""Literal intersecting rank-three bases for stripping one private point."""

import ast
import itertools
import json
from pathlib import Path

research = Path(__file__).resolve().parents[2]
i6_path = research / "target58/low/i6_template_catalogue.json"
i7_path = research / "target57/formal_grid_i7/GridI7.lean"


def mask(triple):
    return sum(1 << x for x in triple)


def canonical(family):
    best = None
    points = [1 << j for j in range(max(family).bit_length())]
    for rows in itertools.permutations(family):
        incidence = tuple(sorted(sum(1 << i for i, row in enumerate(rows) if row & bit)
                                 for bit in points))
        if best is None or incidence < best:
            best = incidence
    return best


def small_bases():
    level = [(7,)]
    for size in range(1, 6):
        yield from level
        if size == 5:
            break
        next_level = {}
        for family in level:
            old = max(family).bit_length()
            for triple in itertools.combinations(range(old+2), 3):
                extra = sorted(x for x in triple if x >= old)
                if extra != list(range(old, old + len(extra))):
                    continue
                row = mask(triple)
                if row in family or any(not row & a for a in family):
                    continue
                if any((a & b) == (a & row) == (b & row)
                       for a, b in itertools.combinations(family, 2)):
                    continue
                extended = family + (row,)
                key = canonical(extended)
                if key not in next_level:
                    next_level[key] = extended
        level = list(next_level.values())


def bases():
    yield from small_bases()
    yield from (model["masks"] for model in json.loads(i6_path.read_text())["models"])
    literals = i7_path.read_text().split(":= #[", 1)[1].split("def family")[0].strip()[:-1]
    yield from (list(map(mask, triples)) for triples in ast.literal_eval("[" + literals + "]"))
    p10 = [mask(map(int, t)) for t in "012 015 023 034 045 124 134 135 235 245".split()]
    for size in (8, 9, 10):
        yield from itertools.combinations(p10, size)
    yield [mask(map(int, t)) for t in "023 024 034 123 124 134 015 016".split()]


if __name__ == "__main__":
    for model in bases():
        print(len(model), *model)
