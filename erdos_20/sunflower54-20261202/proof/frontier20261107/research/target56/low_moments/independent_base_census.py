"""Generate every intersecting sunflower-free triple type by exact isomorphism."""

from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product


@cache
def bit_positions(mask):
    return tuple(i for i in range(mask.bit_length()) if mask & (1 << i))


def key(family):
    # Degree classes are invariants. Inside each class try every relabeling.
    groups = defaultdict(list)
    used = max(family).bit_length()
    for label in range(used):
        degree = sum(bool(row & (1 << label)) for row in family)
        groups[degree].append(label)
    classes = [groups[d] for d in sorted(groups, reverse=True)]
    least = None
    for permuted in product(*(permutations(group) for group in classes)):
        order = [v for group in permuted for v in group]
        images = [0] * used
        for i, v in enumerate(order):
            images[v] = 1 << i
        candidate = tuple(sorted(sum(images[v] for v in bit_positions(row)) for row in family))
        if least is None or candidate < least:
            least = candidate
    return least


def run():
    level = {(7,)}
    while level:
        following = set()
        for family in sorted(level):
            print(len(family), *family)
            used = max(family).bit_length()
            for triple in combinations(range(used + 2), 3):
                new = [x for x in triple if x >= used]
                if new != list(range(used, used + len(new))):
                    continue
                row = sum(1 << x for x in triple)
                if row in family or any(not (x & row) for x in family):
                    continue
                if any((x&y) == (x&row) == (y&row) for x, y in combinations(family, 2)):
                    continue
                following.add(key(family + (row,)))
        level = following


if __name__ == "__main__":
    run()
