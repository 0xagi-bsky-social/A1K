"""Exact extremum for pairwise two-intersecting simple SF(4,3) families."""

from itertools import combinations, combinations_with_replacement


def mask(sites):
    return sum(1 << x for x in sites)


def sunflower(a, b, c):
    return a & b == a & c == b & c


def allowed(row, family):
    return row not in family and all((row & other).bit_count() >= 2 for other in family) and all(
        not sunflower(row, a, b) for a, b in combinations(family, 2))


def largest(base, support):
    pool = [mask(r) for r in combinations(range(support), 4)
            if allowed(mask(r), base)]
    best = base[:]
    nodes = 0

    def visit(pool, chosen):
        nonlocal best, nodes
        nodes += 1
        if len(chosen) > len(best):
            best = chosen[:]
        while len(chosen) + len(pool) > len(best):
            v = pool.pop()
            other = [w for w in pool if (w & v).bit_count() >= 2 and
                     all(not sunflower(w, v, r) for r in chosen)]
            visit(other, chosen + [v])

    visit(pool, base[:])
    return best, nodes


faces = [mask(row) for row in combinations(range(4), 3)]
optimum = 0
record = None
for n in range(1, 5):
    # The tetrahedron automorphisms permute the faces in every possible order.
    for mult in combinations_with_replacement([1, 2], n):
        used = 3 if n == 1 else 4
        base = []
        for face, count in zip(faces[:n], mult):
            for _ in range(count):
                base.append(face | (1 << used))
                used += 1
        answer, nodes = largest(base, used)
        assert all(allowed(r, answer[:i]) for i, r in enumerate(answer))
        if len(answer) > optimum:
            optimum, record = len(answer), answer
        print(n, ''.join(str(k) for k in mult), used, len(answer), nodes)
print("maximum", optimum, "witness", *record)
