"""Orient the residual degree-nine templates against the two complete six-point shores."""
from collections import Counter
from functools import cache
from pathlib import Path

from low_partner_edges import common, matches, shape, union, vertices
from forbidden_flips import root

here = Path(__file__).resolve().parent


def can_reach(F, p, bounds, upper):
    sites = [j for j in vertices(union(F)) if j != p]
    spare_sites = 16 - len(sites)
    spare = 4 * spare_sites + min(spare_sites, 1)
    minimum = {v: 14 - upper[v] for v in sites}
    cap = tuple(b - sum(minimum[v] for v in sites if f >> v & 1) for f, b in zip(F, bounds))
    if min(cap) < 0:
        return False
    rows = {v: tuple(i for i, t in enumerate(F) if t >> v & 1) for v in sites}
    sites.sort(key=lambda v: (min(cap[i] for i in rows[v]), -len(rows[v])))
    @cache
    def allow(place, limits, need):
        if need <= 0:
            return True
        limits_by_point = [min(4 - minimum[v], *(limits[i] for i in rows[v])) for v in sites[place:]]
        if sum(limits_by_point) < need:
            return False
        v = sites[place]
        for x in range(limits_by_point[0], -1, -1):
            if allow(place + 1, tuple(a - x if i in rows[v] else a for i, a in enumerate(limits)), need - x):
                return True
        return False
    return allow(0, cap, 26 - spare - sum(minimum.values()))


def compute():
    K = root(9)
    counts = Counter()
    for line in (here / "near_nine_56_remaining.txt").read_text().splitlines():
        p, *data = map(int, line.split())
        F = tuple(data)
        section = common(F, p)
        w = {t: sum((t & r).bit_count() for r in F if r != t) for t in F}
        for q in range(12):
            target = common(K, q)
            if shape(section) != shape(target):
                continue
            for m in matches(section, target):
                counts["all matched orientations"] += 1
                upper = {v: 14 for v in vertices(union(F))}
                upper[p] = 17
                for t in F:
                    if not t >> p & 1:
                        continue
                    u, v = vertices(t ^ (1 << p))
                    A = 1 << m[u] | 1 << m[v]
                    row = A | (1 << q)
                    assert row in K
                    assert sum(not(f & row) for f in K) in (8, 9)
                    both = 6 - sum(f & A == A for f in K) - sum(not (r >> p & 1) and r >> u & 1 and r >> v & 1 for r in F)
                    for b in (u, v):
                        used = sum(f >> m[b] & 1 for f in K) + sum(not(r >> p & 1) and r >> b & 1 for r in F)
                        upper[b] = min(upper[b], used + 7 + min(3, both))
                limits = []
                for t in F:
                    if t >> p & 1:
                        pair = sum(1 << m[v] for v in vertices(t ^ (1 << p)))
                        h = sum(not (f >> q & 1) and f & pair == pair for f in K)
                    else:
                        h = 0
                        if all(v in m for v in vertices(t)):
                            h = int(sum(1 << m[v] for v in vertices(t)) in K)
                    lim = 5 + 3 * int(bool(t >> p & 1)) - w[t] - h
                    if sum(14 - upper[v] for v in vertices(t) if v != p) > lim:
                        break
                    limits.append(lim)
                else:
                    counts["two root degree bounds"] += 1
                    if can_reach(F, p, limits, upper):
                        counts["total deficit"] += 1
                        print("align", 56, 9, 9, q, F, p, sorted(m.items()), upper, limits, flush=True)
    print("root 9 complete second-root alignments", counts, flush=True)


if __name__ == "__main__":
    compute()
