"""Exact degree-profile relaxation and pentagon-transversal lower bounds at 57."""

from functools import cache

CAP = (111, 162, 219, 288, 361, 446, 537, 640, 741, 858, 981, 1116)
IMPOSSIBLE = -10**8


@cache
def upper(d, slots, degree_sum, low_inc, hublow):
    if not (d * slots <= degree_sum <= 16 * slots) or low_inc > 57:
        return IMPOSSIBLE
    if d == 16:
        h = slots
        if low_inc + h > 57 or 4 * h > 3 * hublow + 4:
            return IMPOSSIBLE
        return h * CAP[-1] - 108 * max(h - 1, 0)
    terms = []
    for multiplicity in range(slots + 1):
        rest = upper(d + 1, slots - multiplicity, degree_sum - d * multiplicity,
                     low_inc + (d * multiplicity if d <= 7 else 0),
                     hublow + (multiplicity if d <= 14 else 0))
        if rest != IMPOSSIBLE:
            terms.append(CAP[d - 5] * multiplicity + rest)
    return max(terms, default=IMPOSSIBLE)


expected = [(14620, 435, 5), (14310, 461, 6), (13972, 489, 7),
            (13662, 515, 8), (13324, 543, 9)]
for support, reference in enumerate(expected, start=16):
    w = upper(5, support, 228, 0, 0)
    edges = (19836 - w + 11) // 12
    lower = 0
    for t in range(14):
        # alpha(H) <= 20 and minimum degree in H at least 13-t.
        # The deleted rows can remove at most 20*t edges.
        if 2 * edges > 40 * t + 800 - (13 - t) * (17 - t):
            lower = t + 1
    assert (w, edges, lower) == reference
    print(f"{support} {w} {edges} {lower}")
