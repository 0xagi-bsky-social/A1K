"""Integer upper bounds for the rooted moment of a 57-member SF4 family."""

from functools import cache
from itertools import combinations, product
from math import comb


@cache
def root_cap(m, singleton=0):
    best = 0
    edge_limit = m * m // 4
    if 2 * singleton >= m:
        edge_limit = min(edge_limit, singleton * (m - singleton))
    for e in range(edge_limit + 1):
        meet = comb(m, 2) - e
        repeated = max(0, m - 8, (2 * meet - 3 * m + 5) // 6)
        if (m, e) == (13, 42):
            repeated = max(repeated, 9)
        if (m, e) == (14, 49):
            repeated = max(repeated, 12)
        if singleton >= 8:
            repeated = max(repeated, {8: 9, 9: 12, 10: 15}[singleton])
        if (m, e) == (14, 48) and singleton >= 8:
            repeated = max(repeated, 12)
        best = max(best, 3 * m * m + 6 * e - 2 * repeated)
    return best


def low_incidence_caps(total):
    caps = [0] * (total + 1)
    for n in range(1, total + 1):
        caps[n] = max(caps[n - m] + root_cap(m) for m in range(1, min(13, n) + 1))
    return caps


def feasible_raw_profiles(high, m=1, remaining=None, surplus=None):
    if remaining is None:
        remaining, surplus = 228 - 14 * high, high * (root_cap(14) - 57 * 14)
    if m == 13:
        if remaining % 13 == 0:
            yield (13,) * (remaining // 13) + (14,) * high, surplus
        return
    loss = 57 * m - root_cap(m)
    for count in range(min(remaining // m, surplus // loss) + 1):
        for tail, slack in feasible_raw_profiles(
                high, m + 1, remaining - m * count, surplus - loss * count):
            yield (m,) * count + tail, slack


@cache
def companion_loss(triple, required_sum):
    best = None
    for values in product(*(range(min(10, m - 1) + 1) for m in triple)):
        if sum(triple) + sum(values) < required_sum:
            continue
        loss = sum(root_cap(m) - root_cap(m, s) for m, s in zip(triple, values))
        if best is None or loss < best:
            best = loss
    return best


def best_remaining_slack(profile, slack):
    anchor = profile[0]
    needed = 76 - anchor - anchor // 2
    best = None
    for other in set(combinations(profile[1:], 3)):
        loss = companion_loss(other, needed)
        if loss is not None and (best is None or slack - loss > best):
            best = slack - loss
    return best


if __name__ == "__main__":
    caps = low_incidence_caps(228)
    print("root caps", [root_cap(m) for m in range(1, 15)])
    for high in range(4):
        print("number degree 14", high, "sum cap",
              high * root_cap(14) + caps[228 - 14 * high])
    for high in range(8):
        profiles = list(feasible_raw_profiles(high))
        survivors = []
        for profile, slack in profiles:
            bound = best_remaining_slack(profile, slack)
            if bound is not None and bound >= 0:
                survivors.append((profile, bound))
        print("h", high, "raw", len(profiles), "after anchor", len(survivors))
        if high <= 6:
            assert not survivors
        if high == 7:
            assert any(profile == (13,) * 10 + (14,) * 7 for profile, _ in survivors)
