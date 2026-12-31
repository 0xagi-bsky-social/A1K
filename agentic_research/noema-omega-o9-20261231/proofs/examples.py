"""Independent finite checks and arithmetic from recorded O9 counts. No external packages."""
from hashlib import sha256
from itertools import product
import json
from math import floor, log, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def verify(ok, title):
    if not ok:
        raise ValueError(title)


def learning():
    def radius(n, m):
        return sqrt(2 * log(20 * m) / n)

    raw, adjusted, within = radius(32, 1), radius(32, 120), radius(1024, 240)
    original = load("data/transfer.json")
    gains, passes = [], []
    for row in original:
        freq = row["pair_histogram"]
        verify(len(freq) == 9 and sum(freq) == 32, "paired builds")
        a = sum((k // 3) * n for k, n in enumerate(freq))
        b = sum((k % 3) * n for k, n in enumerate(freq))
        gain = (a - b) / 64
        verify((a, b, gain) == (row["correct"], row["cache"], row["gain"]), "gain")
        gains.append(gain)
        if row["seeds"] == 64 and gain > raw:
            passes.append(row)
    verify(len(gains) == 120 and max(gains) == 0.59375 < adjusted, "adjusted result")
    verify(len(passes) == 8 and not any(r["overlap"] for r in passes), "raw result")
    verify(sum(bool(r["overlap"]) for r in original) == 2, "overlap")
    episode_rows = load("data/bridge.json")["rows"]
    wins = 0
    for row in episode_rows:
        if "cache" not in row:
            continue
        results = []
        for key in ("cache", "nearest"):
            hist = row[key]["histogram"]
            verify(len(hist) == 5 and sum(hist) == 1024, "episode histogram")
            delta = sum((i - 2) * n for i, n in enumerate(hist))
            verify(delta == row["correct"] - row[key]["correct"], "episode difference")
            results.append(delta / 2048 > within)
        wins += all(results)
    cutoff = floor(2048 * within) + 1
    cross = load("data/cross.json")["rows"]
    cache = {r["ref"]: r["cache"]["correct"] for r in episode_rows if "cache" in r}
    stable = sum(r["ridge"][0] - max(r["nearest"][1], cache[r["ref"]]) >= cutoff for r in cross)
    verify((sum("cache" in r for r in episode_rows), wins, len(cross), stable) == (114, 14, 114, 13),
           "within-task results")
    print(f"§5  Penalties {adjusted:.8f} / {within:.8f}. Adjusted wins 0. Within-task wins {wins}, stable {stable}.")
    old = load("data/recovery.json")["probes"]
    new = load("data/alternatives.json")["contrasts"]
    verify(len(old) == len(new) == 112 and sum(r["separation"] == 0 for r in old) == 19, "old probes")
    verify(sum("held" in r for r in new) == 109 and sum(r.get("min_distance", 0) > 0 for r in new) == 107, "new probes")
    for rows, tag, success in ((old, "unchanged", 93), (new, "counts", 107)):
        for n in (48, 4096):
            key = f"{tag}_{n}"
            totals = [sum(r[key][i] >= 116 for r in rows if key in r) for i in range(4)]
            verify(totals == [success] * 2 + [0 if n == 48 else success] * 2, "recovery")
    print("§5  Recounted Table 3 for both streams, including missing pairs as failures.")


def intervals():
    for x, y in product(range(-130, 131), repeat=2):
        q, r = x // 65, y // 65
        verify((x <= y) == (q < r or (q == r and x % 65 <= y % 65)), "comparison")
        verify(abs(y - x - 65 * (r - q)) <= 64, "endpoint error")
        k = (y - x) // 129
        verify((x <= y) == (k >= 0) and abs(y - x - (129*k + 64)) <= 64, "direct")
    rows = load("data/scale.json")["batches"]
    req = sum(r["request"] for r in rows)
    replies = [r["replies"] for r in rows]
    optimum = req + sum(min(d.values()) for d in replies)
    exact = req + sum(d["exact"] for d in replies)
    ties = req + sum(d["ties"] for d in replies)
    verify(all(min(d.values()) == min(d["ties"], d["exact"]) for d in replies), "two modes")
    verify((req, optimum, exact, ties) == (450144, 464420, 472973, 467654), "bills")
    verify(sum(r["count"] // 3 for r in rows) == 43688, "majority count")
    verify(sum(r["count"] * len(r["replies"]) for r in rows) == 655360, "comparisons")
    print(f"§6  Selected {optimum:,} bytes. Savings {exact-optimum:,} ({100*(exact-optimum)/exact:.2f}%).")
    triples = list(product((0, 1), repeat=3))
    majority = lambda t: sum(t) >= 2
    dist = lambda a, b: sum(x != y for x, y in zip(a, b))
    changes = sum(dist(a,b) == 1 and majority(a) != majority(b) for a,b in product(triples, repeat=2))
    safe = [b for b in triples if len({majority(a) for a in triples if dist(a,b) <= 1}) == 1]
    verify(changes == 12 and safe == [(0,0,0), (1,1,1)], "majority")
    print("§6  12 of 24 edits reverse the majority. Only 000 and 111 allow a robust decision.")


def joint():
    actual = {(a+2*b+3*c+3*d+2*e+f, a-b+c-d+e-f, a+b+c-d-e-f)
              for a,b,c,d,e,f in product((-1,0,1), repeat=6)}
    ab = {(a,b) for a,b,c in actual}
    ac = {(a,c) for a,b,c in actual}
    bc = {(b,c) for a,b,c in actual}
    joined = {(a,b,c) for a,b in ab for c in {z for _,z in bc} if (a,c) in ac and (b,c) in bc}
    verify(actual < joined and (len(actual), len(joined)) == (309,635)
           and (-11,-1,1) in joined - actual, "Q002–Q004")
    print("§7  Q002–Q004 have 309 attainable tuples. The pairwise join has 635.")


if __name__ == "__main__":
    for path, item in load("sources.json")["observations"].items():
        verify(sha256((ROOT / path).read_bytes()).hexdigest() == item["sha256"], path)
    learning()
    intervals()
    joint()
