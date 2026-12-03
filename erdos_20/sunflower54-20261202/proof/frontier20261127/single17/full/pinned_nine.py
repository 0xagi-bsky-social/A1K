"""Exact first-order relaxations for a possible nine-neighbor in the last 56/17 star."""
import json
import sys
from collections import Counter
from pathlib import Path

from low_first import first, read_role
from low_tableaux import represent
from pricing import solve


def main():
    here = Path(__file__).resolve().parent
    idx, N, d = 9, 56, 9
    K = tuple(map(int, (here.parent / "first_9.txt").read_text().split()))
    group = first.autos(K)
    source = here / "NEAR_NINE_9_ALIGNMENTS.log"
    raw = source.read_text().splitlines()
    assert raw[-1].startswith("root 9 complete")
    number = sum(l.startswith("align ") for l in raw)
    representatives = {}
    for j in range(number):
        data = read_role(idx, j, source, N, d)
        key = represent(idx, data, group)
        representatives.setdefault(key, []).append(j)
    orbits = list(representatives.values())
    print("transcribed orientations", number, "distinct marked constraints", len(orbits), flush=True)
    (here / "near_nine_9_orbits.json").write_text(json.dumps(orbits, separators=(",", ":")) + "\n")
    if "--price" not in sys.argv:
        return
    sys.argv.extend(["--ext8", "--tight", "--nine", "--entire", "--local", "--c62", "--c61", "--c60", "--ten-eight", "--pair8", "--local60", "--size18", "--order56nine"])
    if "--coarse" in sys.argv:
        sys.argv.append("--linearlow")
    tally = Counter()
    for case, js in enumerate(orbits):
        if any(v.startswith("--case=") for v in sys.argv) and "--case=" + str(case) not in sys.argv:
            continue
        data = read_role(idx, js[0], source, N, d)
        first.pinned = data
        file = here / (f"nine_pin_56_{case}" + ("_coarse" if "--coarse" in sys.argv else "") + ".json")
        if not file.is_file() or "--check" in sys.argv:
            C, A, B, target = first.build(idx, "free", 0, N)
            a, b = solve(A, C, B, file, target, "--check" in sys.argv, [])
        else:
            record = json.loads(file.read_text())
            a, b = record["cost"], record["den"]
        tally["cases"] += 1
        tally["strict"] += int(a < 39*b)
        print("price at nine", case, "alignments", len(js), "upper", a, "denominator", b, flush=True)
    print("prices on the degree-nine orbit list", tally, flush=True)


if __name__ == "__main__":
    main()
