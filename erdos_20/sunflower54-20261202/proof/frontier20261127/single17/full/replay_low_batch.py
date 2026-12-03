"""Rebuild every 55/degree-seven root price and its orbit index."""
import json
from pathlib import Path

import replay_low
import low_first
from low_tableaux import represent
from first import autos

here = Path(__file__).resolve().parent
source = here / "LOW_PARTNER_JOINT55_ALIGNMENTS.log"
lines = source.read_text().splitlines()
assert (here / "SATURATED_JOINT55.log").read_bytes() == (here / "SATURATED_JOINT55_SECOND.log").read_bytes()
count, covered = 0, 0
maximum = None
for root in (0, 8, 2, 5, 1, 3, 10, 9):
    root_rows = tuple(map(int, (here.parent / f"first_{root}.txt").read_text().split()))
    permutations = autos(root_rows)
    recorded = json.loads((here / f"low_tableaux_{root}.json").read_text())
    n = sum(row.startswith(f"align 55 7 {root} ") for row in lines)
    assert sorted(i for orbit in recorded for i in orbit) == list(range(n))
    keys = set()
    for orbit in recorded:
        signatures = {represent(root, low_first.read_role(root, j, source), permutations) for j in orbit}
        assert len(signatures) == 1 and keys.isdisjoint(signatures)
        keys.update(signatures)
        j = orbit[0]
        site = low_first.read_role(root, j, source)[0]
        low_first.run(root, j, source)
        rec = json.loads((here / f"low_first_{root}_{site}_{j}.json").read_text())
        assert rec["den"] == 1000000 and rec["cost"] < 38 * rec["den"]
        maximum = rec["cost"] if maximum is None else max(maximum, rec["cost"])
        count += 1
        covered += len(orbit)
    print("independent secondary seven", root, n, len(keys), flush=True)
assert (count, covered) == (32, 218), (count, covered)
print("all exact upper numerators at most", maximum, "of required 38000000", "orbits", count, "alignments", covered)
