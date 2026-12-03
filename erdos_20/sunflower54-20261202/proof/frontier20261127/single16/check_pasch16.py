"""At an eight-link, count disjoint Pasch components avoiding the unique sixteen."""
from pathlib import Path
import json
from low_marks import K8

here = Path(__file__).resolve().parent
data = json.loads((here.parent / 'low4/hereditary56_16_histograms.json').read_text())
for h in range(3):
    retained = set()
    for idx, entries in data.items():
        unseen = set(K8[int(idx)])
        components = []
        while unseen:
            rows = [unseen.pop()]
            support = rows[0]
            for row in rows:
                for other in sorted(unseen):
                    if row & other:
                        rows.append(other)
                        unseen.remove(other)
                        support |= other
            if (len(rows) == 4 and support.bit_count() == 6
                    and all(sum(bool(r & (1 << i)) for r in rows) == 2
                            for i in range(support.bit_length()) if support >> i & 1)
                    and all((r & s).bit_count() == 1 for r in rows for s in rows if r != s)):
                components.append(support)
        for peak, histogram, count in entries:
            assert count > 0
            minimum = 2 * sum(not (peak & c) for c in components)
            if minimum <= histogram[7] <= h:
                retained.add(int(idx))
    print(h, sorted(retained))
    if h < 2:
        assert not retained
