"""Score every pinned nine certificate using ordinary columns from the alternate catalogue."""
import json
from pathlib import Path
import sys

import replay_low
import pinned_nine

here=Path(__file__).resolve().parent
sys.argv.append("--price")
pinned_nine.main()
orbits=json.loads((here/"near_nine_9_orbits.json").read_text())
assert len(orbits)==67 and sorted(j for js in orbits for j in js)==list(range(610))
costs=[]
for case in range(len(orbits)):
    obj=json.loads((here/f"nine_pin_56_{case}.json").read_text())
    assert obj["den"]==1000000
    costs.append(obj["cost"])
print("second-catalogue orbit prices",len(costs),"largest",max(costs),"required",39000000,"open",[j for j,c in enumerate(costs) if c>=39000000])
