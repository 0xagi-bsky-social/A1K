"""Independently check the degree-inventory transitions in the two-high-point obstruction."""
import json
from pathlib import Path
from itertools import combinations_with_replacement
p=Path(__file__).resolve().parent
ledger=json.loads((p/'coverage18_e544.json').read_text())
inventory=json.loads((p.parent/'one14/degree_inventory.json').read_text())
surv={tuple(v for d,n in enumerate(inventory[i][1],2) for v in [d]*n) for i in ledger['remaining']}
assert len(surv)>0 and all(len(ds)==18 and ds.count(14)==1 and sum(ds)==220 and ds.count(8)>=1 for ds in surv)
local=json.loads((p/'h62/number_high56_verified.json').read_text());assert local['6']['admissible']==0 and local['7']['required_marked_points']==9 and local['8']['required_marked_points']==4
degree_lists=[];trans=[]
for ordinary in combinations_with_replacement(range(9,14),16):
    if sum(ordinary)+28!=224:continue
    degree_lists.append(ordinary)
    for triple in set(combinations_with_replacement(set(ordinary),3)):
        if any(triple.count(x)>ordinary.count(x) for x in triple):continue
        after=list(ordinary)
        for x in triple:after.remove(x)
        after+=list(x-1 for x in triple)+[13,14]
        if tuple(sorted(after)) in surv:
            assert 9 in triple
            trans.append([ordinary,triple])
result={'surviving_55_eighteen_inventories':sorted(ledger['remaining']),'original_56_degree_lists':len(degree_lists),'valid_high_row_delete_transitions':len(trans),
        'min_old_nine_per_surviving_deleted_row':min(t.count(9) for o,t in trans),'max_old_nines':max(o.count(9) for o in degree_lists),'old_nine_incidences':9*max(o.count(9) for o in degree_lists),'distinct_rows_through_one_high':28}
assert result['old_nine_incidences']<28
(p/'h62/deletion56_two_high.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
