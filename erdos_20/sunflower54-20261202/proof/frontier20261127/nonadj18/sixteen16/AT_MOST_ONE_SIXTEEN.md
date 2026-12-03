# At most one point of degree at least sixteen

Let $F$ be a finite simple family of four-element sets with no three-petal sunflower, including sunflowers with an empty core. If $|F|$ is at least 55, at most one point belongs to sixteen or more members. The ground set is arbitrary.

The earlier [exclusion of unequal high degrees](../sixteen_high/HIGH_WITH_SIXTEEN.md) covers every pair with both degrees at least sixteen and one degree at least seventeen. It suffices to take two roots of degree exactly sixteen. The complete physical rank-three catalogue has 37 possible link types, hence 703 unordered pairs allowing repetitions. Fix the two full stars before counting the rows outside them. For positive root codegree $k$, the outside requires at least $55-(32-k)=23+k$ rows. The zero-codegree domain uses the separate [complete all-pairs certificate](ALL_NONADJACENT.log).

For positive codegree the two marked rooted link graphs must agree. Matching the two graphs identifies their vertices. Enumerating the residual intersections of the two supports covers all placements up to their stabilizers and permits arbitrary unnamed sites. If a row avoids both roots, its trace on the fixed named points must pass the two-row sunflower tests. A trace of four fixed points has capacity one. The other traces are bounded by point, pair and triple capacities and by costs of shadows in the forced stars. An outsider disjoint from the whole named board would force every pair of exclusive rows to intersect. With shared rows included, this would make the union of the two stars an intersecting family of size greater than twenty. The [chart geometry](PAIR_GEOMETRY.md) includes the corresponding matching bound for arbitrary pairs of stars.

| Positive-codegree domain | Coverage |
| --- | --- |
| At least one of 32 split catalogue types | 688 type pairs, 2,049 marked roles, 538,743 boards, 367,414,532 placements and 5,694,000 exceptional placements requiring refined bounds. Independent integer covers close 5,688,395. Checking rational separating coefficients by integer multiplication closes the final 5,605. [Chart replay](all_chart_replay.log) |
| Both types among 0, 1, 29, 32 and 36 | 15 pairs. Four have incompatible marked graphs. Two use the long-mark projection. Three use a shared five-cycle, with 12,874, 34,251 and 105,772 charts. Six use twin-class overlap matrices. [Graph check](graph_check.log) · [Long marks](long_marks/all_charts.log) · [Five-cycle certificates](fast_five.log) · [Matrix coverage](twin_mass.log) |
| Reconciliation across physical pairs | The [index checker](branch_checkpoint.py), invoked with `--full`, requires every positive-codegree pair and the complete zero-codegree receipt. [Result for all 703 pairs](ALL_PAIRS.log) |

All point and pair statements here use ordinary computer-assisted proofs. They strengthen restrictions on potential 55-row families without determining whether any such family exists.
