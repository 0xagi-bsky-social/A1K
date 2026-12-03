# Points of degrees seventeen and sixteen cannot occur together at order 55

Let F be a finite family of distinct four-element sets, with no three distinct members having equal pairwise intersections. If |F|≥55 and distinct sites p,q have degrees sixteen and seventeen, then no member contains both. The proof allows arbitrary ground sets and imports the complete unrestricted rank-three catalogue and the intersecting-subfamily bound twenty at order at least 55.

Fix the full sixteen-link. For each marked q in it the triples through q, after removing q, give precisely the graph encoding the four-sets containing both anchors. In every possible seventeen-link mark p and match this graph exactly. Enumerate every orientation of its near component inducing the graph. Enumerate all placements of its remaining near sites and its far component in the fixed sixteen-support or on distinct fresh sites, and all orientations of the far component. This method also handles the three connected sixteen-links and the two having components of support eight or nine. The [physical support verification](check_charts.py) checks 37 complete fixed types. It verifies actual triple preservation for every permutation used and that the orbits cover all labeled support assignments at each pair of prescribed sizes. [All 37 orbit and orientation receipts](chart_replay.log)

There are 1,340 compatible pairs of marked roles, 229,562 support boards and 62,689,992 oriented layouts. At codegree k the two complete stars force 33−k members. The outsiders through neither anchor must contribute at least 22+k. For each potential outsider only its trace on the non-anchor support affects its intersections with a fixed row. Reject exactly the traces that would produce a sunflower with one p-only and one q-only row. Each four-site trace allows one actual row. For smaller nonempty traces bound the fibre by the corresponding rank capacity, minus all forced rows through the trace. The empty trace is excluded everywhere.

The elementary census leaves 1,178,496 candidate layouts. The subsequent stages give strict integer inequalities.

| Stage | Candidate layouts eliminated |
|---|---:|
| Forced-row disjointness or singleton-incidence integer covers | 1,138,783 |
| Degree cap 16, pair or triple incidence, and forced mutual intersection | 39,166 |
| Verified nonnegative prices in rational units | 547 |

The cap sixteen applies to every ordinary site because this family is already assumed to contain a seventeen-site and [at most one site can have degree at least seventeen](../ONE_HIGH_POINT.md). Any subfamily disjoint from a fixed member is intersecting, hence has at most twenty members. More generally, two outsider rows are forced to intersect when their traces intersect, or when they both avoid one fixed row. In the latter case disjoint outsiders would make three pairwise-disjoint members. A group of outsider traces forced to intersect pairwise can be joined to any clique of forced rows meeting each trace, yielding the cap twenty on their combined count.

The [independent core verifier](replay_core.cpp) projects the mobile faces onto the whole fixed support, corrects for the fresh-site intersections, and reproduces the exact elementary maximum and residual orientations on every board. It verifies 1,177,949 integer covers by their concrete tagged incidences, fixed-row disjointness constraints, and forced cliques. Its per-type receipts are `checked_0.log` through `checked_36.log`. For the remaining 547 cases, [check_last.py](check_last.py) reconstructs the entire list of trace fibres from the two actual links, recomputes all applicable capacities and guaranteed-intersection cliques, and verifies every rounded integer price by exact arithmetic. [All 547 residual prices](rational_replay.log) · [Joint checkpoint](checkpoint.py)

This is an ordinary computer-assisted implication. Disjoint stars of degrees seventeen and sixteen require a separate census.
