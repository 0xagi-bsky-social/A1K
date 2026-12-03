# Coincident rows at two degree-seventeen points

At least 55 four-sets in a simple three-sunflower-free family preclude distinct points p,q of degree seventeen. The [seventeen-site role census](roles.txt) marks each possible site in the eleven complete rank-three links of cardinality seventeen, up to each link's automorphism group. There are 53 marked roles. After requiring that the common-row graphs at p and q agree, unordered pairs of marked roles fall in the following domains.

| Codegree | Compatible unordered role pairs | Relative support boards | Oriented layouts | Layouts needing a stronger bound |
|---:|---:|---:|---:|---:|
| 1 | 6 | 10,399 | 2,890,044 | 0 |
| 2 | 4 | 282 | 9,576 | 2 |
| 3 | 30 | 968 | 64,404 | 182 |
| 4 | 105 | 2,752 | 372,636 | 3,921 |
| 5 | 123 | 4,222 | 2,375,928 | 82,740 |
| Total | 268 | 18,623 | 5,712,588 | 86,845 |

For a layout of codegree k the force set has 34−k members. The board supports are the union of all those rows except for the anchors. As in the [two degree-eighteen proof](../adjacent/UNIQUE_EIGHTEEN.md), a three-fold sunflower among an outsider and two forced rows can only use one p-only row and one q-only row. All outsider traces avoiding such sunflowers are counted, including traces of cardinality smaller than four whose corresponding rows may extend to arbitrary unlisted ground points. An empty trace is infeasible in every layout. Positive upper capacities use degree, codegree and triple-degree caps, the intersecting-subfamily cap twenty at order at least 55, and exact forced-row intersection incidence. A point of degree 19 or 20 would force every other point to have degree at most sixteen. Therefore the conditional singleton cap eighteen used by the price certificates is valid.

Generate [the domains](domains_pair.py), then compile [the first census](../adjacent/check.cpp) under C++20. Pass its four task fields from [tasks.txt](tasks.txt) followed by the two numbers 17 and 17. The raw results including every unresolved board and orientation are saved under each role pair as `results.log`. [fastpair.py](fastpair.py) constructs nonnegative integer prices for those survivors by greedy covers and exact integer verification of a rounded linear-program dual. [replay_pair.py](replay_pair.py) independently checks chart coverage and physical orientations, rebuilds allowed traces, checks all capacities by set intersections and forced-graph clique calculations, and verifies integer coverage and strict bounds. [First-phase domain sizes](domains.log) · [Secondary-generation log](fast.log) · [Independent replay](priority_replay.log)

A pair of degree-seventeen sites sharing no member is tested in a separate [noncooccurrence census](../nonadjacent17/compare.py).

The [joined independent receipts](join_replays.py) covered all 268 marked-role pairs, 18,623 boards and 86,845 exact price certificates. The [complete high-degree checkpoint](../high_point_checkpoint.log) includes both adjacent and noncooccurring cases.
