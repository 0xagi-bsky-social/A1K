# A degree-seventeen point excludes a connected degree-sixteen link

Let F contain at least 55 distinct four-element sets and no three members with equal pairwise intersections. On arbitrary support, if q has degree seventeen and a distinct point p has degree sixteen, the complete triple link at p is disconnected in its incidence graph. Connectivity here means that triples can be joined along a chain in which consecutive triples share a site. This statement uses the prior unrestricted rank-three catalogue of 37 size-sixteen types. Exactly three of them are connected. Their indices in the [physical catalogue](../../../frontier20261120_push/next/catalogue.py) are 29, 32 and 36; their supports have 13, 12 and 10 sites.

Fix the complete link at p and move the entire link of q. All eleven size-seventeen links consist of two components on six or seven points with a P9 or P10 component on six sites. Work on the union of the two complete link supports, allowing unrestricted outside points via outsider traces of sizes zero through four. When the anchors do not occur together, the usual mixed-pair trace calculation yields the following ceilings. The link at p need not itself split in two.

| Fixed connected type | Support size | Automorphism group order | Maximum outsiders if the two stars do not share a row | Total family upper bound in this case |
|---:|---:|---:|---:|---:|
| 29 | 13 | 288 | 8 | 41 |
| 32 | 12 | 576 | 7 | 40 |
| 36 | 10 | 288 | 7 | 40 |

A first calculation projects each p-only face onto each mobile component. Its independent replay projects each mobile face onto the entirety of the p-link. Both match for every one of the 33 type pairs. The support orbits are counted at the raw labeled level by explicit automorphism orbit weights and multinomial counts. No empty trace was possible. The trace arguments are the ones in [the two-seventeen noncooccurrence proof](../nonadjacent17/METHOD.md). [Independent noncooccurrence receipts](outside_replay_connected.log) · [Verifier](replay_outside.py)

If the anchors meet, mark q in the sixteen-link. Its incident faces minus q form a graph that must match the graph at the opposite marked point in the seventeen-link. The stabilizer used to restrict positions fixes the marked point and fixes all vertices of this common graph individually. All permutations of the mobile near component that induce the graph and all orientations of the mobile far component are covered. The two full stars force 33−k rows, where k is the common count. For any outsider only mixed pairs consisting of a p-only and q-only row can give a sunflower. Charge its surviving trace using the rank caps; apply the intersecting-subfamily cap of twenty at size 55 to every subfamily disjoint from a forced row, as well as to any family guaranteed to be pairwise intersecting. All 2,842 layouts that could admit order 55 under the initial rank-incidence bound have strict integer price certificates.

| Fixed connected type | Compatible marked-role pairs | Relative support boards | Oriented layouts | Second-stage certificates |
|---:|---:|---:|---:|---:|
| 29 | 11 | 13,244 | 3,263,256 | 1,024 |
| 32 | 8 | 842 | 77,664 | 366 |
| 36 | 4 | 148 | 15,048 | 1,452 |

The primary [fixed-link support generator](domains.py) and [marked-link generator](anchors.py) use the complete physical triples. The [independent verifier](independent.py) checks that every quotient permutation preserves all original triples and that every assignment is covered by orbit weight. It rederives admissible marked orientations by all permutations, tests traces by bit vectors, and checks every integer price cut against its force set. [Independent cooccurrence receipts](replay_exception.log)

This ordinary structural exclusion does not decide whether a family of order 55 exists.
