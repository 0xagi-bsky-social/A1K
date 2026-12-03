# The five exceptional sixteen-links in the presence of a seventeen-site

If a simple three-sunflower-free four-uniform family has at least 55 rows and a point of degree seventeen, no degree-sixteen point has any of the five following complete rank-three links. Three are the [connected links](CONNECTED_SIXTEEN.md) on 10, 12, or 13 sites. The other two are the disjoint union of P10 and a six-triple component of support eight or nine. In the ordinary rank-three catalogue of 37 sixteen-row types, these five have indices 36, 32, 29, 1, and 0 respectively. The support of the entire four-uniform family is unrestricted.

For the two disconnected types with a large component, fix the sixteen-link and move the seventeen-link. When the two points do not occur together, the complete second projection and labeled support-orbit replay covers all eleven choices for the seventeen-link. For type 0 it checks 3,124,931,040 layouts and 197 strict price certificates; for type 1 it checks 7,863,513,120 layouts and 120 certificates. [Noncooccurring replay](outside_replay_all.log) · [Verifier](replay_outside.py)

If the anchors occur together, their common pair-link graph determines which marked roles can coexist. The primary and independent complete enumerations give the following figures.

| Fixed sixteen-link | Compatible marked-role pairs | Relative support boards | Oriented layouts | Nontrivial strict integer bounds |
|---:|---:|---:|---:|---:|
| 0 (P10 plus nine-site six) | 19 | 17,824 | 5,405,874 | 51,332 |
| 1 (P10 plus eight-site six) | 36 | 28,484 | 8,457,000 | 122,580 |

The second checker projects all mobile triples onto the complete fixed star and corrects for their intersections outside that support. It reconstructs the first-stage upper bound on every surviving orientation and validates its integer prices. The independent orbit check verifies multinomial labeled counts for each support sector and all graph-compatible orientations. [Type 0 replay](checked_0.log) · [Type 1 replay](checked_1.log) · [Independent rooted support checks](chart_replay.log) · [Integer verifier](replay_core.cpp)

The simple constraints use disjointness from a fixed row or occurrence of an ordinary site. The stronger cover uses the already established [uniqueness of the point of degree at least seventeen](../ONE_HIGH_POINT.md), which gives a cap of sixteen on each ordinary site in this hypothetical configuration. It can also use upper bounds for pair and triple incidences and any group forced to be pairwise intersecting. Two outside rows are forced to intersect if they meet on the board or both avoid a single fixed member, because three pairwise-disjoint members are forbidden. Join a clique of such traces to mutually intersecting fixed rows meeting all its traces, and use the intersecting-subfamily cap twenty. No case of either exceptional type requires a fractional multiplier in the adjacent stage.
