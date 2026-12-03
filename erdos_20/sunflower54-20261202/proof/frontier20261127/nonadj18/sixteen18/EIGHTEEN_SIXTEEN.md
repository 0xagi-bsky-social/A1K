# A degree-eighteen point forces all other degrees to be at most fifteen

Let F be a finite family of distinct four-sets without three distinct members having equal pairwise intersections. If |F|≥55 and some point p has degree exactly eighteen, every other point has degree at most fifteen. The earlier [high-point uniqueness result](../ONE_HIGH_POINT.md) bounds every other degree by sixteen; the new part excludes degree sixteen.

When a sixteen-site q never occurs in the same row as p, delete one p-row and inherit the unconditional outsider bounds from all resulting seventeen-link types. The outsider count is unchanged. Exactly one of 148 sixteen/eighteen link pairs needs an additional direct computation. That case has at most twenty outsiders. The two stars contain 34 members, so every such family has at most 54 rows, independent of any near-extremal assumption. [Deletion theorem and the remaining case](UNSHARED.md)

If p and q occur together, mark their shared graph in their complete rank-three links. Fix the full sixteen-link and move the two components of the eighteen-link. The 37 sixteen-link types and four eighteen-link types give 433 compatible marked-role pairs, 80,096 relative support boards and 5,380,518 oriented layouts. For codegree k the force set has 34−k members, and a 55-member family would need at least 21+k outsiders. The elementary unconditional trace-fibre bound leaves 122,228 layouts at or above the threshold. The following exact inequalities close them.

| Stage | Layouts excluded |
|---|---:|
| Disjointness from a fixed row or ordinary point incidence | 117,777 |
| Pair and triple incidence, degree at most sixteen, and intersecting cliques | 4,365 |
| Nonnegative integer prices in rational units | 86 |

The remaining ordinary sites have degree at most sixteen by the previously proved uniqueness theorem. The intersecting-subfamily cap is twenty for a family of size at least 55. Pairwise guaranteed intersection on traces uses either intersection on the board itself or a fixed row disjoint from both traces, since three pairwise-disjoint members are prohibited. A clique of outsider traces may be supplemented by a clique of concrete forced rows meeting every member. The argument allows arbitrary extra ground points outside the board. [Common incidence reductions](../sixteen17/CO_OCCURRING.md)

The support and orientation checker runs independently on the 37 whole sixteen-links, with explicit automorphisms and multinomial orbit weights. A separate complete numerical traversal projects onto the fixed support, corrects for fresh sites, and checks the direct upper maximum on every marked-role pair. It also verifies each integer cover by trace, incidence, and fixed clique. Every fractionally priced exception is checked by reconstructing the entire model in standard Python and using exact arithmetic. [Chart coverage](chart_replay.log) · [Last 86 price checks](rational_replay.log) · [Consolidated checkpoint](checkpoint18.py)

The theorem also applies at size 55, where deleting a row and citing the size-55 seventeen/sixteen exclusion alone would leave the hypothesis unavailable. Families with maximum degree at most sixteen and families with a single higher-degree point still require direct analysis to improve the family-size bound.
