# A degree-seventeen point forces all other degrees to be at most fifteen

Let F be a finite family of at least 55 distinct four-element sets, on arbitrary support, with no three distinct members having equal pairwise intersections. If a point has degree exactly seventeen, every other point of F has degree at most fifteen. This is an ordinary computer-assisted structural theorem relative to the previously verified rank-three catalogue, high-point and intersecting-subfamily bounds. Its numerical predicates and orbit counts are finite; outsider rows can use arbitrarily many unnamed points.

By the [uniqueness of a site of degree at least seventeen](../ONE_HIGH_POINT.md), it suffices to exclude a second point of degree exactly sixteen. If the two points occur together, the [cooccurring-pair theorem](CO_OCCURRING.md) gives a contradiction. For a pair occurring in no common row, fix the complete sixteen-link and enumerate every placement of the complete seventeen-link. The latter always splits into two components of size six or seven, one of which is P9 or P10 on six points. The thirty-seven physical sixteen-link types include three connected shapes and two additional types with an eight- or nine-site component. Fixing the sixteen-link treats these five without any deletion or approximation. [Five exceptional types](FIVE_EXCEPTIONAL_TYPES.md)

For a relative placement, only traces on the union of the two link supports can affect intersections with the forced rows. For a p-triple A and q-triple B the trace T of an outsider is impossible when it contains A∩B and avoids A△B. Empty traces are excluded throughout. A trace of size four allows at most one member. A trace of smaller positive size has fibre at most the corresponding rank-degree cap 20,6,2 minus the already forced rows through it. The roots together occupy 33 rows, leaving at least 22 outsiders necessary to reach 55.

The 37×11 type pairs cover 14,283,725 relative support boards, 167,413,937,040 orientations, and 47,596,923,088 board traces, counting repetition across separate pairs of types. The elementary maximum is 29 outsiders before the stronger restrictions. Only the nine cells below can admit at least 22. Their 11,574 surviving orientations all receive strict nonnegative-integer price certificates, using the same incidence and intersecting subfamily principles as the cooccurrence proof. The two degree columns refer to zero-indexed physical type IDs in the previous unrestricted rank-three census.

| Sixteen-link type | Seventeen-link type | Elementary outsider upper bound | Priced orientations |
|---:|---:|---:|---:|
| 0 | 0 | 24 | 169 |
| 0 | 8 | 22 | 28 |
| 1 | 0 | 22 | 120 |
| 2 | 0 | 22 | 60 |
| 5 | 0 | 23 | 84 |
| 5 | 8 | 23 | 16 |
| 16 | 0 | 22 | 3 |
| 25 | 0 | 29 | 8,772 |
| 25 | 8 | 29 | 2,322 |

The [support generator](domains.py) uses bounded partial permutations of actual triples and quotient colorings by literal automorphisms. The [noncooccurrence verifier](replay_outside.py) validates every permutation, compares the sum of orbit cardinalities to labeled multinomial counts, compares both numerical projections, reconstructs all expensive traces from the concrete stars, and verifies the integer price sums. The primary [two-component census](../nonadjacent17/multi.cpp) projects onto the mobile supports. The [independent whole-first-support census](../nonadjacent17/multi_replay.cpp) projects onto the fixed sixteen-link and corrects for fresh sites. Its optional [six-site preliminary test](early_left.hpp) retains all traces passing at least one P9 orientation. This is exact because each P9 is a P10 with a single face omitted. The full second-component test is subsequently performed. The [joint checkpoint](checkpoint.py) joins the complete cooccurrence and noncooccurrence receipts under `--full`. [Final all-domain receipt](checkpoint.log)

**Consequence at size 56.** If F has 56 members and a point of degree at least seventeen, every other point has degree at most fifteen. The previous [size-56 bound on maximum point degree](../../../frontier20261120_push/boards56/NO_NINETEEN_56.md) leaves only 17 or 18. For degree eighteen, suppose another point has degree sixteen. Since 18>16, there is a member through the eighteen-site avoiding the sixteen-site. Removing it yields 55 rows with degrees exactly seventeen and sixteen, contradicting the new theorem. Larger second degrees are already excluded by high-point uniqueness. At size 55 the same deletion would leave only 54 rows, outside the hypothesis.

The unrestricted family-size upper bound remains the [separate bound of 56](../../../frontier20261120_push/UPPER56.md). Families with a single high-degree point and families of lower maximum degree still require analysis. The complete finite proof is checked by ordinary integer programs.
