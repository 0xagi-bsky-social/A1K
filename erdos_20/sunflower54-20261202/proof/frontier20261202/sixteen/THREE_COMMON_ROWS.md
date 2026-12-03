# A compulsory second center sharing three rows

Let a family of 55 distinct four-sets contain no three-member sunflower and use eighteen points. Suppose its maximum point degree is sixteen. Its unique point of degree sixteen has a neighbor of degree at least twelve such that both points occur in at least three members. This statement is a necessary condition for an unexcluded 55-member family in this sector.

Fix the link L of the degree-sixteen point p. Two of the 37 possible links, numbered 27 and 36, have already been wholly excluded. For each remaining link suppose every neighbor q with codegree at least three has degree at most eleven. Applying the literal three endpoint views of each p-row, then enforcing the total point degree and weight, directly eliminates 30 of the 35 possibilities. The five remaining roots have IDs 19, 29, 30, 32 and 33. [Projection procedure](row_consistency.py) · [All per-root outputs](high_donor_probe.log) · [Coverage of the two exceptional roots](order55_inventory.json)

For an outside row S missing p, define k(S) as the number of triples of L disjoint from S. Let u(S) bound its number of disjoint partners in the full family. Every additional outside mate must hit all k(S) of those triples. The outside mates must pairwise intersect, cannot make a sunflower with a p-row, and cannot contain a sunflower among themselves. An enumeration of that clique problem constructs the numerical bounds on u. The separate program checks the bounds again with a distinct recursion. [Construction](mate_caps.cpp) · [Independent clique computation](check_mates.cpp) · [Results for all roots](check_mates.log)

Let E denote the number of disjoint unordered pairs and W the aggregate point weight. Every actual solution satisfies W+12E=18480. There are 39 outside rows G. Counting from their ends gives 2E at most the sum over S in G of k(S)+u(S). Fractionally choose one site profile at each site and one eight-cell word at each p-row. They agree on the three shared sets of four cell counts. Use a variable between zero and one for each of the 2,380 outside four-sets. Their selection sums to 39, realizes the prescribed ordinary point degrees, and realizes the literal counts of every p-row exterior trace. Maximizing W plus six times the sum of k+u on this relaxation gives the following certified strict upper bounds. Each eliminates the indicated alternative.

| Root | Certified upper bound | Required value |
|---|---:|---:|
| 19 | 17922.0049 | 18480 |
| 30 | 18342.0003 | 18480 |
| 33 | 18164 | 18480 |

The integer dual verification evaluates the sparse products with arbitrary-precision integers and makes no optimization call. [Model and prices](outside_lp.py) · [Independent integer evaluation](verify_outside.py) · [Replay outputs](verify_outside.log)

For roots 29 and 32, assign each outside row to the class specified by k(S) and the number of its points outside the support of L. Introduce one variable per unordered pair of classes for the number of actual outside-outside disjoint pairs between them. For every class the number of incidences with outside disjoint pairs is at most the sum over its selected rows of u(S)−k(S). An internal class pair contributes twice. For either end of a pair of classes, its count also cannot exceed the sum of available partners of its selected members. Potential partners T must be disjoint from S and the subsets of L avoided by T and S must be disjoint. The exact expression for E becomes the sum of k over selected outside rows plus the new outside-outside pair counts. This gives the last two strict inequalities.

| Root | Classes | Unordered class pairs with a possible edge | Certified upper bound on W+12E |
|---|---:|---:|---:|
| 29 | 32 | 192 | 18083.583450 |
| 32 | 27 | 153 | 18339.846718 |

The pair variables are allowed fractional values between zero and their physical integer upper bounds. The proof uses the rounded equality and nonnegative inequality multipliers, with a direct maximization of every residual linear term over its variable interval. All arithmetic in the replay uses arbitrary-precision integers. [Pair-count model](mate_transport.py) · [Dual replay](verify_transport.py) · [Both results](verify_transport.log)

All five remaining alternatives contradict 18480. This establishes the claimed donor condition in the degree-sixteen, eighteen-point sector. Full root traversal still decides whether a family satisfying this condition can exist. [Full search receipts](order55_inventory.json)

## Strengthening from three common rows to four

In fact one can require at least four common rows. Roots 0, 2, 3, 4, 5, 6, 8, 25, 27, 28, 29, 30 and 36 have independent complete traversals at this stage. None of these exclusions uses the strengthened four-row condition. For the other 24 roots repeat the site-and-row projection test while restricting the degrees at all neighbors of codegree at least four to eleven. The row/degree calculation already gives a contradiction for roots 1, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 26 and 31. The remaining eight failures satisfy the two-end disjoint-pair relaxation. Arbitrary-precision evaluation of its dual gives the following strict bounds on W+12E. [Direct local checks](large_co.log) · [Root 31](remaining31.log) · [Eight integer replays](verify_four.log)

| Root | Certified upper bound |
|---|---:|
| 19 | 18153.304660 |
| 20 | 18255.852759 |
| 21 | 16904.485247 |
| 24 | 18180.900942 |
| 32 | 18339.846718 |
| 33 | 18029.342983 |
| 34 | 18195.412945 |
| 35 | 18314.172263 |

Each is below the required 18480. Consequently every hypothetical 55-row family in this sector admits a second point of degree at least twelve and codegree at least four with the unique sixteen-point.
