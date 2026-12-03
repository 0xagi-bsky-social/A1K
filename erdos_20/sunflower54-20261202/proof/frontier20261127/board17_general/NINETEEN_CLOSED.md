# No 56-member family with maximum point degree fourteen uses nineteen sites

In every 56-member three-petal-sunflower-free family of four-sets with maximum point degree at most fourteen, the minimum positive point degree is at least four and the support has at most eighteen points. A family of this size and point-degree cap already has minimum degree at least three and support at most nineteen. Every candidate on precisely nineteen points has a point of degree three by the separate [84-case minimum-four exclusion](NINETEEN_MINIMUM_THREE.md). It remains to exclude a point of degree three on any of these boards.

## An exact row identity

Fix a row R with points p,a,b,c and write d for the degree of p. Let r and s count other rows that contain p and respectively meet R in three or two places. Let t count rows that avoid p and meet R in three places. Let g count rows disjoint from R. For each high corner x in a,b,c let u(x) count the rows meeting R only at x. For a family of size n the following identity holds.

\[
2r+s+t+2n+3=2d+\sum_{x\in\{a,b,c\}}\bigl(d(x)+u(x)\bigr)+2g .
\]

Each row contributes equally to the two sides by its trace on R; the three-unit term counts the distinguished row, the unique row containing all four sites. The membership-trace identity and its degree-three consequences pass Lean 4.26.0 on arbitrary lists, with the unique full trace recorded explicitly. [Lean declarations](FourCornerTrace.lean) · [Axiom output](four_corner_lean.log)

The rows at x meeting R in x alone give, after removing x, a family of intersecting triples. Two disjoint residual triples would give a sunflower with R, and three residual triples forming a sunflower would remain a sunflower after x is restored. Each such family has size at most ten. A fresh enumeration builds every intersecting sunflower-free triple system one triple at a time, allowing the new triple up to two new sites because it must meet an existing triple, and canonicalizes within point-degree and incident-degree classes. The numbers of isomorphism classes at sizes 7, 8, 9 and 10 are 8, 3, 1 and 1, respectively. Size eleven has no extension. [Independent construction](independent_intersecting_triples.py) · [Numbers and agreement with the prior catalogue](independent_intersecting.log)

With n=56, d=3 and d(x)≤14, the identity implies g≥19. The prior disjoint-neighborhood theorem bounds g by twenty. If g=19 then the three singleton cell sizes total at least 29; if g=20 they total at least 27. In decreasing order one may therefore retain cells of sizes (10,10,9) when g=19, or one of (10,10,7), (10,9,8), (9,9,9) when g=20. Every original row outside these three subsystems and their disjoint neighborhood may now be omitted for a necessary test.

## The three singleton cells and the disjoint neighborhood

The complement of R has at most fifteen occupied sites. Call the three chosen triple systems A,B,C. One triple from each system must avoid a sunflower, since the three deleted corner labels were distinct. The g four-sets H disjoint from R must be intersecting. Each must avoid a sunflower when paired with two triples from different singleton cells. Any two of H and any member of one singleton cell must also avoid a sunflower after restoring its corner label. Every selected row has at most twenty disjoint partners even after restoring the remainder of the family. The sum of occupancies at each exterior site is at most fourteen, and a site is in at most eleven rows of H by the [large-neighborhood degree bound](ELEVEN_IN_NINETEEN.md).

For the first enumeration fix a representative A, choose the overlap of the support of B with A, and assign the other sites of B the first unused labels. Quotient by actual bijections preserving A. Assign each site of C in decreasing degree order, allowing all used labels and the first unused one and checking each complete triple immediately against A and B. Equal embeddings of C give the same three-cell system. Screen potential members of H against the actual colored triples. Among the resulting three-cell configurations, every triple of pairwise support overlap sizes, in increasing order, equals (0,0,6). The counts below give the configurations left after the first screening and the number admitting the required disjoint neighborhood.

| Sizes of singleton cells | Disjoint rows required | Configurations entering final test | Configurations extending |
|---|---:|---:|---:|
| 10, 10, 9 | 19 | 241 | 0 |
| 10, 10, 7 | 20 | 2,888 | 0 |
| 10, 9, 8 | 20 | 10,803 | 0 |
| 9, 9, 9 | 20 | 2,403 | 0 |

A possible member of H is discarded if it already misses too many restored rows. A fixed singleton row with k disjoint partners among the fixed colored rows must hit at least g+k−20 of H. A feasible H must also be a clique in the graph joining intersecting candidate four-sets which make no sunflower with any fixed singleton. In the remaining cases a proper coloring of this graph already used fewer than g colors. All completed decision searches stopped at the root. [Color embeddings and first screening](singleton_cores.cpp) · [Intersection and coloring checker](singleton_extension.cpp) · [All four final counts](singleton_extension_totals.log)

A second construction starts from the independently generated intersecting triple catalogue. It chooses the six- or seven-point support of each further system and embeds its entire labeled edge set into that support. It restores all four actual coordinates of R when checking sunflower predicates. Its only local numerical caps are the maximum point degree fourteen and the maximum of twenty disjoint partners. It discards one presentation as equivalent to another only after building a canonical form under actual point permutations. In the same table order it examined 360, 7,440, 19,620 and 3,600 presentations. Every presentation was excluded, and its maximum clique search depth was zero. [Independent support enumeration and restored predicate](singleton_independent.cpp) · [Four disaggregated outcomes](singleton_independent_totals.log)

This is an ordinary finite proof relative to the cited support and neighborhood reductions. Its row identity has a separate Lean verification. It leaves the unrestricted size-55 question open.
