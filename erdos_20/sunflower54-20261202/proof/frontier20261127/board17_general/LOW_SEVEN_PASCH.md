# Minimum degree eight at 56 members and maximum degree fourteen

Let F be any family of 56 distinct four-sets containing no ordinary three-petal sunflower. If all point degrees are at most fourteen, every point has degree at least **eight**. There is no support hypothesis. The [unrestricted three-cell bound of 62](THREE_CELLS_UNRESTRICTED.md) already excludes degrees at most six. The present argument uses all 200 possible degree-fourteen links; it makes no assumption about which site has largest point weight.

Suppose p has degree seven. At any R through p, the residual triple meets the other six triples of the link in total L=2r+s sites with multiplicity. In the four-corner identity the nonnegative t counts rows other than R containing all three sites of R apart from p. The bound of 62 gives 14+42≥53+L+t. Thus L≤3. When L=3, each of R's three other sites has degree fourteen, t=0, and the sum of their singleton counts plus twice the size g of the disjoint neighborhood equals 62.

Among the 3,157 rank-three links of order seven, exactly three have maximum L at most three. They are roots 78, 469 and 2347. In each, four triples form a separate Pasch configuration on six sites. Each two of those triples meet in exactly one site, and each of the six sites occurs in exactly two triples. Each occupied site therefore has degree fourteen and each of the four corresponding rows obeys the preceding equality with t=0. [Explicit low-link component check](seventeen_low_pasches.py) · [Three possible root indices](seventeen_low_pasches.log)

Fix a high site x in the configuration. In its complete triple link p occurs in exactly two triples, which intersect only at p. For each of these two marked triples the other two sites, say y and z, cannot occur together in a third triple of the link at x, because t=0 for both marked rows. Enumerating all 200 physical fourteen-row links with these two conditions gives the following full list. The entries are the singleton-cell size u at x in that row and the two codegrees with y and z, in that order.

\[
(6,4,4),\ (8,3,3),\ (9,2,3),\ (9,3,2),\
(10,1,3),\ (10,2,2),\ (10,3,1).
\]

The [direct enumeration](direct_pasch_marks.py) uses literal intersections of triples. [Exact arithmetic table](direct_pasch_marks.log) · [Independent comparison of the complete marked pair graphs](pasch_roles.log)

At each of the four marked rows the equality quantity 62 requires g=20. The verified unrestricted three-color exclusions rule out all equality profiles at g=16,17,18,19; at g≤15 the sum is at most 30+2·15. [Names of all fourteen supporting unrestricted computations](seventeen_low_pasches.log)

The three singleton counts in each marked row must consequently total 22. If one is six, its codegrees with both other sites are four. The same codegree is measured at either endpoint, and the only local role admitting codegree four has singleton count six. Hence all three counts are six, totaling 18. If none is six every count is at least eight, totaling at least 24. This contradiction rules out degree seven.
