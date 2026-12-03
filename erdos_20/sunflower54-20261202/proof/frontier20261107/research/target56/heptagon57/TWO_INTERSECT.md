# The two-intersecting rank-four extremum equals eleven

Let F be a finite simple family of four-sets, pairwise meeting in at least two points, with no three distinct members having identical pairwise intersections. Then |F|≤11, with equality on eight points. The general rank-three classifications and intersecting four-set census do not enter this calculation.

## Direct counting proof

Fix a member R. Let D be the set of labels i in R for which there is another member Tᵢ=(R minus i)∪{xᵢ}. There is at most one such row per i, since three rows on the same triple would be a sunflower. Write t=|D|. Every other member meets R in precisely a pair I, and is I∪e for an exterior pair e. In each fixed pair class the exterior pairs intersect: two disjoint exterior pairs would give a sunflower together with R. No exterior point lies in three of these pairs, since the corresponding three rows would form a sunflower. An intersecting simple graph of maximum degree two has at most three edges, proving that each class has size at most three.

Consider any partition of R into complementary pairs I,J. When both classes are used, every exterior pair from I must equal every exterior pair from J, since the corresponding rows intersect in at least two points. Each class then has size one. Thus the sum of their sizes is always at most three. If I contains a point i of D, every exterior pair in its class must contain xᵢ to meet Tᵢ twice, and hence the class has size at most two. If both sides of the partition meet D, their combined size is at most two, including the case when one class is empty.

There are three partitions into complementary pairs. For t=0,1 none need have both sides meeting D. For t=2 exactly two do, and for t=3,4 all three do. Counting R, its t triple neighbors and these three pairs of classes gives respective total bounds 10,11,10,10,11. This proves the upper bound on arbitrary ground sets. It also proves that every row in an extremal eleven-member family has either one or four triple neighbors. The eleven-row witness below attains the upper bound.

## Independent finite verification

For nonempty F take an inclusion-minimal subfamily B with the same union. Each member of B has a private point in B. Delete one designated private point from each member. Distinct residual triples still meet in at least two points. A residual triple can occur at most twice since three copies with different private points give a sunflower in B.

Take two distinct residual triples, with common pair ab and union abcd. Every other triple either contains ab or, to meet both in two points, is acd or bcd. If either acd or bcd is present, every triple containing ab has its third point in cd. If neither is present all triples contain ab; three distinct such triples give a forbidden sunflower already in B. Thus in every case the distinct triples can be relabelled as some faces of one tetrahedron. This includes the case with just one triple. Its three-point support does not require a fourth ground point.

Every permutation of the tetrahedron faces is induced by a vertex permutation, so multiplicities, each one or two, may be sorted. There are 2+3+4+5=14 boards. Reinsert one distinct private label for every copy. This reconstructs B on its complete support, which also supports F. On each board enumerate all four-subsets of that support, discarding a row if it repeats a base row, meets it in fewer than two sites, or makes a sunflower with two base rows. Grow extensions amongst the remaining rows using the same tests with every previously selected row.

|Number of distinct faces|Sorted multiplicities|Largest completion on each board in that order|
|---:|---|---|
|1|1, 2|1, 5|
|2|11, 12, 22|9, 10, 11|
|3|111, 112, 122, 222|10, 11, 8, 8|
|4|1111, 1112, 1122, 1222, 2222|8, 8, 8, 8, 8|

[two_intersect.py](two_intersect.py) constructs the boards and computes all entries. Independently, [TwoIntersect.lean](TwoIntersect.lean) constructs the candidate pools directly from the fourteen literal boards; it proves a general search-completeness lemma and verifies that no legal ordered extension can reach twelve. It also checks a concrete eleven-row lower witness, given by the eight-site masks 23, 39, 75, 139, 58, 46, 30, 57, 45, 29, 51. The Lean 4.26.0 upper check depends on propext and Quot.sound; the witness check uses propext. The private-point classification and the translation of an arbitrary family to an ordered selection on one of the boards are the ordinary argument above.

For any row R in a three-sunflower-free family its disjoint neighborhood H is intersecting. If |H|≥12, two members A,B of H meet in exactly one point. This is applicable to every row of a hypothetical 57-member family since each has at least 13 disjoint mates. The argument also applies at every other cardinality whenever that row has at least 12 disjoint mates.
