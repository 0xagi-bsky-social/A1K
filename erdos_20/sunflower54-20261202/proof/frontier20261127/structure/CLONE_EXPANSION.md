# Strict expansion of external clone blockers

For a point p let K be its link, and S a nonempty selection of its link triples. An exterior row C avoids p. It blocks a triple A of K if A is contained in C, or if some B in K distinct from A satisfies A∩B=A∩C=B∩C. Let N(S) consist of the distinct exterior rows that block at least one triple of S.

**Theorem.** In any ordinary sunflower-free family of N=55 or 56 four-sets, every such nonempty selection has

    |N(S)| ≥ |S| + N − 54.

Delete N(S) and give each selected triple a new copy with a private endpoint. The [clone augmentation theorem](../board17_general/PRIVATE_CLONE_MATCHING.md) proves that the resulting family has N+|S|−|N(S)| distinct four-sets and avoids sunflowers. At least one private point exists because S is nonempty and all new endpoints are fresh. If the resulting cardinality were at least 55, any 55 members retaining one clone would still have its private point, contradicting the [55-member private-point theorem](NO_PRIVATE55.md). The stated inequality follows. Consequently, after deleting any N−54 exterior rows, the entire point star still admits an injective matching to its remaining blockers.

Whether C blocks A depends only on the trace of C on the union of K. For any proposed weighted list of exterior traces, group the weights by their blocker bitmask. A subset sum over masks disjoint from S gives exactly the mass outside N(S). This tests all nonempty root subsets in O(|K|2^|K|) arithmetic operations after computing the masks. [Predicate and subset transform](clone_hall_cuts.py) · [Literal checks](clone_hall_cuts.log)
