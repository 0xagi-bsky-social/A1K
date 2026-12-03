# Two noncooccurring points of degree eighteen

Let F be a finite family of distinct four-element sets with no three distinct members with equal pairwise intersections. The ground set is arbitrary. If p and q have degree eighteen and no member contains both, then |F| ≤ 49. If either of the two links contains the seven-point Q8 component then |F| ≤ 45. These are computer-assisted ordinary implications using the complete rank-three catalogue. They have been replayed by integer enumeration and have no end-to-end Lean certificate here.

## Reduction and bounds

The complete link of each anchor is a sunflower-free triple family. The inherited unrestricted rank-three catalogue, obtained by canonical augmentation, lists four types of size eighteen and eleven of size seventeen. Its independent comparison is in [catalogue_replay.log](../../frontier20261120_push/next/catalogue_replay.log). Physical representatives are in the [rank-three input directory](../../frontier20261120_push/next/nine/). Degree bounds for a fixed singleton, pair or triple in a four-set family are respectively 20, 6 and 2, by taking the link and using the extremal values for triples, pairs and singletons.

Name the two components of the size-eighteen link according to the following ordered pairs.

| Type | First component | Second component |
|---|---|---|
| 0 | P9 | P9 |
| 1 | P10 | P8a |
| 2 | P10 | P8b |
| 3 | P10 | Q8 |

A relative support is specified by assigning each site in the first star's link to one of three classes. These are the sites in the first component of the second star, those in its second component, and all other sites. Unassigned positions of the two components of the second star receive distinct fresh labels. Each permitted orientation of each second-star component on its assigned sites is considered. Automorphisms of the first components and exchange of equal components of the first star preserve the problem. The identity of the two anchors prevents either from being a site of the opposite link. This construction leaves the complement of the two supports unrestricted.

Write U for the union of the two links' supports. For an outsider R avoiding both anchors, put T = R ∩ U. For triples A, B of the first and second link, respectively, the three rows consisting of R, the p-row over A, and the q-row over B are forbidden exactly when A ∩ B = A ∩ T = B ∩ T. For every orientation pair discard traces that produce such an equality. All feasible traces have at least one site. For a remaining trace of size four there is at most one row with that trace. For trace size k from one to three, bound its fibre by the positive part of the rank-degree cap for k minus the number of forced rows containing T. Sum over feasible traces. This is an upper bound even when some forced rows of a tested orientation already conflict. The star rows themselves number 36.

| Source type | Target 0 | Target 1 | Target 2 | Target 3 |
|---|---:|---:|---:|---:|
| 0 | 13 | 13 | 13 | 8 |
| 1 |  | 13 | 13 | 8 |
| 2 |  |  | 13 | 9 |
| 3 |  |  |  | 9 |

Entries bound the outsiders and make no attainability claim. Symmetry supplies the lower triangle.

## Reproduction and cross-checks

Run from this directory. The source generator is [supports.py](supports.py). After generating the inputs, invoke [catalogue_domains.py](catalogue_domains.py) with `--weights`. It compares each component's full permutation orbit to the physically enumerated complete rank-three catalogue. For every ordered pair of intersection counts with the target components, the sum of the orbit cardinalities equals the multinomial number of labeled assignments, and no pair of colors in a common orbit is counted twice. Its output is [orbit_coverage.log](orbit_coverage.log).

Compile [nonadj.cpp](nonadj.cpp) and [replay.cpp](replay.cpp) with a C++20 compiler and optimization. For each pair `0 ≤ a ≤ b ≤ 3`, run the first checker with arguments `a b 0 999999` and the second with `a b`. The first checker projects the fixed eighteen triples onto each component of the second link and precomputes forbidden faces through local three-way intersections. The second projects each potential face of the second link onto the entire first link, tests equality there and then corrects for sites outside that link. It computes fibre charges directly against the reconstructed faces. The counters in the corresponding `result_a_b.log` and `replay_a_b.log` files agree. Over ten unordered type pairs the algorithms traversed 110,356 relative support boards, 444,668,400 orientation pairs and 368,542,885 board traces. All calculations used integer sets, intersection masks and counting.
