# At most fourteen rows may overlap a given row in two or more sites

Suppose a simple four-uniform sunflower-free family F has size 57. For each R in F let P(R) consist of R and every other member meeting R in at least two sites. Then |P(R)|≤14. This is an ordinary finite consequence of the [57-family foundations](POINT_ROW.md), the [eighteen-site reduction](../density/SUPPORT_EIGHTEEN.md), and the [exceptional sixteen-link exclusion](R16.md).

## Covering every rooted neighborhood

The four sites of R are labelled 0,1,2,3. At corner i its complete link gives a token (point degree, sorted triple of 4h_j+e_ij), with h and e as in the [row census](POINT_ROW.md). Read all 93,552 admissible unordered rows. Drop any row with two degree-sixteen sites. The four h-lists jointly record each marked h three times, and their e-lists record each exact pair fibre twice. Hence |P(R)| is one plus these two corrected sums. This gives maximum 19, with the number of token multisets at sizes 19,18,17,16 equal to 4,21,114,490.

For each multiset enumerate every relabelling of the four corners and every compatible labelled binary h and six-entry e in {0,1,2,3}. Orders identified at this point differ only by a permutation preserving the h and e data. In the exact fibre of pair ij the exterior parts are two-sets. Distinct ones meet, since a disjoint pair would complete a sunflower with R. Two such edges have a distinguished common vertex. Three form a triangle, because a star of three would itself form a sunflower. For each pair record its set of exterior vertices and, for two edges, also the center. An occupied triple fibre records its one exterior point. These attributes reconstruct every row meeting R in at least two points.

Read each possible complete triple link of its specified degree and each marked triple with all six orders of its sites. Extract its incident attributes. On joining two corners, vertices with the same restrictions to the common attributes may match in all possible multiplicities. Pad by zero membership columns to fourteen available exterior sites; enumerate every nonnegative table with the two sets of prescribed multiplicities. Joining all four corners and testing every sunflower on the reconstructed rows covers every realizable rooted configuration. The number of marked cases before completion screening, up to exterior relabelling and the stated symmetries, is 20, 102, 304 and 1,245 respectively. [Generator and explicit reconstruction](overlap_cases.py) · [Column joining](dense_row.py)

## Exact completion test

If the fixed rows contain ten pairwise two-intersecting rows, apply the [previous ten-row theorem](../../frontier20261107/research/target56/mitchell_next/ten/TEN_AND_GRID.md). Otherwise each new row meets R in at most one site. Project it onto the full used support of the marked configuration. The number of realizations of a trace of size k is bounded by the binomial count on the remaining sites, as well as the point, pair, and triple capacities. Reject traces that make a sunflower with two fixed members. Impose the four prescribed degrees, minimum six at every used fixed site, the unique degree-sixteen condition, exact intersection fibres, 13–20 disjoint neighbors, the point and triple union bounds, and the earlier row-sum inequalities. Each fixed row has overlap total at most the current threshold by descending induction, starting from nineteen. The integer verifier checks nonnegative linear combinations of these constraints and charges all positive residuals at their full variable capacities. A strict Farkas inequality certifies infeasibility. A cardinality certificate must round down below 57. A printed negative sentinel indicates infeasibility.

| Neighborhood size | Fixed cases | Ten-row exclusion | Signed price exclusion | Still open |
|---:|---:|---:|---:|---:|
| 19 | 20 | 8 | 12 | 0 |
| 18 | 102 | 52 | 50 | 0 |
| 17 | 304 | 194 | 110 | 0 |
| 16 | 1,245 | 843 | 402 | 0 |

[Completion model](dense_complete.py) · [Certificate replay](overlap_price.py) · [Independent enumeration of the nineteen-case layer using nine degree assignments](dense_price_replay.log) · [Eighteen](overlap_replay_18.log) · [Seventeen](overlap_replay_17.log) · [Sixteen](overlap_replay_16.log)

## Nine pairwise two-intersecting rows

Of the eight nine-row types only types 3 and 6 still require work when testing existence in a 57-family. Their cases containing a disjoint exterior row have already been excluded, as have all no-anchor cases with an additional selected internal four-set. In the remaining case impose 14≤|P(Q)|≤15 for each of the nine rows Q. The [four full star projection equations](../dense/wholelinks.py) and these bounds give strict integer infeasibility in each type. Accordingly at least one of any nine such members has |P(Q)|≤13. [Two terminal systems](../dense/overlap_nine.py) · [Integer replays](../dense/capnine_replay.log)

Select a maximum linear subfamily minimizing the sum of its closed neighborhood sizes. Its private rows at a selected R, including R itself, are mutually two-intersecting. Replacing R by any one private row preserves linearity and size, so |P(R)| is at most the smallest neighborhood size among those private rows. In particular nine private rows give |P(R)|≤13. These are restrictions on possible 57-member families.

## Removing the size-fifteen layer

There are 1,885 token multisets at size fifteen. Recovering ordered compatible h, e and degrees yields 1,919 marked templates, then 4,419 actual marked configurations. A ten-row clique is already present in 2,489 cases; the initial integral trace price excludes 1,912 more. For each of the remaining 18 configurations complete one of the four corner stars. In each degree-classified triple link, choose a marked triple and a bijection from it to the three other sites of the root. Every already named exterior vertex has an eight- or higher-bit membership record for the marked pair and triple fibres. Restrict that record to the chosen corner. Match all nonzero record classes by arbitrary bijections. A zero-record exterior template vertex may use any available named site with zero record, or the next new label. The first-appearance rule is complete under permutations of unnamed sites. As each residual triple is assigned, check the new literal four-set against pairs of preceding rows. The resulting additional rows are the entire singleton fibre at the chosen corner. Every real extension supplies one of the generated lists.

Across the 18 residual roots there are 68 such completions, and reapplying the same integer trace bounds to each leaves zero. The replayer reconstructs the full lists before checking the signed bounds. This completes |P(R)|≤14 on every support. [All initial prices](overlap_price_15.json) · [Pointed corner embedding](overlap_stars.py) · [Model and comparison](overlap_corner_bound.py) · [Final replay](overlap_finish15_replay.log)

## Minimum linear size six

If the private part at R has nine members, the minimizing choice has |P(R)|≤13 by the nine-row argument above. If it has at most eight, |P(R)|≤14. Thus in all cases |P(R)|+|S(R)|≤22. Each of the 57 members is counted at least twice in the sum, either by two neighborhoods of marked members or by its one neighborhood and its private membership. Hence 114≤22k, giving k≥6. Together with the inherited seven upper and the sixteen-site exclusion, k is exactly 6 on sixteen sites and belongs to {6,7} on seventeen or eighteen sites. In particular any simple four-uniform sunflower-free family with no six-member linear subfamily has at most 56 members, by trimming a putative larger family to 57. The Lean terminal proves the summation and integer implication from the explicit cap and coverage hypotheses. [Lean theorem](LinearSix.lean) · [Axioms](linear_six_lean.log)

## Extension inside any induced subfamily

Let Y be an arbitrary subfamily of a 57-member obstruction, and let k be the maximum size of a linear subfamily of Y. Choose one minimizing the sum of its neighborhood sizes computed inside Y. Every member of Y belongs to a selected neighborhood. The private rows at any selected member are mutually two-intersecting, since two linear-compatible private rows would increase k by replacing that member. The selected member can be replaced by any single private row, so its neighborhood in Y is smallest among its private rows. If there are nine private rows, at least one has global neighborhood at most thirteen and hence neighborhood at most thirteen inside Y. With at most eight private rows the bound fourteen applies directly. The same double count now gives **|Y| ≤ 11k**.

In particular a linear marked set B can be extended to a linear family of size at least |B| + ⌈(57−|⋃_{R∈B} P(R)|)/11⌉. Indeed every row outside that union is compatible with all of B. Every single member thus extends to a linear five, and every member with |P(R)|≤12 extends to a linear six. This is a hereditary extension statement about subfamilies of a hypothetical 57-family.
