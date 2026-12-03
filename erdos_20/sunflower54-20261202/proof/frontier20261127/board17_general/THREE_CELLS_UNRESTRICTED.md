# A support-independent bound on three singleton intersection cells

Let a finite simple four-uniform set family have at least 55 members and no three distinct members with equal pairwise intersections. Fix any member R. Write g for its number of disjoint neighbors and u(a) for the number of other members meeting R in exactly its site a. For any three distinct sites a,b,c of R,

\[
u(a)+u(b)+u(c)+2g\le66 .
\]

There is no condition on the number of sites or the maximum point degree. The proof uses the ordinary prior [bound of twenty on all row disjointness degrees](../../frontier20261120_push/n56_shores/CENTERED_SHORES.md) and the [bound of eleven for point multiplicities inside a 19- or 20-row disjoint neighborhood](ELEVEN_IN_NINETEEN.md).

Each singleton cell is an intersecting sunflower-free triple system after deleting its common site. All such systems have size at most ten. At g≤18 this proves the assertion. At g=19 a violation gives subfamilies of sizes (10,10,9); at g=20 the minimal profiles are (10,10,7), (10,9,8), (9,9,9). The three selected triple families cannot contain a sunflower with one distinct-colored row from each family, including repeated triples from different colors, since their distinct restored corner sites then contribute only singleton incidences. The [complete independent one-triple extension catalogue](independent_intersecting.log) bounds the support of the first two systems by six each and the third by seven. Thus their union, U, occupies at most nineteen sites on any ground set. A direct unconditioned enumeration on nineteen labels gives maximum union size thirteen across the four profiles. In particular the independent second enumeration can place U on fifteen labels. Neither estimate restricts the other rows of the family. [Exhaustive color-core embeddings](rainbow_core.cpp) · [All support and overlap types](rainbow_core_totals.log)

For an H disjoint from R retain its trace T on U. The same trace can occur at most once when it has size four, and at most twice when it has size three. For a two-site trace the residual pairs form a sunflower-free graph. Its maximum degree and matching number are at most two. Every component is a path or a cycle, with at least one independent edge per three graph edges, so there are at most six edges. For shorter traces use the current neighborhood size cap of twenty.

To bound the simultaneous choices, expand each trace to that many labeled positions. Give every position with a nonempty exterior part the same formal extra label. For a pair of distinct positions above an identical three-site trace, temporarily remove that formal label from both. This is a relaxation of the true two-row tests against each restored singleton and against R. Two nonfull rows that share an exterior site automatically have a site absent from the third fixed row and present in both of them. Adding a shared exterior site to a pair that had disjoint exterior parts can only remove a possible sunflower. Distinct four-sets with identical three-site traces necessarily have distinct exterior labels; for that pair intersection comparisons depend on its trace alone. If one row is wholly on U, no outsider can belong to the intersection of the pair. A position alone is allowed only if it makes no sunflower with two fixed rows and has at most twenty disjoint partners among them.

An actual g-row neighborhood would then supply a g-clique of selected positions. Each point of U appears in at most eleven positions. Every fixed row with k already disjoint fixed partners must hit at least g+k−20 positions. The checker enumerates the four core domains, applies proper color upper bounds to the compatibility graph and branches when necessary. Real color-preserving point permutations witness memoized equivalences. Of the 360, 7,440, 19,620 and 3,600 second-enumeration presentations, none extends. The four maximum search depths in that order are 0, 0, 14 and 0. [Unrestricted trace enumeration](singleton_trace_hull.cpp) · [Four complete outcomes](trace_hull_totals.log)

For the fourth corner p, let r,s,t denote respectively the number of rows meeting R in three sites including p, two sites including p, or three sites avoiding p. The [four-corner identity](FourCornerTrace.lean) now implies, for a family of size n,

\[
2d(p)+d(a)+d(b)+d(c)\;\ge\;2n-63+2r+s+t.
\]

The ordinary finite classification supplies the 66 bound. The underlying trace identity has separate [Lean kernel output](four_corner_lean.log).

## The stronger 65 bound

For every row on any ground set the sum of the three singleton cell sizes plus twice the disjoint-neighborhood size is at most 65. To remove equality in the preceding 66 inequality, test (10,10,10) at 18 neighbors, (10,10,8) and (10,9,9) at 19, and (10,10,6), (10,9,7), (10,8,8), (9,9,8) at 20. The catalogue gives at most six, seven, and nine sites in the three systems, respectively, for these profiles; twenty-two sites cover their unrestricted joint placement. The search imposes no overall point-degree ceiling. For the 18-neighbor cases the per-site limit is simply the neighborhood size itself. All seven trace systems are infeasible. Consequently every corner satisfies \(2d(p)+d(a)+d(b)+d(c)\ge2n-62+2r+s+t\). [Placement and unrestricted trace checker](global_three.cpp) · [Seven complete runs](global65.log)

## The stronger 64 bound

The same inequality holds with right side 64. At 18, 19 and 20 disjoint neighbors the minimal triples that would violate 64 are precisely the nine profiles in the [eighteen-site computation](FOUR_SITE_DEGREE_EXCLUSION.md). The unrestricted computation places the three entire small systems on 22 labels, which covers their union without restricting the ambient ground set. All remaining ambient sites are represented by trace multiplicities as above. In the clique search every fixed row's missing hit demand must fit the number of still selectable positions. Summing the demands for any one color or for all three also cannot exceed the greatest corresponding coverage total among the required number of remaining positions. These are necessary inequalities on every true neighborhood. All nine tests return zero neighborhoods. The (10,8,7) case at 20 neighbors contains 246,028 three-color placements and requires maximum search depth two. [Unrestricted priced trace search](global_pruned.cpp) · [Nine outcomes](global64_work.log)

Every corner in a family of size n≥55 therefore satisfies \(2d(p)+d(a)+d(b)+d(c)\ge2n-61+2r+s+t\), with no ground-set or maximum-point-degree hypothesis.

## The stronger 63 bound

For every member R of a family of at least 55 and every choice of three of its four sites, the sum of those singleton-cell sizes plus twice its disjoint-neighborhood size is at most **63**, on any ground set. A violation would contain one of fourteen minimal three-color profiles. The independent small triple-system catalogue gives a sum of at most 22 for the three individual supporting sizes of every minimal profile. The core-embedding enumeration therefore covers them on 22 labels while still allowing arbitrary exterior sites in the disjoint neighborhood.

The two profiles (10,7,7) and (10,8,6) at 20 neighbors leave possible neighborhoods in the plain trace relaxation. To exclude them one may use the [complete bipartite obstruction](BICLIQUE_NEIGHBORHOOD.md). Its graph statement has a [Lean kernel check](biclique_light_lean.log). All saved exclusions also allow universal point, pair, and triple capacity cuts, where the fixed members are deducted before assigning additional rows. Among three projected neighborhood rows containing at most one row with exterior points, their pairwise intersection pattern is exactly their trace pattern. Thus those projected triples can also exclude genuine sunflowers.

The (8,8,8) case at 20 neighbors has 573,814 three-color presentations in the original placement procedure. The enhanced procedure removes 245,825 by the bipartite bound, 326,758 by trace count and 1,231 by fixed-row hit demands. A separate enumeration identifying normalized two-color placements, reordering equally sized colors by their physical types, visits 34,033 presentations and again finds none. All are excluded before the clique branches. For (10,8,6) the independent multiplicity-only search and the new bipartite search also both exclude all extensions. [Fourteen-profile exact receipt](threshold63_receipt.log) · [Unreduced 8,8,8 placement run](biclique_global_8_8_8_20.log) · [Additional orbit enumeration](orbits_global_8_8_8_20.log) · [Source of the stronger trace search](global_biclique.cpp)

For every corner p its other three sites a,b,c therefore satisfy

\[
2d(p)+d(a)+d(b)+d(c)\;\ge\;2n-60+2r+s+t .
\]

At n=56 this lower bound starts at 52; at n=55 it starts at 50. It specializes without any restriction on the maximum site degree.

## The stronger 62 bound

Seventeen minimal cases now suffice. They range from (10,10,9) at 17 neighbors to eight possible three-color sizes of total 23 at 20 neighbors. The sum of the three catalogue support sizes for each case is at most 22. All 17 exclude the marked neighborhood. [Seventeen-profile receipt](threshold62_receipt.log)

The alternate [two-color orbit checker](global_orbits.cpp) first places the second triple system relative to the first, assigning any fresh labels in first-appearance order. Every embedding differs from such a placement only by a permutation of unused names. To suppress repeated pairs the checker compactly relabels occupied sites and partitions them by the two point degrees. It tests every permutation within the equal-degree parts and compares the actual lists of both triple systems, so equal keys witness an actual color-preserving bijection. When two cell sizes are equal their independent type labels may also be ordered, since permuting the corresponding corner sites preserves the question. The third class is placed by injectively assigning its sites to existing or new labels. Previously unoccupied labels again arise in first-appearance order. A partially constructed triple in the third color only needs to be intersected against the points occurring in the first two colors, since exterior points cannot affect the pairwise-intersection tests with those colors. All projected-neighborhood tests then proceed as for the 63 bound.

In the remaining four 20-neighbor cases this enumeration finds 265,524 normalized placements for (8,8,7), 44,596 for (9,7,7), 91,828 for (9,8,6), and 68,010 for (10,7,6); none extends even in the trace relaxation. [8,8,7](orbits_global_8_8_7_20.log) · [9,7,7](orbits_global_9_7_7_20.log) · [9,8,6](orbits_global_9_8_6_20.log) · [10,7,6](orbits_global_10_7_6_20.log)

Consequently each corner satisfies
\[
             2d(p)+d(a)+d(b)+d(c)\ge 2n-59+2r+s+t.
\]
For a family of 56 members with maximum site degree at most fourteen, this forces minimum site degree at least seven, independently of the size of the support. At any site of degree at most six the total overlap of each residual star triple with the other residual triples would be at most one when its degree is six and still smaller at lower degree. In a particularly direct argument, the intersection graph of six residual triples of maximum degree one contains a matching of three pairwise disjoint triples in the underlying family, giving a three-sunflower at that site. Likewise at 55 members and maximum site degree fourteen, a site of degree five would need each of its five residual triples to overlap the rest by at most one. An independent set of size three in that intersection graph rules it out. At 55 the minimum degree is therefore at least six, using the previous lower-degree exclusions.

## Sixty-one with the proven actual-support reduction

Every three distinct points a,b,c of any member R of a family of at least 55 finite four-sets without three-petal sunflowers satisfy
`u_a(R)+u_b(R)+u_c(R)+2g(R) ≤ 61`.
Here each singleton counts the members whose intersection with R is exactly that point, and g counts members disjoint from R. The ground set is arbitrary. If the expression exceeded 61, one could preserve R and the requisite singleton and disjoint witnesses in a subfamily of exactly 55. At most 30 singleton witnesses and at most 20 disjoint witnesses are ever needed. The actual-support theorem for 55 members therefore applies. [Twenty-site theorem and dependencies](../support26/ACTUAL20.md)

There are 24 sorted minimal violations after fixing the disjoint-neighbor count from zero through twenty. The previous unrestricted projected-star method excludes 21. The last three all have g=20. The (8,7,7) case is independently exhausted with the slightly weaker 21-site ambient set. The two initial colored systems have 46,173 distinct placements and there are 1,026,296 compatible triples of systems after adding the third color. The terminal relaxed disjoint-neighborhood search has zero witnesses. [Entire (8,7,7) computation](ordinary21_8_7_7_20.log) · [Source](ordinary21.cpp)

For (8,8,6) and (10,6,6), place the first two singleton systems on the sixteen ordinary sites outside R. Their relative identification is a partial bijection between their two supports. Every actual embedding of the marked systems on any board of at most twenty sites occurs in the resulting domain. The (8,8) domain has 6,631 representatives, and the independently generated (10,6) domain has 3,169. Both relative placement counts were separately checked by explicitly covering the labeled partial bijections. [8 and 8](pair_portfolio_8_8_checked.log) · [10 and 6](direct10_6/pair_portfolio_10_6_checked.log)

A four-set avoiding R is incompatible with two differently colored fixed triples x,y precisely when it contains their intersection and avoids their symmetric difference. The same test screens the triple residuals of each candidate third-color singleton member. Selected third-color triples must intersect pairwise and avoid a sunflower. Their associated sets of admissible four-sets are intersected as the search proceeds. Every site occurs in at most eleven of the twenty disjoint neighbors. Every fixed row must meet enough disjoint neighbors that its number of missed rows stays at most twenty. Every fixed row outside those twenty must also miss at least one of them since otherwise they form an intersecting family of 21. All of these tests are necessary. The completed third-color choices whose neighborhood count still reaches twenty undergo a finite ordinary search. Edges forbid a nonempty or empty-core sunflower with any fixed or earlier selected member. A proper coloring of the compatibility graph bounds the number that can still be chosen. [Integer-mask prefilter](quick_shore_pairs.cpp) · [Literal clique terminal](shore_terminal.cpp) · [Simultaneous symmetry of the two marked systems](shore_joint.cpp)

For (8,8,6), the hard four disjoint-support placements have respectively 234, 222, 158 and 130 third-color families reaching the terminal, with no compatible twenty-row completion. For (10,6,6) the first filter closes 2,987 cases and the terminal variants close the remaining 182. The 24 minimal violations are accounted for individually. These three exclusions use the earlier actual-support theorem, while the initial 21 have their original arbitrary-support projections. [Complete 8,8,6 reconciliation](shore886_complete.log) · [Complete 10,6,6 reconciliation](direct10_6/shore1066_complete.log) · [All 24 violations](threshold61_receipt.log)

## Sixty with the proven actual-support reduction

For a family of at least 55 members, every root and every three distinct sites on that root satisfy

\[
u_a(R)+u_b(R)+u_c(R)+2g(R)\le 60.
\]

For fixed g, a violation contains three singleton subsystems of combined size exactly 61−2g. There are 29 sorted distributions that meet the individual cap ten and the neighborhood cap twenty. Twenty-three have earlier direct projected exclusions. Two others have a pair of cells of size at least eight and are ruled out by the complete two-cell result. Four require the twenty-site reductions described above, all with g=20. Their first pair has 3,169 embeddings for (10,6,5), 46,173 for (8,7,6), 27,324 for (9,6,6) and 85,907 for (7,7,7). In each case, every embedding has a zero terminal. [All 29 minimal violations](threshold60_receipt.log) · [Two-eight exclusion](TWO_EIGHT_CELLS.md) · [Four completed three-color domains](four_hard60_complete.log) · [Per-embedding reconciliation](seal_shore60.py)

At a corner p, the root trace identity yields

\[
2d(p)+d(a)+d(b)+d(c)\ge 2N-57+2r+s+t.
\]

In particular the degree expression has lower bound 55 before overlap terms in a family of 56 members. The scalar inequality gives information about the traces at an individual member. It leaves the existence of a 55- or 56-member family open. [Lean trace identity and arithmetic implication](FourCornerTrace.lean)
