# Every point has degree at least five at size 56 and maximum degree fourteen

Consider any sunflower-free family of 56 four-sets with maximum point degree at most fourteen. Its support has at most eighteen sites by the [nineteen-site exclusion](NINETEEN_CLOSED.md). At each row R write g for the number of disjoint partners and let u₁,u₂,u₃ be the sizes of any three of its singleton intersection cells. Every row satisfies

\[
u_1+u_2+u_3+2g\le64.
\]

For g≤17 this follows from the bound of ten on each singleton cell. For g equal to 18, 19 or 20, the rows disjoint from R constitute an intersecting family on at most fourteen exterior sites. Use the three-color neighborhood test on this board. The following table lists every minimal choice that would violate the claimed inequality. The middle column counts configurations after the primary necessary intersection, point-capacity and candidate-neighborhood tests. The last column counts those whose restored disjoint neighborhood still required an exact test after coloring.

| Singleton cells and neighborhood size | Screened configurations | Exact cases |
|---|---:|---:|
| (10,10,9), 18 | 241 | 0 |
| (10,10,7), 19 | 2,888 | 0 |
| (10,9,8), 19 | 10,803 | 0 |
| (9,9,9), 19 | 2,403 | 0 |
| (10,10,5), 20 | 6,065 | 0 |
| (10,9,6), 20 | 53,659 | 2 |
| (10,8,7), 20 | 192,706 | 0 |
| (9,9,7), 20 | 28,824 | 0 |
| (9,8,8), 20 | 58,710 | 0 |

For the two remaining presentations the exact search reconstituted the four corner labels, the three full singleton subsystems and their possible disjoint neighbors. The maximum of twenty disjoint partners per row, compatibility of triples, the bound of eleven on the multiplicity at any site in the twenty-neighborhood and the point-degree cap fourteen leave zero neighborhoods across eight search nodes. This test did not reach any family-completion search, so no restriction on the degree of the fourth corner of R enters the result. [Placement and graph bounds](singleton_four.cpp) · [Nine counts](singleton_four_totals.log) · [Two residual cases](singleton_four_10_9_6_20.txt) · [Exact extension rules](complete_singleton_cores.py) · [Eight nodes](exact_four_10_9_6_20.log)

In the [exact four-corner identity](NINETEEN_CLOSED.md), the sum of the other three point degrees is at most 42. Thus for every corner of degree d one has 115≤2d+42+64, giving d≥5. For a 55-member family of the same degree cap using at most eighteen sites, the same local geometry gives 113≤2d+42+64 and hence d≥4. The global input that disjoint neighborhoods have at most twenty rows, with maximum site multiplicity at most eleven at sizes nineteen and twenty, applies at both sizes. For the 18-neighbor row, the independent reconstruction closes the entire domain by the initial greedy coloring without using any bound on the site multiplicity of its neighborhood. [Direct independent outcome](general_verify_10_10_9_18.log)

**The size-56 minimum is at least six.** In the identity for a row through a point of degree d, let r be the number of other through-rows meeting it in three points and s the number meeting it in two. The inequality above gives \(2r+s\le 2d+42+64-115=2d-9\). At d=5 every one of the five residual triples in the point link can intersect at most one other residual triple. The graph joining intersecting residual triples is a matching with possible isolated vertices and has an independent set of size at least three on five vertices. Those three residual triples are disjoint, so their original rows form a sunflower with the fixed point as core. At n=55 and d=4 on the same board, the identical argument makes the residual intersection graph a matching. It must be a perfect matching, since otherwise it has an independent triple.

The [unrestricted three-cell theorem](THREE_CELLS_UNRESTRICTED.md) now proves the same local 64 inequality on arbitrary ground sets. Thus at size 55 and maximum degree fourteen the minimum degree-four conclusion and its matching condition also hold without the hypothesis of eighteen sites.
