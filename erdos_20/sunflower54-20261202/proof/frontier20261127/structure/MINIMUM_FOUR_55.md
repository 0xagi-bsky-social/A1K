# Minimum point degree four at 55 members and five at 56 members

Let F be an ordinary three-sunflower-free family of four-element sets. If F has 55 members, every point of its union belongs to at least four members. If F has 56 members, every point belongs to at least five. The result imposes no restriction on the ground set.

The [previous minimum of three](MINIMUM_THREE_55.md) reduces the first statement to excluding a point x of degree three. The [unrestricted 62 inequality](../board17_general/THREE_CELLS_UNRESTRICTED.md) gives, for each of its three incident rows R,

    6 + sum of the three other point degrees ≥ 51 + 2r + s + t.

Here r and s count other rows through x that meet R in exactly three and two sites, respectively. The number t counts rows whose intersection with R consists of its three sites other than x. Every point has degree at most seventeen and at most one point has degree larger than fifteen. [Maximum seventeen](../single18/MAXIMUM_SEVENTEEN.md) · [Uniqueness above fifteen](../nonadj18/sixteen16/AT_MOST_ONE_SIXTEEN.md)

There is an incident row R whose other points all have degree at most fifteen. Otherwise each of the three rows contains the same high point h. After deleting x and h the three remaining pairs cannot all be disjoint, since this would make a sunflower with core {x,h}. Choose one row whose residual pair meets another. The two other rows intersect it in at least three and two sites, so 2r+s is at least three. Yet the three other point degrees sum to at most 17+15+15, giving 2r+s+t at most two. This proves the assertion about R.

For that R equality now forces the other three point degrees to be fifteen and r=s=t=0. Thus all triple intersection cells at R are empty, and the singleton cell at x contains the other two x-rows. Let a,b,c be the sizes of the exact-pair cells for the three pairs among the remaining points. Each is at most three by the intersecting sunflower-free two-set bound. Their singleton cell sizes are 14−a−b, 14−a−c and 14−b−c. Counting all 55 rows gives g=10+a+b+c rows disjoint from R. Each singleton cell has size at most ten, and [at most two reach nine](../board17_general/THREE_HEAVY_CELLS.md).

Up to permutation there are precisely three cases. All three arbitrary-support searches for the necessary singleton systems and their disjoint neighborhood have empty outcome.

| Sorted exact-pair sizes | Three singleton sizes | Disjoint rows | Complete exclusion |
|---|---|---:|---|
| 1,3,3 | 10,10,8 | 17 | [All placements](../board17_general/groups_global_10_10_8_17.log) |
| 2,3,3 | 9,9,8 | 18 | [All placements](../board17_general/groups_global_9_9_8_18.log) |
| 3,3,3 | 8,8,8 | 19 | [All orbit representatives](../board17_general/orbits_global_8_8_8_19.log) |

The receipt regenerates the table from all multisets of three integers in 0–3 and matches each zero-neighborhood conclusion. The two neighborhood checkers allow arbitrary external sites. The degree-eleven restriction on a point of a disjoint neighborhood is used at size nineteen, with no such restriction at seventeen or eighteen. [Arithmetic checker](fifteen_row.py) · [Integer receipt](fifteen_row.log) · [Neighborhood search](../board17_general/global_groups.cpp) · [Orbit search](../board17_general/global_orbits.cpp)

Finally, a point of degree four in a 56-family would have degree three in the 55-family obtained by deleting an incident row. Combined with the previous lower bound four this proves the second statement.
