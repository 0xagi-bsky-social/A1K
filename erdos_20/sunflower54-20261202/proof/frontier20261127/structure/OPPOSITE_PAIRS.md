# A lower bound on the degree sum of cooccurring points

Let a simple family of (N=55) or (56) four-sets be free of three-petal sunflowers, including those with empty core. If two points (x,y) occur together, then

\[
d_x+d_y\ge N-38.
\]

In particular, no two points of degree at most eight can occur together at either size. At size 56, a point of degree eight cannot occur with a point of degree nine either.

**Proof.** Take a member `R={x,y,a,b}`. Write `g` for the number of members disjoint from it, `u_i` for the exact singleton cell at point `i`, and `p_ij` for the exact two-point cell. Write `c_ij` for the number of members containing both. Partitioning the rows that avoid x and y gives

\[
N+c_{xy}=d_x+d_y+g+u_a+u_b+p_{ab}.
\]

Here `g≤20`, `u_a+u_b≤17`, `p_ab≤3`, and `c_xy≥1`. The first possible degree sum is consequently `N−39`. At equality all four bounds are tight. In particular, the singletons at a,b are 10 and 7 or 9 and 8. In the presence of twenty rows disjoint from R, a fourth row in either of the other singleton cells would contain one of the two already excluded configurations. Hence `u_x,u_y≤3`. [10+8 theorem and original counting identity](../board17_general/TEN_EIGHT_CELLS.md) · [Exclusion of 10,7,4 with twenty disjoint rows](../board17_general/orbits_global_10_7_4_20.log) · [Exclusion of 9,8,4 with twenty disjoint rows](../board17_general/orbits_global_9_8_4_20.log)

Since `c_xy=1`, no row has exact two-point trace xy. At most `20+3+3=26` rows avoid a and b. At least four rows contain both a and b, namely the root and the three exact ab rows. Every degree is at most 17 and at most one point has degree at least 16, so at most `17+15−4=28` rows meet a or b. These two disjoint classes contain at most 54 rows in total, a contradiction. [Global degree bound](../single18/MAXIMUM_SEVENTEEN.md) · [Uniqueness above degree fifteen](../nonadj18/sixteen16/AT_MOST_ONE_SIXTEEN.md)

An exhaustive independent arithmetic check scans the four triple-cell bits and the six pair-cell counts between zero and three, then assigns the four singleton counts in increasing order. The supplementary table gives necessary minima at each pair codegree and each possible maximum point degree. [Enumeration](local_pair_bounds.cpp) · [55-member table](local_pairs55.log) · [56-member table](local_pairs56.log) · [Checked input profile list](opposite_pair_cases.txt). The Lean declaration checks the arithmetic implication from the two trace equations and the geometric hypotheses. [Lean source](PairTrace.lean) · [Kernel output](pair_trace.log)

## Further exclusion at 56

At order 56 any two cooccurring points have degree sum at least **19**. At order 55 with maximum degree at most fifteen the corresponding minimum is **18**. For arbitrary maximum degree at 55 it remains at least seventeen.

In the displayed trace identity use the now established bound \(u_a+u_b\le16\). A sum at most \(N-38\) forces equality throughout: \(g=20\), \(c_{xy}=1\), \(p_{ab}=3\), and \(u_a+u_b=16\). Two singleton cells of size eight have been excluded, so the last two counts are ten and six, or nine and seven. With twenty disjoint rows each configuration permits at most four members of either remaining singleton cell. Also \(p_{xy}=0\) and \(c_{ab}\ge4\). Hence at most 28 members avoid both a and b, and at most \(d_a+d_b-4\) meet them. The global pair-degree sum is at most 31, giving at most 55 in total. If the maximum is fifteen this last bound decreases to 54. In the remaining possible equality case at 55 one must have \(d_a+d_b=31\), \(u_x=u_y=4\), and \(c_{ab}=4\). [8+8 census](../board17_general/checked_census_8_8.log) · [10,6,5 with twenty disjoint rows](../board17_general/four_hard60_complete.log) · [9,7,5 with twenty disjoint rows](../board17_general/orbits_global_9_7_5_20.log) · [17+15 exclusion](../single17/degree15/UNIQUE_SEVENTEEN.md) · [Arithmetic implications](PairTrace.lean)
