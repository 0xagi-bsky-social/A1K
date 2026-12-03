# Disjoint pairs of rows with twenty disjoint neighbors

Let a simple family of 56 four-sets contain no three distinct members with identical pairwise intersections. Call a member full if it is disjoint from exactly twenty other members. There are at least **five disjoint pairs of full members**, with no member in two pairs. In the sector of maximum point degree sixteen there are at least ten such pairs. At maximum degree fifteen with five maximum points there are at least fifteen pairs, and with four maximum points there are at least twenty-one.

Let G be the disjointness graph. It is triangle-free with maximum degree and independence number at most twenty. One vertex has degree at most eighteen. Write D=1120−2|E|. The respective upper bounds for D in the four claims are 32, 26, 20 and 14. If f vertices are full and b=56−f are not, then b≥1 and D≥b+1. [Graph bounds](FULL_SHORES_56.md) · [Final maximum-sixteen deficit exclusion](m16_D28_checked.log)

Apply the Tutte–Berge formula to the graph induced by the f full vertices. Remove s full vertices. Every component of the remaining induced graph of order r and independence number a has at most

    min(⌊r min(a,r−1)/2⌋, ⌊r²/4⌋)

edges. The first bound uses triangle-free neighborhoods and the second is Mantel's bound. Hence the component needs at least 20r minus twice this bound in edges to the b+s vertices outside the components. Each outside vertex has at most a neighbors in the component. The sums of the component independence numbers and the edges leaving the components are bounded by 20 and 20s+19b−1 respectively. The elementary Ramsey recurrence gives r < R(3,a+1) ≤ (a+1)(a+2)/2. For s>20 the number of odd components minus s is nonpositive because selecting one vertex in each component gives an independent set.

For each integer f from 57−D to 55 and s≤20, the first computation maximizes the number of odd components minus s subject to these necessary constraints. The second, independently written, starts from a matching smaller than the claimed bound and enumerates nondecreasing component orders. Neither procedure requires realizing the component descriptions as graphs. The Tutte–Berge formula gives the stated matching sizes. The general five pairs can also be included in one perfect matching of all 56 rows by the seven-pair extension theorem. [First calculation](full_pair_packing.cpp) · [Independent recurrence](check_full_pairs.py) · [Independent outputs](full_pair_independent.log) · [Extension to a perfect matching](PAIRINGS.md)
