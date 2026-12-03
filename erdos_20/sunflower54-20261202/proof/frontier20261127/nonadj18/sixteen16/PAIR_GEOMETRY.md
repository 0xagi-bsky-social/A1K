# Degree-sixteen pairs in a hypothetical family of at least 55 rows

Let $F$ be a simple family of four-sets avoiding three distinct sets with equal pairwise intersections, including empty intersections. The following arguments use the previously checked bound of 20 for an intersecting subfamily at this order, the pair- and triple-codegree bounds 6 and 2, the complete 37-type rank-three catalogue and the high-degree exclusion. In particular, the presence of two points of degree sixteen implies that all other points have degree at most sixteen.

**Every pair of degree-sixteen points occurs in a common row.** This conditional arbitrary-support theorem follows from all 703 unordered pairs of physical link types. For noncooccurring roots their two stars contain 32 distinct forced rows, so order 55 requires at least 23 rows outside the stars. For 637 pairs two independent projections enumerate all placements, and all 45,380 residual layouts have independently checked integer covers. Of the 66 remaining pairs, an elementary projection closes 57 and a subsequent integer cover closes eight. The last pair has two connected type-36 links, and its complete 53,901 twin-class charts have conditional total cardinality at most 46. The corresponding check scripts are [check_nonadj.py](check_nonadj.py) and [check_all_nonadj.py](check_all_nonadj.py). The complete numerical receipt is [ALL_NONADJACENT.log](ALL_NONADJACENT.log).

For each retained partial mobile link, the actual full mobile point still has degree sixteen, giving the same target of 23 outsider rows. The named triples are used only to rule out outsider traces and to debit capacities. A triple omitted from the marked subfamily is never subtracted when accounting for a named capacity.

If an outsider has named trace $t$, the occurrence of a forbidden triple with the two rooted rows whose triples are $a,b$ is equivalent to $a\cap b\subseteq t$ and $t\cap(a\mathbin{\triangle}b)=\varnothing$. On an allowed nonempty trace, the size-one, size-two and size-three capacities are respectively 16, 6 and 2, less the number of forced rows containing that trace. An allowed four-point trace contributes at most one. A trace outside the full named board can occur only if the two exclusive forced stars cross-intersect. In the complete two-star charts this makes all $32-k$ forced rows intersect pairwise, where $k$ is the root codegree. Since $k\leq6$, such a chart is impossible at order 55. The alternate checker reconstructs the literal cross-intersections in every such chart.

**Two complete rooted types force isolation even at positive codegree.** If a site has physical link type 32 or 36, no other site has degree sixteen or higher. Witness totals for the 37 possible partners are in [TYPE32.log](TYPE32.log) and [TYPE36.log](TYPE36.log).

**A matching constraint for arbitrary degrees.** Given sites $p,q$, put the members through $p$ alone and $q$ alone on opposite sides of a bipartite graph $G$. Join disjoint rows. If $d(p,q)=k$, its matching number satisfies
$$
\nu(G)\geq d(p)+d(q)-k-20.
$$
Indeed, deleting a minimum vertex cover from the two exclusive stars leaves an intersecting family. All $k$ shared rows can be added to it, since they meet both exclusive stars. This gives an intersecting subfamily of size $d(p)+d(q)-k-\tau(G)$. Its size is at most 20, and the minimum cover and maximum matching have equal size in a bipartite graph.

The checks here are ordinary finite computer-assisted proofs. The unconditional unrestricted interval remains 54 through 56. Every positive-codegree case is closed in the [complete theorem and replay index](AT_MOST_ONE_SIXTEEN.md).
