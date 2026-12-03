# Two points of multiplicity at least eight in a full neighborhood

Let H be an intersecting, ordinary three-sunflower-free family of twenty distinct four-sets on at most fourteen used points. Suppose each point has degree at most eleven. Then two distinct points have degree at least eight.

To prove this, some point must have degree at least eight by the [nineteen-member theorem](SHORE_NINETEEN.md). If a unique such point p has degree eight, deleting one row through p gives a contradiction to the same theorem. Its possible degrees are thus nine through eleven. Pad H with isolated points to a board of fourteen and remove p from its incident rows. The resulting sunflower-free triple family K on thirteen sites is its full link. The catalogue has 12,968, 11,390 and 5,459 eligible roots at these degrees, respectively. All other points of H have degree at most seven.

For an ordinary site y, let cᵧ count triples of K containing y. Every exterior row meets every root triple. Thus for each triple R in K, Σᵧ∈R(7−cᵧ)≥20−d(p). The first search also uses a score derived from exact intersection counts. For a site x with degree t write mₓ for the number of unordered disjoint pairs in its triple link and bₓ for the number meeting in exactly two points. On the whole intersecting four-family, let T be the number of unordered pairs meeting in three points. Then Σbₓ=3T and Σmₓ=2 choose(20,2)−Σchoose(t,2)+T. In particular

    Σₓ [3mₓ−bₓ+3 choose(d(x),2)] = 1140.

At every ordinary site y the common two-point link at p,y is determined by K. Its components are paths and cycles, since a point of degree three in it would give three rows sharing the same triple. Components are identified by their numbers of vertices and edges. For each candidate ordinary degree, maximize its score over the eligible physical marked links with the indicated component type. Maximize the sum with the degrees adding to 80−d(p). A bound below 1140 excludes that root. This and the incidence test leave 12 degree-nine roots and 1,640 degree-ten roots. Complete exterior clique searches close all with no timeouts. A direct search closes all 5,459 degree-eleven roots. [Score calculation](shore20_prices.py) · [Score output](shore20_prices.log) · [First extension procedure](shore20_single.cpp) · [Degree nine, twelve roots](shore20_selected9.log) · [Degree ten, 1,640 roots](shore20_selected10.log) · [Degree eleven, 5,459 roots](shore20_d11.log)

The second computation uses the same prior physical catalogue as its input, with a separate exterior search and no score bounds. For each root it generates all exterior four-set transversals of K. With k rows still needed, an existing row A has remaining capacity c, obtained by summing over its ordinary sites the least of the remaining site quota, the number of available rows through the site, and k. If c<k a completion is impossible. If a candidate uses j sites of A, the other k−1 rows must each use at least one; hence j+k−1≤c is necessary. The search recursively chooses exterior rows in increasing order, enforcing all pair intersections and the sunflower test against every earlier row. Padding admits every smaller support. There is no time or node cut-off. [Independent source](shore20_independent.cpp)

| Degree of p | Complete roots | Roots failing the initial capacity or candidate count | Search calls | Completions |
| --- | ---: | ---: | ---: | ---: |
| 9 | 12,968 | 10,861 | 11,102 | 0 |
| 10 | 11,390 | 9,011 | 9,478 | 0 |
| 11 | 5,459 | 3,624 | 2,623 | 0 |

[Degree-nine replay](independent_d9.log) · [Degree-ten replay](independent_d10.log) · [Degree-eleven replay](independent_d11.log)

For a hypothetical 55-member counterexample, the support has at most eighteen points. The members disjoint from a fixed row avoid its four sites, so their support has at most fourteen points. When their number is nineteen or twenty, their maximum point degree is at most eleven, and they are pairwise intersecting. Thus a nineteen-member neighborhood contains a point in at least eight members; a twenty-member neighborhood contains at least **two** such points. The same deduction applies to a 56-member family in the reduction proving the preceding upper bound. The new conclusions are ordinary computer-assisted implications. [Actual support](../../frontier20261127/support26/ACTUAL18_AT55.md) · [Maximum local multiplicity](../../frontier20261127/board17_general/ELEVEN_IN_NINETEEN.md)

Stronger joint constraints for both neighborhood sizes and the maximum-eight case are proved in [Multiplicity constraints](SHORE_PRICES.md).
