# At least six fourteen-degree points at order 56

Let F consist of 56 distinct four-sets, with no three distinct members having identical pairwise intersections (including empty core). If its largest point degree is fourteen, at least six points have degree fourteen. The support is unrestricted. Every such family has exactly eighteen points by the independently established support bounds. [Seventeen-site exclusion](../../board17_general/SEVENTEEN_56_CLOSED.md) · [Upper support bound](../../support26/ACTUAL18_AT56.md)

Write h for the number of fourteen-degree points. At any degree-d point p, its link K consists of d triples. With residual triple Y, let c(Y) be the sum over other Z in K of |Y∩Z|. If H denotes the subset of high points occurring in this triple system, then

    c(Y) ≤ 2d − 15 + |Y∩H|.

Indeed, for the corresponding row the exact three-singleton expression is 115−2d−Σ_{x∈Y}d(x)+c(Y)+t, where t≥0 counts other rows with exact trace Y; its global maximum is 61, and the degree sum in Y is at most 39+|Y∩H|. [Three-cell theorem at 61 and supporting estimates](../../board17_general/THREE_CELLS_UNRESTRICTED.md)

For d≤8, first relax the right-hand side to 2d−12. No six- or seven-row physical link survives. Exactly nineteen of 8,486 eight-row links survive on arbitrary supports. Exhausting the point subsets of each of these nineteen links, the minimum number of marked points satisfying all eight inequalities equals 8,9,10,11,12,13,14 in respectively 1,2,4,6,4,1,1 cases. Lower degrees are already excluded under the weaker 62 threshold. Consequently if h≤7, every support point has degree at least nine. One computation uses overlap-based constraint branching. A second computes all threshold inequalities directly from sets and tries the subsets in increasing size. [C++ computation](../h61_degree_caps.cpp) · [Literal subset reconstruction](../h61_five_replay.py) · [Individual nineteen-link results](h61_five_verified.json)

For each degree d from nine to fourteen, the unrestricted point weight maximum is respectively 359,442,533,636,741,858. Here W=6d²−3Σ f(x)²+2Σ f(x,y)², with f taken in the physical triple link and with the pair sum unordered. The 56-row disjoint-edge upper 556 forces sum W≥12,480. With h high sites, list the nondecreasing degree sequences of the remaining 18−h sites with entries from 9 to 13 and total 224−14h. Maximizing the sum of the independent per-point ceilings gives the following complete counts and upper bounds. [Moment identity and finite catalogue](../../regular18/ROW_COMPATIBILITY.md) · [Disjoint-edge bound](../../cycle/CRITICAL_DEFICIT.md)

| h | Degree inventories | Maximum W |
|---:|---:|---:|
| 1 | 27 | 12,392 |
| 2 | 34 | 12,426 |
| 3 | 39 | 12,438 |
| 4 | 47 | 12,452 |
| 5 | 52 | 12,478 |

All five bounds are strictly below 12,480. The last gap is two. At h=6 all 57 inventories undergo the same test, and only (9⁴,13⁸) and (9³,10,12,13⁷) survive among the twelve ordinary sites. At h=7 the same test leaves nine of the 56 inventories. Superscripts denote multiplicities. The literal reconstruction gives the unrestricted maxima directly by point and pair multiplicities, and the archive records every surviving inventory. [Independent arithmetic and histograms](../h61_five_replay.log)
