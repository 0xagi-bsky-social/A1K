# At least four sites attain fourteen at size 56

Let 56 distinct four-sets contain no three-member sunflower. If their largest point degree is fourteen, at least four different points have degree fourteen. The ground set is arbitrary.

The earlier deletion argument excludes one or two such points. Suppose there are exactly three. Every site has degree at least nine, since degree seven would require nine different fourteen-degree sites and degree eight would require four. The incidence sum 224 bounds the support size n between 17 and 23: at most sixteen sites could carry only 3·14+13·13 incidences, and at least nine are needed at each of the n−3 ordinary sites. At seventeen sites, all fourteen ordinary points would have degree thirteen, precisely the independently excluded near-regular inventory. [One- and two-site exclusions](DELETION_TWO_HIGH.md) · [Low-site degree requirements](REQUIRED_HIGH_DEGREES.md) · [Seventeen-site near-regular exclusion](../../board17_general/SEVENTEEN_NEAR_REGULAR.md)

Now take n≥18. No row contains two of the three high points by the deletion-and-trace theorem. Thus a residual triple Y in an ordinary d-point link meets at most one high point. Its overlap cost c(Y) is at most 2d−13. At a high point, every residual triple contains only ordinary sites, so c(Y)≤14 and the entire link uses at most n−3 site labels. [Pairwise nonoccurrence](THREE_HIGH_NONCOOCCURRENCE.md)

For a link K of d triples let f(v) and f(v,w) be its point and unordered-pair multiplicities. Its ordinary four-corner weight equals

    W(K) = 6d² − 3 Σᵥ f(v)² + 2 Σ_{v<w} f(v,w)²,

where the last sum runs over unordered distinct pairs. The equivalent pair-of-triples formula sums 6, 3, 2 or 3 over ordered pairs of triples according as the intersection size is 0, 1, 2 or 3. On the complete family the weights sum to 6·56·57−12E, where E counts unordered disjoint pairs of rows. The universal upper bound E≤556 requires a weight total of at least 12,480. [Disjoint-edge theorem](../../cycle/CRITICAL_DEFICIT.md) · [Corner weight](../../regular18/ROW_COMPATIBILITY.md)

Maximize the individual weights over all catalogued links of degrees nine through fourteen under the cost and support restrictions above. Then sum those upper bounds over each ordinary degree multiset on n−3 points with sum 182, adding the three high weights. This relaxation needs no matching of corners across different links. The results follow.

| Support size | Ordinary degree inventories | Largest total upper bound |
|---:|---:|---:|
| 18 | 39 | 12,438 |
| 19 | 153 | 11,930 |
| 20 | 187 | 11,434 |
| 21 | 106 | 10,946 |
| 22 | 27 | 10,436 |
| 23 | 2 | 9,928 |

Every upper bound is below 12,480. At eighteen sites the individual maxima in degree order are 359, 442, 533, 636, 741 and 858. Two calculations starting from the raw unlabelled triple sets give the same per-degree maxima and degree-inventory counts. One computes weights from pair intersections and enumerates nondecreasing lists. The other computes weights from site and pair multiplicities and enumerates degree multiplicities. [Set-intersection reconstruction](../three_high_projection.py) · [Multiplicity reconstruction](../three_high_coarse.cpp) · [Compared results](three_high_verified.json)
