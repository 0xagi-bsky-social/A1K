# Nine intersecting triples at an ordinary point of an eighteen-star

If a point $p$ has degree eighteen in a family of at least 55 rows, every intersecting nine in the triple link at any other point $q$ uses $p$ among its six sites. In particular, a family of triples from rows through $q$ that avoid $p$ and intersect after removing $q$ has at most eight members.

The [external-point theorem](EXTERNAL_EIGHT.md) settles points that never occur with $p$. Suppose now that $q$ occurs in $k$ rows through $p$. Mark an intersecting nine in its triple link whose six-site support $S$ avoids $p$. The physical triple classification identifies this with a P9. Any additional triple touching $S$ must be its unique missing P10 face, by the [P9 isolation argument](../../frontier20261120_push/boards56/SECOND_NINE.md). Thus every shared row, after deleting $q$, is supported outside $S$, since it contains $p$. On the remaining available named sites enumerate every subset of size at most six and assign fresh points to complete $S$. The stabilizer of the marked site in the full 18-link acts on the subsets. Each orbit is counted at its actual size, and the sum at each size is its complete binomial domain. For each representative, consider all 120 distinct P9 orientations. The number of rows avoiding both roots must be at least $55-18-15+k=22+k$.

| Eighteen-link type | Root roles | Boards | Placements | Eight-transversal cuts | Additional prices |
| --- | ---: | ---: | ---: | ---: | ---: |
| P9+P9 | 2 | 40 | 4,800 | 1,152 | 102 |
| P10+P8a | 5 | 72 | 8,640 | 2,520 | 247 |
| P10+P8b | 4 | 59 | 7,080 | 1,248 | 1,334 |
| P10+Q8 | 4 | 111 | 13,320 | 2,414 | 1,587 |

If all but at most one of the nine triples are met by every admissible trace, a common eight-member subfamily is hit by every exterior row. The [transversal inequalities](../../frontier20261120_push/boards56/EXTERNAL_EIGHT.md) then give at most sixteen rows. Otherwise, the rank-one, rank-two and rank-three capacities and bounds on intersecting families separate all remaining placements. All prices were rechecked with exact integers, reconstructing the inequalities from the selected traces. [Enumerator and checker](adjacent_pure_nine.py) · [Receipt](adjacent_pure9_verified.log)

## Two eighteen-link types have no empty trace

For P9+P9 and P10+P8a, both components have transversal number three. This can be checked on the triples of their six-site descriptions. Write $X,Y$ for their supports. Every member must meet the union of the eighteen members through $p$.

Indeed, let a member $R$ avoid that union and retain exactly 55 rows, including $R$ and the full star. The eighteen star rows are disjoint from $R$. No other member can miss $R$, since the entire disjoint neighborhood is intersecting, and a four-set missing $p$ cannot hit both $X$ and $Y$ components. Consequently all 37 rows avoiding $p$ meet $R$. Denote these rows by $G$. If $A,B$ in $G$ are disjoint, their union must hit all eighteen triples. Each row thus uses a single site of $R$ and three sites in $X$ and $Y$. Their $X$-counts sum to three, and one row has at most one $X$-site, the other at least two. Rows lacking this single-$R$ and three-core form meet every row in $G$. Append all such rows to each of the two $X$-count classes of the remaining rows. Both resulting families are intersecting. Their sizes sum to at most 40, so at least $2\cdot 37-40=34$ rows in $G$ have the single-$R$ and three-core form.

At a fixed site of $R$, deleting this site from those rows gives pairwise intersecting triples, since two disjoint triples would produce a sunflower together with $R$. The site never occurs with $p$, so the [external-point theorem](EXTERNAL_EIGHT.md) gives at most seven such rows per site. There are four sites, allowing at most 28, a contradiction. The count adapts the earlier [centered-neighborhood argument](../../frontier20261120_push/n56_shores/CENTERED_SHORES.md). P8b and Q8 each have a two-point transversal and remain outside this implication.
