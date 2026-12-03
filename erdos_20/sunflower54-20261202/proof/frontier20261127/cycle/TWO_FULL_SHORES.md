# Two disjoint members with twenty disjoint partners apiece

Let G have one vertex for each member of a simple 4-uniform, three-sunflower-free family. Join disjoint members. Write N for the family size, s for its actual support size, m for maximum point degree, E for the number of graph edges, and g(R) for the graph degree of a member. For N=55 and s=19, and for N=56 and m in {14,17}, there are disjoint R,S with g(R)=g(S)=20.

The previously established intersecting-subfamily ceiling gives independence number at most 20 in these orders. The graph is triangle-free, so each neighborhood is independent and g≤20. There are at least 2E−19N vertices of degree 20, by summing the degrees. If 2E−19N>20, two of them are adjacent. For that pair the two open neighborhoods are disjoint independent sets of size 20. R is in the neighborhood of S and conversely. The remaining N−40 members meet both R and S.

To verify the edge hypothesis use the identity W=6N(N+1)−12E and the integer support certificate. At actual support s it gives

    s × 100000000 ≤ U − y (W−W0),

where U is the replayed support numerator, y is the nonnegative dual multiplier of the lower moment inequality, and W0 is the original lower bound. This follows by evaluating the same integer price on the actual value of W. Positive residuals are bounded by the same numbers of selected sites and members as in the original certificate. W0=11952 at order 55 and 12492 at order 56.

| N | s | m | U | y | Resulting lower bound on E |
|---:|---:|---:|---:|---:|---:|
| 55 | 19 | 15 | 1912085671 | 159500 | 538 |
| 55 | 19 | 16 | 1916785577 | 159500 | 536 |
| 56 | 18 | 14 | 1806689944 | 167224 | 552 |
| 56 | 18 | 17 | 1822994292 | 167224 | 544 |

At 55 and exactly 19 points these are all possible maxima. A separate marked-site certificate gives E≥540 for m=15 and is unnecessary for the two-neighborhood conclusion. The thresholds needed above are E≥533 for N=55 and E≥543 for N=56. A 56-family with m=15 has E≥534 and one with m=16 has E≥530. These last two inequalities on their own do not force an adjacent pair of degree twenty.

For N=56,m=14 the earlier upper E≤555 restricts E to 552,553,554,555. In particular at least 40 members have graph degree twenty. Every vertex has at least four neighbors of degree twenty: write D=Σ(20−g(v))≤16. A vertex with deficit e has at most D−e positive-deficit neighbors, hence at least (20−e)−(D−e)=20−D neighbors of degree twenty.

The two shores also admit a perfect matching to one another using disjointness edges. For any subset X of the first shore, its union with the second shore minus its neighbors is independent, so |X|≤|N(X)| by the independence ceiling. Hall's theorem applies. For k pairwise intersecting bridge members and either shore, the same independent-set argument forces at least k distinct neighbors in that shore.

[Actual support classification](../support26/ACTUAL19_AT55.md) · [Seven independent integer numerator replays](../support26/independent_actual19_all.log) · [Edge lower bounds](../support26/moments_from_price.log) · [56-member graph upper](EIGHT_DEFICIT.md) · [Finite encoding and controls](../finite/TWO_FULL_SHORES_CNF.md)
