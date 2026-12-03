# A 57-member obstruction has at most nineteen support points

Let F be 57 distinct four-sets with no three-petal sunflower, including those with empty kernel. Use the ordinary foundations and conclusions of ../global_moment/SUPPORT20.md and ../global_moment/SIX_STARS.md. We prove a new necessary inequality, writing nⱼ for the number of points of degree j,

    78 n₅ + 36 n₆ ≤ 14 n₁₄ + 15 n₁₅ + 56·1[n₁₆>0].

For each row R through y let s_y(R) count rows meeting R only in y, and let t_y(R) count other rows meeting R in three points including y. Put T(R) equal to the total number of other rows meeting R in three points. Then Σ_{y∈R} t_y(R)=3T(R) and Σ_{y∈R}(d_y+s_y(R))≥76+T(R). Call degrees five and six marked. At most one marked point lies in a row. All but at most one point contribute at most 23 to d+s. This follows from the uniqueness of a possible nonexceptional sixteen-link, as every R16 singleton is at most seven.

Consider a marked point v of degree m. Its link-disjointness graph is triangle-free and has e≤⌊m²/4⌋ edges, and Σ_{R∋v}s_v(R)=2e. Charge a companion y in R through v the integer

    c_y(R) = 3(23−d_y−s_y(R)) + t_y(R).

Summing the two row inequalities above gives Σ_{R∋v}Σ_{y∈R−v}c_y(R) ≤ 3(m²−7m+2⌊m²/4⌋), because the omitted t_v terms are nonnegative. To each charged incidence give score 6−2c_y(R) when m=5 and 4−c_y(R) when m=6. Every v of degree five generates at least 6·15−2·6=78 units of score. Every v of degree six generates at least 4·18−36=36 units.

For any companion y with d_y≤13 both scores are nonpositive since s≤8. A degree-fourteen companion supplies at most one per row and hence at most fourteen. The same bound of one per row holds at a degree-fifteen point whose largest singleton is at most seven. With a singleton of size eight its link separates into intersecting parts of sizes seven and eight by the prior B4 lemma. A nonexceptional degree-sixteen link separates into two intersecting parts of size eight. An exceptional R16 cannot contain a marked point as a link label. Its label degrees are four and six and each triple shares two points with three other triples. If R contains such a companion of a mark v, then d_v+s_v(R)≤2m−4≤8. Even the maximum 70 at the remaining three sites cannot reach 76+T(R)≥79.

Here are the bounds for a single intersecting side. At a companion of degree d with an intersecting side of n triples, the singleton for each row on the side is at most d−n. For each triple j in the side let t_j count the other side triples sharing a pair with j. A marked side label appearing q times can have degree m only if, on all those triples,

    2m−q + d+(d−n) + B ≥ 76+t_j,

where B=47 if d=15 and B=46 if d=16. Indeed the other q−1 rows containing the mark and its companion all fail to count toward the singleton at the mark. The two further companion sites each contribute at most 23 unless one is the unique nonexceptional sixteen-link, and that exception is already used up at a nonexceptional degree-sixteen companion. Multiple marked side labels never occur in the same triple. For all their incident triples insert d−n and t_j in the score as an upper bound. Enumerating the mark subsets of each literal seven- or eight-family and the two degree choices gives the following maxima.

|Degree of companion|Size of side|Maximum score|
|---|---|---|
|15|7|14|
|15|8|0|
|16|8|28|

Together these prove the asserted upper bound on total score. The independent checker uses the separately generated catalogue with eight seven-families and 46 labelled eight-families including isomorphic copies. The producer uses eight and three isomorphism representatives respectively.

At support 20 use Σnⱼ=20 and Σj nⱼ=228. The upstream moment constraint is ΣU(j)nⱼ−108 max(n₁₆−1,0)≥12996, where U(5),…,U(16) are 111,162,219,288,361,446,537,640,741,858,981,1116. Also 5n₅+6n₆+7n₇+n₁₆≤57 and 4n₁₆≤3Σ_{j≤14}nⱼ+4. There are exactly 833 integer profiles satisfying these constraints. Over this domain the minimum of the left side of the new inequality minus its right side is **33**. Thus support 20 is impossible. The preceding unrestricted reduction gives **16≤|⋃F|≤19**. On a 19-point ground set there are 3,876 four-subsets. This is specific to the 57-member obstruction and does not settle its existence.

Run `python3 check19.py` in this directory to replay the two integer checks. The earlier search for a separating inequality is contained in marks.py and simple.py. The checker requires the Python standard library and does not use a solver. The support theorem as a whole is an ordinary computer-assisted deduction.

## Elementary exclusion of the seven-cycle branch

In the disjointness graph G, every neighborhood is an independent set and α(G)≤20. If G also lacks five-cycles, the vertices at distance exactly two from v, together with v, are independent: an edge between two of them yields a closed odd walk of length five and hence a triangle or a five-cycle. There are at most nineteen such distance-two vertices. Write d=deg(v), k=20−d. The set D of vertices at distance at least three (including other connected components) has size at least 57−1−d−19=17+k. It has no edge to N(v), so α(G[D])≤k. A triangle-free graph with independence number at most k has at most k(k+3)/2 vertices. For the induction, remove a vertex and all its at most k neighbors. The remaining graph has independence number at most k−1. Adding k+1 to the previous bound gives the stated expression. This contradicts |D|≥17+k when k≤5. Thus every degree in G is at most fourteen.

Now use the exact identity ΣW=6Σ_R(58−deg_G(R)). If all graph degrees were at most fourteen this sum would reach 15048. For every point with degree d≤15 the upper table satisfies 5U(d)≤327d, and 5·1008≤327·16 for each exceptional R16. At most one further sixteen-link can increase this last scaled bound by 5·1116−327·16=348. Thus 5ΣW≤327·228+348<5·15048. This contradiction proves that G contains an induced five-cycle, independently of results classifying dense odd-girth-seven graphs.

## A disjoint neighborhood with at least as many rows as ground points

For support v=16,17,18,19 the integer degree and score constraints above imply moment caps 14620, 14310, 13886, 13416, respectively. Since ΣW=6Σ_R(58−deg_G(R)), in each case some row has at least v pairwise-intersecting disjoint neighbors. The neighbors avoid the row's four points, so this gives an intersecting v-member family on at most v−4 points with a disjoint anchor. Run `python3 check_neighborhood.py` for an independent reconstruction of the four maxima. The mandatory anchor in the nineteen-point case therefore has 19 or 20 disjoint neighbors spanning at most 15 points.

The integer incompatibility at support 20 is also proved in `Scalar.lean` over integer multiplicities with an explicit variable q between zero and one denoting the allowance for a nonexceptional sixteen-link. Each leaf of its finite case split uses an explicit nonnegative integer combination of hypotheses. Local charge and Ramsey arithmetic are in `Arithmetic.lean`; `scalar.log` and `lean.log` record the checks with Lean 4.26.0. These checks do not formalize the earlier classifications or the combinatorial derivation of the charge.
