# Upper bound 31 for the bounded-intersection rank-four problem

Let F be a finite family of distinct four-sets. Assume every two intersect in at most two sites and no three have all three pairwise intersections equal (empty intersections included). Then |F|≤31. We exclude 32 rows; heredity gives the result on arbitrary support. This is an ordinary computer-assisted proof for a restricted class. An unrestricted four-set family can have pairs meeting in three sites.

## Local links

At a site y of degree d, delete y from each incident row. The resulting triples have pairwise intersections of size at most one. Every label has frequency at most two, since three occurrences yield a sunflower with core containing y and that label. In the graph of intersecting triples, every vertex consequently has at most three neighbors. The graph of disjoint triples has no triangle. Every neighborhood in that graph is an intersecting set of at most four triples, because each member must meet all the others. Thus d≤1+3+4=8 and every exact singleton count s is at most four.

At d=8 the local disjointness graph has minimum degree four and is K₄,₄ by equality in Mantel's theorem. At d=7 the minimum degree is three. A shortest odd cycle of length g would be induced and any vertex outside it has at most two cycle neighbors: three neighbor gaps each have length at least two and one gap is odd, giving a shorter odd cycle. Summing the cycle degrees gives 3g≤14, impossible for g≥5. The seven-vertex graph is therefore bipartite. Its parts are three and four, and every vertex of the larger part needs all three neighbors in the other. Consequently a point of degree seven or eight has an intersection graph that is a disjoint union of two cliques. Every induced subgraph inherits the property of being a union of cliques. Within either K₄ part, the three other triples meeting a given triple meet it at three different sites.

## Exhaustion of the intersecting anchors

Write H for an intersecting subfamily of F, spanning U. Choose a smallest subfamily B of H still spanning U, and choose a private label in every row of B. Removing that label from each row gives distinct triples, since equal triples would violate the assumed bound of two on pair intersections in F. These triples still intersect pairwise and are sunflower-free, because the deleted sites belong to just one row of B. Every B is therefore a lift of an intersecting sunflower-free triple family with one new leaf per triple. After choosing B, all other rows of H are four-subsets of its unchanged support U.

The standard-library script ../low_moments/independent_base_census.py regenerates the input catalogue. From one triple it extends by one intersecting triple with up to two fresh labels, tests every triple of rows for a sunflower, and canonicalizes the point order by exhaustive permutations inside degree classes. All construction orders are covered by this procedure; a row intersecting the existing family has at most two new sites. The numbers of isomorphism classes at sizes 1 to 10 are 1,2,5,13,17,20,8,3,1,1; there are no children at size 11. The regenerated catalogue agrees byte-for-byte with ../low_moments/independent_models.txt.

For a lifted base, list every other four-set on U compatible with each base row and pair. Search extensions in a fixed order, retaining pair intersections of size one or two and excluding all equal-intersection triples. A graph coloring of the remaining compatibility relation gives an upper bound on the extension size in cap2_intersect.cpp. The independent cap2_replay.cpp simply visits candidates in increasing order without graph coloring, adding all four-sets that pass direct intersection tests against the entire current selection. Thus all intersecting H at target size occur, possibly multiple times.

For each core site y set b_y=6 if the local graph on core rows at y (edges mean the rows meet in two sites) contains an induced three-vertex path. Otherwise take b_y=8. The preceding local lemma gives d_y≤b_y throughout the ambient family. For R∈H and y∈R, let k count the other core rows that contain y and another site of R. Then s_y(R)≤min(4,d_y−1−k). The score

    B(H) = min over R∈H of Σ_{y∈R} [ b_y + min(4,b_y−1−k) ]

bounds from above the true sum of d_y+s_y(R) on at least one core row. The two implementations count k via rows and via the repeated partners of y in R respectively. These agree because no pair of points can occur in three rows. Their results for 11 and 12 core rows are given below. Neither finds an intersecting core of size 13.

|Core rows|Span|Number of embeddings in the joint catalogue search|Highest B(H)|
|---|---|---:|---:|
|11|10|265103|37|
|11|11|43704|34|
|11|12|624|34|
|12|10|19398|34|
|12|11|962|32|

The numerical upper bounds can also be used with only their maxima, 37 for size eleven and 34 for size twelve. The individual embeddings count different spanning-base choices and labelings and are not an isomorphism-class count.

## Elimination at 32

The 13-row exhaustion implies that disjoint neighbors of any row number at most 12, since those neighbors are intersecting. Its closed meeting neighborhood has at least 20 rows. The exact row identity with pairwise intersection at most two is Σ(d+s)=2|N[R]|+2, by counting the singleton and double intersections of R. Thus every row has Σ(d+s)≥42, contradicting the core-row upper bound 34 for any intersecting twelve-subfamily. Repeating with at most eleven disjoint neighbors gives Σ(d+s)≥44, contradicting the upper bound 37 for any intersecting eleven-subfamily. Now every row has at most ten disjoint neighbors, and Σ(d+s)≥46.

If some used site had degree at most six, Mantel's theorem in its local disjointness graph would give a row with singleton count at most three. Its total row score would be at most 9+3·12=45. Thus every point has degree seven or eight. Each degree-seven site contributes at least 35−2⌊49/4⌋=11 to the total deficit Σ(12−d−s) over incident rows. Every row contributes at most 48−46=2, so there are at most five degree-seven sites. On the other hand, since the degree sum is 128, the count of degree-seven points is divisible by eight. Every site therefore has degree eight.

Form J on the 32 rows, joining precisely the pairs meeting in two sites. At any row R, each of its six point pairs determines one distinct neighbor. Indeed if y∈R the other three triples in its K₄ part at y meet the residual triple in all three distinct sites. Two neighbors at R indexed by pairs sharing y are adjacent, because they belong to that same K₄ at y. Every edge of J thus has at least four common neighbors. Two nonadjacent vertices at distance two have at least five common neighbors: at their intermediate vertex the two index pairs are complementary, and the other four pairs meet both. From R, each of its six neighbors sends at most one edge outside its closed neighborhood. Each vertex at distance two requires five such edges, so there is at most one second-layer vertex. A vertex at distance three would be adjacent to this second-layer vertex and share at least four neighbors with it; at least five of its six neighbors are already in the first layer and hence cannot neighbor a third-layer vertex. Each component therefore has seven or eight vertices. The only partition of 32 by these numbers consists of four components of size eight.

In a component of order eight, J is K₈ minus a perfect matching. Any point occurring in the component occurs in an entire K₄ part at that point. Both K₄ parts of the point cannot lie in this component: if all eight rows contained the point, a cross-part edge of K₈ minus a matching would give two residual triples in different parts meeting in another label. Thus each component has exactly eight sites, each appearing four times. For such a site, its twelve incidences with companion sites in the component use exactly six distinct companions twice each. Hence the never-cooccurring pairs of sites on that component form a perfect matching. Two components share at most two sites: on three shared sites every one of the three pairs must be absent in at least one component (otherwise its global codegree is at least four). The union of two matchings cannot cover that triangle. Each of the eight sites of a component must recur in one of the three others, as it has global degree eight. Those components together can receive at most six different sites from the first, a contradiction.

## Replay

Use a C++20 compiler. In this directory compile cap2_intersect.cpp and cap2_replay.cpp with -O3. The producer takes three arguments, the target 11, 12 or 13, the generous span ceiling 26 and the mask-output flag 0. The other implementation takes no arguments and covers all spans of all bases. Feed ../low_moments/independent_models.txt to standard input. The stored logs are cap2_11.log, cap2_12.log, cap2_13.log and cap2_replay.log. The table does not depend on any solver, bounded wall time or external intersecting-rank-four census.
