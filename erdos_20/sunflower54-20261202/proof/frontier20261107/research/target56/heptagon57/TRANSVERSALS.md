# Every small deletion leaves a pentagon

For a hypothetical 57-row family let G be its disjointness graph. Use α(G)≤20 and the ordinary reduction to δ(G)≥13 obtained by excluding degree twelve in the zero-overlap and one-overlap cases. A pentagon transversal is a set of rows meeting the vertex set of every five-cycle of G.

| Ground-set support | Upper bound on ΣW | Disjoint pairs ≥ | Every pentagon transversal has size ≥ |
|---:|---:|---:|---:|
|16|14,620|435|5|
|17|14,310|461|6|
|18|13,972|489|7|
|19|13,662|515|8|
|20|13,324|543|9|

The last row applies if support 20 is being retained as a candidate in the upstream support reduction. The existence of two vertex-disjoint pentagons also holds for every size in this table. Indeed, given a pentagon, remove its five vertices. Every exterior vertex has at most two neighbors on a triangle-free pentagon. The resulting 52-vertex graph H has minimum degree at least 11. If H had no five-cycle, Theorem 3 of Letzter and Snyder, followed by the independent-translate argument in [C5_REQUIRED.md](C5_REQUIRED.md), would give α(H)>2·52/5>20.

For the table, the exact identity in [DEGREE_FOURTEEN.md](../low_moments/DEGREE_FOURTEEN.md) gives ΣW = 6(57²−2e(G))+6·57 = 19836−12e(G). Maximize the sum of the pointwise upper caps from [SUPPORT20.md](../global_moment/SUPPORT20.md) under the degree sum 228, the exceptional-root penalty 108·max(0,h−1), the low-incidence inequality and the hub inequality. Here h is the number of degree-sixteen points. [transversal.py](transversal.py) implements a finite recursion by point degree and prints the table. The listed edge lower bounds round upward.

Let S be a pentagon transversal of size t≤13, and H=G−S. Write m=13−t. For a vertex of H, its d neighbors are independent, hence m≤d≤20. Its distance-two vertices together with the vertex itself are also independent, since H contains neither a triangle nor a five-cycle, so their count is at most 20.

Lemma 1 in Shearer, *The independence number of dense graphs with large odd girth* (1995), lower-bounds α(H) by the sum over vertices of d/(1+d+d₂), where d₂ counts vertices at distance exactly two. Hence 20≥Σ d/(20+d). For clarity, independently draw a uniform random ordering of the vertices and select each vertex whose least-ranked vertex within distance two is one of its neighbors. Two adjacent selected vertices would each supply a neighbor in the other's radius-two ball. The lower-ranked of the two minima must be the minimum for both vertices, giving a common neighbor and a triangle. The selected set is therefore independent, and the inclusion probabilities give the inequality. [Primary source, Lemma 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1n2)

For m≤d≤20 one has d/(20+d)≥(d+m)/(2(20+m)), by (20−d)(d−m)≥0. Therefore

    2e(H) ≤ 800 − m(17−t).

Deleting t vertices discards at most 20t edges, giving the last column. A stronger check for any specifically marked S retains its actual degrees, its internal edges, and the maximum number b of neighbors any outside vertex can have in S. Whenever the residual minimum degree has the resulting lower bound m=13−b≥0, a necessary condition for S to hit every pentagon is

    2e(G) ≤ 2 Σ_{v∈S} deg(v) − 2e(G[S]) + 800 − (13−b)(17−t).

Thus the table applies to arbitrary deleted rows and gives further tests when the deleted configuration is known. These restrictions concern hypothetical 57-row families and do not establish an upper bound of 56.
