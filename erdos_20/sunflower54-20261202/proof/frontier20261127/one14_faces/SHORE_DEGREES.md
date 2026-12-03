# A direct minimum point-degree test inside an intersecting family

Let H be any finite simple family with no three-set sunflower, and let d(x) be its point degrees. Write P for the number of intersecting unordered pairs of distinct members. Then

    2P ≤ Σ_x [ binom(d(x),2) + floor(d(x)²/4) ].

For a point x, form a graph on the d(x) members that contain it. Join two vertices precisely when their intersection is the singleton {x}. A triangle would be a three-sunflower with core {x}, so Mantel's elementary graph bound gives at most floor(d(x)²/4) such pairs. On summing these edge counts over x, each singleton-intersection pair is counted exactly once. On the other hand, Σ_x binom(d(x),2) counts every member-pair with multiplicity equal to its intersection size. Adding the two sums counts each singleton-intersection pair twice, and each pair having at least two common points at least twice. This proves the inequality on arbitrary ground sets and for arbitrary ranks.

If H consists of twenty pairwise-intersecting four-sets, some point occurs in at least eight members. Otherwise d≤7 for all points, and binom(d,2)+floor(d²/4) ≤ 33d/7 for d=1,...,7. The right side would be at most 2640/7 < 380 = 2 binom(20,2). Similarly, for nineteen pairwise-intersecting four-sets at least one point has degree at least seven: at d≤6 the summand is at most 4d, giving 304 < 342. The nineteen- and twenty-neighborhood classifications in the surrounding proof give separate upper multiplicity restrictions. These direct lower bounds use only double counting and Mantel's inequality. No priority claim is made for the inequality.

## The bound eight is sharp

The minimum possible maximum degree among **all intersecting, three-sunflower-free families of exactly twenty distinct four-sets is eight**. The ground set is unrestricted. Take five disjoint two-point sets P₀,...,P₄, with subscripts modulo five. For each i form the four sets containing both points of Pᵢ and one arbitrarily chosen point from each of Pᵢ₊₁ and Pᵢ₊₂. There are 20 distinct rows on 10 points. Every point occurs four times at its own pair and twice at each of the two immediately preceding pairs, for degree eight.

More generally, let T be a tournament. Attach to each vertex i a disjoint pair Pᵢ. A row based at i consists of the whole of Pᵢ together with one chosen point from each Pⱼ for which i points to j. This family is intersecting. Two rows based at the same vertex share its pair, and between different bases the tournament edge ensures the source row meets the entire pair in the target row.

Every three distinct rows have a point occurring in exactly two, which precludes a sunflower. With a common base, some binary choice differs across the three rows, so one of the alternatives occurs exactly twice. With exactly two rows of one base, choose a member of their base pair absent from the third row. For three different bases, the tournament they induce contains a vertex with exactly one incoming edge. Indeed its three indegrees sum to three, and if none were one then all would be either zero or two. At that vertex's base pair, the row from the incoming neighbor selects one point and the other row selects none. The selected point occurs in precisely two of the three rows.

On any regular tournament with 2r+1 vertices and r≥1, the construction is (r+2)-uniform, has (2r+1)2ʳ rows, and each point has degree 2ʳ + r2ʳ⁻¹. Such a tournament exists by directing i to the next r vertices on a cycle of length 2r+1. The twenty-row example is r=2. Its sets can equivalently be written as the two translation orbits of {0,1,2,5} and {0,2,5,6} in the additive group modulo ten, with Pᵢ={i,i+5}. The tournament construction on the five pairs gives an ordinary proof of every required property. [Explicit ten-point example and exhaustive cyclic controls](shore_eight/cyclic.json)

The sharp auxiliary extremum describes an abstract intersecting twenty-family. The explicit cyclic example has exact extension maximum 47, so it cannot occur in a 55-member family. Other intersecting families of maximum degree eight require separate analysis. [Exact extension theorem](TOURNAMENT_EXTENSION.md) A focused search for this degree extremum on 27 November did not identify a priority source. The known bound 27 for the cardinality of an unrestricted intersecting four-family is a different extremum. [Axante et al.](https://arxiv.org/abs/2609.06175)

[Concrete Lean construction](shore_eight/CyclicTwenty.lean) · [Lean 4.26.0 kernel receipt for all five properties](shore_eight/lean_receipt.json)
