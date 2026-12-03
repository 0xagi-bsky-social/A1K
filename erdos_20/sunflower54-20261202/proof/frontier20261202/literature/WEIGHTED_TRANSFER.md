# Specialization of the weighted intersection theorem

For a probability distribution µ on the members of an ordinary three-sunflower-free family of four-sets, put α=Σµ², let mₓ be the mass of members containing x, and let D be the ordered mass of pairs of disjoint members. Write P=Σmₓ² and Sⱼ for the ordered mass of distinct members intersecting in j points. With this normalization the two forms of Theorem 2.2 specialize to 3P≥2+4α and 3P≥4(1−D)+4α. Theorem 2.4 supplies a fractional cover of cost at most 6M/(M+2) for M rows. At M=55 or 56 on eighteen sites, assigning every site weight one quarter gives cost at most 9/2. [Primary paper](https://zenodo.org/records/24683785) · [Downloaded text, pp. 2–3](weighted.txt) · [Author's Lean source and upstream receipts](https://zenodo.org/records/24683850)

The first weighted inequality follows on the present boards for every choice of µ using existing elementary estimates. Since Σmₓ=4 and there are at most eighteen sites, Cauchy gives P≥8/9. Distinct rows of positive intersection contribute at least one, and a diagonal pair contributes four, so P≥1−D+3α. Triangle-freeness of the disjointness graph gives D≤1/2 by the weighted clique inequality. Thus P≥1/2+3α. The first bound suffices for α≤1/6 and the second for α≥1/10. This covers the simplex, including all distributions concentrated on proper subfamilies.

The refinement records more information. Direct expansion gives

    3P−4(1−D)−4α = P−2S₁ + 2S₃.

For each x consider the graph on members through x joined when their full intersection is {x}. It is triangle-free. The local weighted clique inequality, followed by summation over x, gives P≥2S₁. For uniform weights in a family of N members, let E count disjoint unordered pairs and T count unordered pairs meeting in three elements. Mantel's integer parity adjustment gives

    3 Σₓ dₓ² + 8E ≥ 4N(N+1) + 4T + |{x : dₓ is odd}|.

The graph joining pairs that meet in three elements has independence number at most 26 on the 17- and 18-site boards, by the prior cap-two computation. Turán's theorem on its complement gives T≥32 at N=55 and T≥34 at N=56. A stronger linear condition uses the degree ℓᵣ of each row R in this graph. Each of R's four triples is contained in at most one other member, so ℓᵣ equals the number of its four occupied triple cells. The Caro–Wei inequality therefore gives Σᵣ60/(1+ℓᵣ)≤1560 on both boards. Both conditions depend on the cap-two input. [Cap-two proof on at most nineteen sites](../../frontier20261107/research/target56/mitchell_next/cap27/PROFILE_JOINS.md)

The refined weighted inequality also has a test for two groups of partially placed members. Fix x and two disjoint groups of its incident rows. Write a,b for the group sizes, e₁,e₂ for the two internal counts of edges meeting in {x}, and h for the across-group count. Applying the weighted graph inequality with a uniform nonnegative weight on each group gives a quadratic form with diagonal coefficients a²−4e₁ and b²−4e₂ and off-diagonal coefficient ab−2h. Hence if 2h>ab, one must have

    (2h−ab)² ≤ (a²−4e₁)(b²−4e₂).

For example a proposed partial budget a=3, b=6, e₁=2, e₂=0, h=13 passes the aggregate unweighted Mantel cap (15 edges on nine vertices) and each separate group cap. It fails the two-weight test because 64>36. A full physical link already certifies the triangle-free hypothesis; the test can cut an unrealized projection earlier. The derivation is compatible with zero row weights and arbitrary deletions.

The integer refinement gives the sharp size 17 for intersecting families of maximum degree seven, and stronger point-multiplicity constraints on the disjoint neighborhoods of a possible 55-member family. [Sharp degree-seven extremum](SHARP_SEVEN.md) · [Multiplicity constraints](SHORE_PRICES.md) [Nineteen-member proof](SHORE_NINETEEN.md) · [Twenty-member proof](SHORE_TWENTY.md)
