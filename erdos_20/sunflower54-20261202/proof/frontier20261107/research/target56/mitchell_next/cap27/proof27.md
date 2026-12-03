# The bounded-intersection rank-four maximum is at most 27

Let F be a finite set of distinct four-element sets, all pair intersections of size at most two. It contains no three distinct sets with all pairwise intersections equal, including the empty intersection. Write N=|F| and m for the largest intersecting subfamily. On arbitrary finite support, **24 ≤ M(4,2) ≤ 27** in Mitchell's notation. The upper bound below is an ordinary computer-assisted proof. The lower bound and independent-set transfer use the Lean artifacts linked below. The upper bound has no end-to-end Lean certificate.

The [Mitchell version 2 comparison](https://zenodo.org/records/20693260) gives 24–46 for this convention and the exact intersecting maximum 12. The [previous cap-two proof](../../overlap2/CAP2.md) independently reconstructs that 12 and checks a 24-member family. A larger restricted family contains a 28-member subfamily, so it is enough to exclude N=28.

## Maximum intersecting cores

A row R misses at most m other rows, since they form an intersecting subfamily. Write d(x) for the point degree and s(x,R) for the number of other rows whose intersection with R is exactly {x}. The score identity is
[
  sum_{xin R}(d(x)+s(x,R))=2(N-d_D(R))+2,
]
where d_D(R) counts disjoint rows. The [private-point base enumeration and score](../../degree57advance/CAP2_BOUND31.md) enumerate all maximum intersecting subfamilies H, retaining H only at score threshold 2(28−m)+2. The [original trace-cover argument](../../overlap2/CAP2.md) then bounds the number of possible outsiders. It applies to arbitrary support. Its real linear program proposes only weights. The verifier charges integer deficits against individual trace capacities.

|m|passing marked embeddings|core orbits|surviving orbits after integer covers|
|---|---:|---:|---|
|12|1,100|4|none|
|11|7,998|15|none|
|10|10,474|85|none|
|9|21,177|95|89 only|

The increasing-order independent enumeration [matched the full multisets](ordered.log). For the table, [the high-case replay](replay_high.log) and [the nine-case replay](replay_nine.log) check the direct and conditioned covering data. The latter has exactly one open root, intentionally. In the number-of-empty-traces split, e wholly external rows must each meet every other outsider, since that outsider misses a member of H. Thus e contributes a fixed debit to intersecting groups of outsiders. The checker also charges e in every inequality involving the original empty variable. [Split verifier](split_empty.py). Core 89 consists of all eight rows through a point plus one transversal on the same 13 sites. This table needs no exhaustion for smaller m. For m≤8 every disjoint neighborhood already has size at most eight.

## Point supports and disjoint neighborhoods

At a point x, delete x from the rows through it. The residual triples meet pairwise in at most one site, and each other site occurs at most twice. The graph of meeting triples has maximum degree three and independence number at most two. The [local point lemma](../../degree57advance/BOUNDED_INTERSECTIONS.md) gives d(x)≤8 and s(x,R)≤4. When d(x)=8, the complement graph is K4,4 by Mantel equality. The two resulting four-triple cliques have disjoint supports, and each uses six sites, exactly one per edge of its K4. Thus the eight-row star spans 13 sites, every partner co-occurs with x twice, and all degree-eight stars have the same isomorphism type.

For any 28-row example, m≤9 by the table. If a used point had d≤2, its local disjointness graph has a vertex of degree at most one. Some incident row would have score at most 3+3·12=39, below 40. Hence 3≤d≤8. Every row with nine disjoint mates avoids the whole 13-site support of a degree-eight star, because its nine mates realize orbit 89. If the total support is v, any fixed star admits at most E(v) wholly external rows, with E=0 for v≤16, E=1 at v=17,18, E=3 at v=19 and E=9 for v≥20. On five or fewer exterior sites two four-sets would meet in at least three. On six sites their complementary pairs must be disjoint. For larger v, all wholly external rows are disjoint from any one star row and hence are an intersecting family of size at most nine.

Let n_d count the sites of degree d and let k=n_8. Then sum d n_d=112. The number of rows with nine disjoint mates is at most min(28,k E(v)). Mantel bounds each sum of s(x,R) at x by 2 floor(d²/4). Consequently
[
 sum_d n_dig(d^2+2lfloor d^2/4floorig)
  ge 28cdot 42 - 2min(28,k E(v)).
]
[Integer enumeration of all degree profiles](profiles.py) leaves 293 profiles, on 14 through 19 sites. There are at least two degree-eight sites. At v=14,15,16,17,18,19 the respective minimum values of k are 14,7,2,5,8,8. [Exact counts](profiles.log). This includes the k=0 case automatically. It also handles m≤6 without any Ramsey theorem.

## Two degree-eight centers

**Some two degree-eight centers co-occur.** Pad with unused sites to 19. Write p for one center and normalize its unique star. Its automorphism group is the interchange of the two wings and all permutations of each of their four rows. It is transitive on the twelve partner sites, so fix one partner q. The two shared rows through p,q are A and B. At q they lie in a common four-row clique. In the two other rows of that clique, the two labels of A outside {p,q} match bijectively to the two such labels of B. Both new rows also contain the same further label outside A∪B. The other clique at q is any four-triple tetrahedral wing on six remaining distinct sites. [Complete construction](star_geometry.hpp). The six residual edge labels can be assigned in all 6! orders. Sorting the four resulting triples leaves one assignment per row-permutation orbit.

Test compatibility with the first star, then reduce under permutations preserving p, q and the first star, including permutations of the six padding sites. The [finite group generator](group.py) builds the 96-element interior stabilizer and adjacent transpositions of the exterior sites. The [enumerator](pairs.cpp) traverses its full orbits. There are 655,917 passing second stars before reduction, in 533 orbits.

Both centers already have their full eight rows. Enumerate additional four-subsets avoiding the two centers and test against all fixed rows. Two choices must obey the pair cap and avoid a sunflower with every currently fixed row. A proper coloring of the compatibility graph gives an upper bound on further simultaneously selectable choices. The recursive search updates compatibility after every chosen row. The score bound uses d≤8, or ≤6 if the local meeting graph contains an induced three-vertex path. This latter rule follows from the cliques characterization at degrees seven and eight in the [original point-link proof](../../degree57advance/CAP2_BOUND31.md). On 19 sites the disjointness cap is nine. A branch reaching the work limit is reported as open. The [complete result](pairs19.summary) is 4,624 calls, zero open and zero examples. [Every orbit and its return status](pairs19.log).

**No two degree-eight centers co-occur.** Their eight-row stars are row-disjoint, so k≤3. The profiles force exactly 16 real sites and at least two such centers. Choose p and a second center q outside the first star. All rows with nine disjoint mates would require at least 17 sites, so the disjointness cap now improves to eight. A second eight-star comprises two tetrahedral wings on disjoint residual six-site supports chosen from the other 14 sites. First enumerate all 90,090 single wings, in 175 orbits under the 1,152 first-star automorphisms and the permutation of the two unused sites. After compatibility checks on the first wing, there are 125,160 second-wing choices. Counting both orders of the two wings is harmless.

All sites in either star other than p,q co-occur with a degree-eight center and consequently have final degree at most seven in this case. An induced three-vertex path in a partial point link again caps its degree at six. These degree caps must sum to at least 112. Of the candidates, only one labelled joint board passes these and the score and compatibility checks. Its completion closes in 37 calls. [Generator and exact verifier](nonmeeting.cpp) · [complete log](non16.summary). This covers both alternatives and excludes 28.

## General sunflower families

For any unrestricted simple four-uniform three-sunflower-free family, make a graph with edges exactly at intersection size three. Every independent class has at most 27 members by this theorem. After removing d rows, any two-coloring therefore implies N≤54+d. In particular bipartiteness implies the upper 54 and bipartiteness after at most two deletions implies the upper 56. At N=57 every odd-cycle transversal has size at least three. [Generic Lean transfer](Defect.lean), [observed Lean 4.26.0 axiom check](defect_lean.log). Its independent-set input is the ordinary finite proof above. Neither class condition is known for all unrestricted families.

## Independent finite checks and a smaller-board corollary

[The second adjacent-star constructor](parity_boards.cpp) generates each tetrahedral wing by choosing a perfect matching of the six edge labels and a parity class among the eight transversals of its three pairs. Its full 655,917 labelled stars equal the expansions of the 533 stored representatives, with zero missing or extraneous stars. [Comparison](parity_boards.log). A [separate reverse-order depth-first search](independent.cpp) reconstructed the 533 boards and tested the endpoint in 51,560 calls, with no remaining cases. [Result](adjacent_independent.summary). These are different implementations on the same workstation.

The same boards yield another ordinary theorem directly relevant to the 19-point ambient obstruction. A restricted family on at most 19 sites containing two co-occurring degree-eight centers has at most **24** rows. To see this, retain both full stars when taking a 25-row subfamily. Give every row the universal disjointness cap 12 (Mitchell's intersecting upper), then run the reverse-order search at target 25. Of 533 boards, 532 closed on the first budget. The remaining board closed in 99,836 nodes. [First run](n27/adj25.summary) · [final board](n27/adj25_final.summary). This theorem gives no new unrestricted lower example. It forces the degree-eight centers of any 25-, 26- or 27-row independent color class in an ambient 57-row family to be pairwise nonco-occurring.

### Minimal replay of the 28-row exclusion

Run `python3 ordered.py`, `python3 verify_roots.py` and `python3 profiles.py` from this directory. The ordinary C++ checks use C++20, at optimization level O3. Build `pairs.cpp` then run it with arguments `19 50000` and stdin `pairs19.in`. Build `nonmeeting.cpp` then run it with argument `100000` and stdin `non16.in`. The corresponding group files can be regenerated with `python3 group.py 19` and `python3 non_group.py`. The parity cross-check reads `pairs19.in` and `pairs19.log` in its working directory. The reverse search takes `28 9 19 1000000 pairs19.log`; it reads the eight initial masks from `star8.txt`. For the 25-row corollary use `25 12 19 80000 pairs19.log`, then `25 12 19 10000000 n27/adj25_remaining.txt`. The root and profile verifiers use only the Python standard library. The hand proof of the universal eight-site link bound and the 71 private-point-base classification are inherited dependencies, named above.
