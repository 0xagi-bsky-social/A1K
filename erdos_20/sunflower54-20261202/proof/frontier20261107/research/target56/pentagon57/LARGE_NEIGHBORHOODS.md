# Forced disjointness degrees at seventeen, eighteen and nineteen sites

For a hypothetical 57-row family on V sites the disjointness graph has a vertex of degree at least 18, 19, 20 for V=17,18,19 respectively. In the last case the neighborhood is an intersecting family of exactly twenty actual rows and spans at most fifteen sites. In particular the independence number on this branch is exactly twenty.

Write M for a putative upper bound on every disjointness degree in the graph. Every row R needs sum of its four point contributions d+s at least H+T(R), with H=2(57−M)+2. All previously proved caps on contributions hold, including 23 at all points except the possible unique nonexceptional degree-sixteen root, which can contribute 24. For a point of degree d the triangle-free link graph has a row with singleton count at most floor(d/2). It follows that d+floor(d/2)+70≥H. Let b be the largest integer in 4 through 15 with 2(b+min(8,b−1))+47<H. No two points of degree at most b share a row. The low-incidence proof in ../global_moment/SUPPORT23.md consequently yields Σ_{d≤b} d n_d+n₁₆≤57. That proof uses only noncooccurrence of marked sites in a row and the packing maxima of the I8 and R16 models.

In the score proof of ../degree57advance/SUPPORT19.md retain the same incidence charge c=3(23−d−s)+t. The total of companion charges over a marked point of degree m is now at most 3(m²+(69−H)m+2 floor(m²/4)). Its score at degree five increases from 78 to 78+30(H−76), and at degree six from 36 to 36+18(H−76). For H≥78 the old per-row score caps of 14 and 15 per companion of degree fourteen and fifteen remain valid. On the nonexceptional sixteen-link, apply the local marking test at threshold 78. Its two eight-sides have caps 20 apiece, in place of 28 at threshold 76. Exceptional R16 links still cannot contain a mark. The literal-model checker forced.py additionally computes the caps 8,0 for the seven- and eight-sides of a degree-fifteen link, though the loose fifteen bound suffices for this sieve. Thus the necessary inequality becomes

    [78+30(H−76)] n₅ + [36+18(H−76)] n₆ ≤ 14 n₁₄ + 15 n₁₅ + 40·1[n₁₆>0].

Enumerate degree multiplicities with V sites and 228 total incidences, with the strengthened low-incidence inequality, previous hub incidence inequality 4n₁₆≤3Σ_{d≤14}n_d+4, the preceding score inequality, and moment lower bound 342(58−M). The old moment caps U(d) from SUPPORT20.md, with the penalty of 108 for all but one sixteen-link, suffice. forced.py iterates all multiplicities. Its sole objective pruning uses the chord majorant for (9/2)d², and is valid over the entire remaining interval. The results for M=V are as follows.

| V | H | minimum point degree | b | surviving profiles with old caps |
|---:|---:|---:|---:|---:|
| 16 | 84 | 10 | 10 | 15 |
| 17 | 82 | 8 | 9 | 1 |
| 18 | 80 | 7 | 8 | 0 |
| 19 | 78 | 6 | 8 | 0 |

The sole profile at V=17 contains four degree-eight points, twelve degree-fifteen points and one degree-sixteen point. In every row at an eight-point, s≥4 because the other three contributions are at most 70. Mantel on eight link triples gives sum of the eight s-values at most 32, so all are exactly four. Every such row must reach 82 and therefore needs the unique contribution of 24. The four eight-points occur in 32 distinct rows, which cannot all contain the unique possible sixteen-point. This rules out the last profile.

An optional sharpening gives U(9),U(10),U(11),U(12)≤359,442,533,636. If the link misses the Mantel maximum by at least one edge, use P≥d−8 in W=3d²+6e−2P. At equality it splits into the balanced independent parts. The exact repeated-pair minima for intersecting triples in parts of sizes 4,5,6 are 0,2,3 and are recomputed from the prior finite rank-three catalogue by forced.py. Ten profiles still survive at V=M=16 with these improved caps.

Run python3 forced.py to reconstruct the local scores and both complete finite profile sweeps in forced.json. The argument leaves the unrestricted global cardinality upper at 57.
