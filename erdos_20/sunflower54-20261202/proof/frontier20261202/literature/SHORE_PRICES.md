# High-multiplicity points in disjoint neighborhoods at size 55

Let H be the disjoint neighborhood of a member of a 55-member ordinary sunflower-free family of four-sets. Its members are pairwise intersecting, since two disjoint members of H together with the original row would be a sunflower. H lives on at most fourteen sites. At sizes 19 and 20 its maximum point degree is at most eleven. [Support bound](../../frontier20261127/support26/ACTUAL18_AT55.md) · [Degree cap](../../frontier20261127/board17_general/ELEVEN_IN_NINETEEN.md)

* At size 18 or greater, H has a point in at least eight members. This first assertion holds for every intersecting sunflower-free family of four-sets on an arbitrary ground set. The sharp size when all degrees are at most seven is 17. [Proof and example](SHARP_SEVEN.md)
* At size 19 or 20, at least two distinct points occur eight or more times in H. These conclusions also apply to any intersecting sunflower-free family of the indicated size on at most fourteen sites with maximum degree at most eleven. [Twenty-row check](SHORE_TWENTY.md)
* At size 20 the sum of positive excesses Σₓ max(0,d_H(x)−7) is at least four. When Δ(H)=8 at least **seven** points attain eight. When Δ(H)=9, one nine together with just one eight is excluded. A deletion test gives additional restrictions: upon deleting any two rows of H there must remain a point of degree at least eight, by the preceding 18-row theorem.

For nineteen rows and a unique point p of degree ≥8, its degree is between eight and eleven. Exhausting its complete physical degree-d link and finishing to 19 rows places the cap seven on the thirteen satellite sites. Two independent extension procedures use the same catalogue. The first applies the joint integer marked-link upper bound (at n=19 the target is 1026) and row capacity, then colors the exterior clique search; the second covers every root directly using residual per-row capacities. All table entries describe completed traversals with zero extensions. [Score test](shore20_prices.py) · [First search](shore20_single.cpp) · [Second search](shore20_independent.cpp) · [Score census](two_high19_prices.log)

| d(p) | Complete links | Requiring first exterior test | First nodes | Second nodes |
| --- | ---: | ---: | ---: | ---: |
| 8 | 8,480 | 3,798 | 1,038,062 | 193,540 |
| 9 | 12,968 | 7,822 | 701,392 | 163,125 |
| 10 | 11,390 | 8,293 | 287,182 | 100,659 |
| 11 | 5,459 | 4,631 | 43,934 | 20,489 |

[First degree 8](two_high19_replay8.log) · [Degree 9](two_high19_replay9.log) · [Degree 10](two_high19_replay10.log) · [Degree 11](two_high19_replay11.log) · [Second degree 8](shore19_one8_d8.log) · [Degree 9](shore19_one8_d9.log) · [Degree 10](shore19_one8_d10.log) · [Degree 11](shore19_one8_d11.log)

For the twenty-row multiplicity count, fix a degree-eight root and cap the other points at eight. Permit at most five of the other points to attain eight. In a branch with k missing rows let uᵥ be the least of k, the number of remaining available rows through v, and its residual degree capacity. If q additional points may reach their maximum, subtract one from the total remaining incidence allowance for each point beyond q whose full uᵥ would fill its capacity. This gives an upper bound on the available incidence within any subset of sites. The resulting direct search over all 8,480 roots visits 5,942,417 nodes with zero completions. Independently restricting to at most four or at most five total eights also gives zero completions; in the latter case there are 5,791,440 nodes. For a degree-nine root with at most one additional eight and all other degrees at most seven, the same test covers 12,968 roots and returns zero after 179,134 nodes. Together with the two-point conclusion this proves the excess floor four in every case. [At most six eights](twenty_max8_h6.log) · [At most five](twenty_max8_h5.log) · [At most four](twenty_max8_h4.log) · [One nine with one eight](twenty_9_8.log) · [Exact-supply check on the three-eight border](three_eights_at20.log)

Summing by the disjointness degree j(R) yields a whole-family necessary inequality. Write tₓ(R) for the number of disjoint neighbors of R through x, E for the number of disjoint pairs, and Δ_R=20−j(R). The lower excess price is at least max(0,3−Δ_R,4−2Δ_R) at every member, since j(R)≤20. Thus Σᵣ,ₓ max(0,tₓ(R)−7)≥max(0,2E−935,4E−1980). At E=525 this forces at least 120 excess units.

The full twenty-row position gives a stricter conclusion: every such neighborhood in a 55-member family has at least two sites of multiplicity nine or more. [Two nine-fold sites](TWENTY_HIGH.md)

These are local restrictions inside a possible 55-member family. Excluding that family globally is a separate open obligation. [Current ordinary upper bound](../UPPER55.md)
