# A family of 55 rows has maximum point degree at most eighteen

A point of degree nineteen in a family of at least 55 distinct four-sets avoiding three-petal sunflowers would have triple link P10 on a six-set Y and P9 on a disjoint six-set Z. Its ordinary neighbors have degree at most 15 and their links contain no intersecting nine. An external point has degree at most 14 and its link contains no intersecting eight. If at least twelve of the fixed root rows miss a row, the full disjoint neighborhood of that row has size at most eighteen. These are the same ordinary structural inputs used in the [degree-twenty proof](../single20/SINGLE_TWENTY.md). The degree-nineteen certificates use neither the degree-twenty mixed-row bound nor the degree-twenty conclusion.

| Exhaustive branch | Integer gap |
| --- | ---: |
| No internal four-set on Y | 6,423,560 |
| No internal four-set on Z | 4,727,872 |
| Internal four-sets on both sides, orbit 6 | 1,971,644 |
| Internal four-sets on both sides, orbit 7 | 3,778,570 |
| Internal four-sets on both sides, orbit 8 | 1,389,920 |
| Internal four-sets on both sides, orbit 9 | 2,965,738 |

The automorphism group of P10 acts transitively on four-subsets of its six sites, and the group of P9 has four four-subset orbits. The last four lines fix one internal row on each side and admit arbitrary additional rows. They use only the first-order complete physical point-link projections and allowable intersection counts. The first two lines impose the second-order trace and unnamed-overlap constraints together with the complete configurations on the nonempty side. All price computations target 55 rows. A positive gap gives a contradiction by an integer linear combination of valid inequalities. [Orbit construction](../../frontier20261120_push/boards56/interior56.py) · [Model and costs](price19.py) · [Empty Y replay](recheck_s0.log) · [Empty Z replay](recheck_s1.log) · [Both-internals costs](both.log)

Together with the 20-root exclusion and the rank-three maximum 20, these six cases imply the degree ceiling 18 at cardinality 55. For a larger family with a degree-19 or degree-20 point, retain all rows at that point and fill to 55 with arbitrary other rows. This preserves the complete point link. The result is an ordinary computer-assisted structural theorem; lower root degrees still have to be treated for an unrestricted upper bound of 54.

A separate full-star check eliminates all degree-15 partners of a degree-nineteen root and gives an ordinary-site ceiling 14 in that branch. It considers both possible positive common graphs and uses no cardinality assumption on the support. [23 candidate physical types and 92 marked domains](degree15/closed.log)
