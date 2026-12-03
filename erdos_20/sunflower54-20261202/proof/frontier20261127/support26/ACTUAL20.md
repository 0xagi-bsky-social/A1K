# Actual support at 55 and 56 members

For every finite family of distinct four-sets avoiding three sets with all three pairwise intersections equal, the size of the union obeys the following bounds. The columns are the maximum point degrees. They exhaust the possibilities by the [previous reduction](ACTUAL21.md).

| Members | 14 | 15 | 16 | 17 | Largest support |
|---:|---:|---:|---:|---:|---:|
| 55 | 19 | 20 | 20 | 19 | 20 |
| 56 | 18 | 19 | 19 | 18 | 19 |

Start from the previous support bounds 21 and 20 respectively. The degree-14 column is inherited. The other columns use the unrestricted singleton-cell bound 62, the exclusion of two nine-cells, and the minimum degree four at 55 and five at 56. For maximum 15 at 55, and maxima 15 and 16 at 56, the cut-six prices have numerators 2,076,677,021, 1,975,209,960 and 1,995,850,474 respectively. Divide by 100,000,000 and round down. [Inputs and prices](high_mark41.log) · [Physical-star C++ replay](independent_two_nines.log)

At maximum 17 the entire row receives the sum of its four corner prices. The integral support numerators are 2,096,528,252 at size 55 and 1,994,925,532 at size 56. [55-member replay](independent_full_55_17.log) · [56-member replay](independent_full_56_17.log)

The independently completed [seventeen-with-fifteen exclusion](../single17/degree15/UNIQUE_SEVENTEEN.md) strengthens this column. A seventeen-point forces all remaining point degrees to be at most fourteen, and the overlap inequality with that single exceptional point forces minimum degree at least (N-50). Restricting the integral incidence prices to these domains gives 1,951,148,792 at size 55 and 1,887,134,455 at size 56. At 56 members and maximum 17, the earlier 17-site root census and the 16-site exclusion consequently force exactly 18 actual points. [Point overlap inequality and minimum degree](../single17/full/LOW_DEGREES.md) · [Independent integer price replay](independent_second_fourteen.log) · [All 17-site high roots](../board17_general/high_completed.log)

At 55 members with maximum degree 16, assume exactly 21 support points. Each nonnegative slack used in the first price is bounded by the total slack available to the hypothesized family. Remove stars and rows whose price deficit alone exceeds this budget, then remove corner types lacking a row or a star. Iterating these necessary conditions leaves 2,437 physical star signatures and 17,797 rows. An integral separating price on that domain has upper numerator −16,168,651 for a quantity required to be nonnegative. The replay reconstructs the original domain and recomputes the deletions and terminal price in integer arithmetic. [Filtering and inequalities](tight_domain.py) · [Replay source](replay_full.py) · [Replay result](independent_tight21.log). A separate derivation rules out every possible number of points of degree at most seven by matching pair multiplicities at their two ends. [Independent packing route](pack_global_55_16.log)

Consequently nonexistence on 20 labels at 55 members is equivalent to the unrestricted upper bound 54. Nonexistence on 19 labels at 56 members is equivalent to the upper bound 55, using the earlier upper bound 56 or the hereditary property directly. The corresponding formulas remain undecided. [55-member formula](../finite/counterexample55_fin20.cnf.gz) · [55-member digest](../finite/order55_fin20.log) · [56-member formula](../finite/counterexample56_fin19.cnf.gz) · [56-member digest](../finite/order56_fin19.log)
