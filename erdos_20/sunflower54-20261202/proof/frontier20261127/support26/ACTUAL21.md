# Every 55-family uses at most 21 sites and every 56-family at most 20

For a finite family of distinct four-element sets avoiding three distinct sets with equal pairwise intersections, the following table bounds the cardinality of its actual union. The last four headings give the maximum point degree.

| Family size | 14 | 15 | 16 | 17 |
|---:|---:|---:|---:|---:|
| 55 | 19 | 21 | 21 | 21 |
| 56 | 18 | 20 | 20 | 20 |

All possible maximum degrees are listed by the [degree-thirteen sector exclusion](../regular18/ROW_COMPATIBILITY.md) and [degree-eighteen exclusion](../single18/MAXIMUM_SEVENTEEN.md). The 18-site bound at size 56 and maximum degree 14 is available [independently](../board17_general/NINETEEN_CLOSED.md). The other entries use the incidence-price argument and raw domains specified in the [previous 23/21 theorem](ACTUAL23.md). The restriction on three singleton cells and the disjoint neighborhood improves first to 63 and then to [62 on arbitrary supports](../board17_general/THREE_CELLS_UNRESTRICTED.md). The [three-heavy-cell exclusion](../board17_general/THREE_HEAVY_CELLS.md) and the [minimum degrees three and four](../structure/MINIMUM_THREE_55.md) are sufficient here.

At 55, the two cases permitting 23 actual points previously were maximum 16 and 17. Thirteen of the fourteen local configurations needed for the 63 inequality already reduce both to 22, with exact upper numerators 2,275,101,551 and 2,267,737,337 at scale 100,000,000. The final 62 inequality at those two maxima gives 2,178,790,894 and 2,196,130,962. Both lie strictly below 22 times the scale. At size 56, the maximum-16 and maximum-17 cases fall below 21 already at the 63 step, with numerators 2,093,111,596 and 2,096,984,160. [Complete and partial 63 prices replayed on physical stars and binary row data](independent_complete63_partial.log) · [62 prices and integer numerators](sixtytwo_bounds.log) · [Independent 62 replay](independent_62.log)

A 55-family exists on some ground set if and only if one exists on 21 labels. Similarly, the label count for size 56 is 20. A 55-row decision therefore suffices to resolve the proposed extremum 54, using the existing 54-row construction. The 55-row formula has 229,695 variables and 1,008,675 clauses. The 56-row formula has 241,770 variables and 1,023,688 clauses. These are search targets. [55-row DIMACS](../finite/counterexample55_fin21.cnf.gz) · [55-row digest](../finite/order55_fin21.log) · [56-row DIMACS](../finite/counterexample56_fin20.cnf.gz) · [56-row digest](../finite/order56_fin20.log)
