# The eighteen-point decision at 56 rows

Any family of 56 distinct four-element sets with no three-petal sunflower has an actual union of at most **18 points**. The family exists on some ground set if and only if it exists on 18 labeled points. This is a finite equivalence for the upper bound 55.

The [previous theorem](ACTUAL20.md) limits the union to 19 and already gives 18 at maximum point degrees 14 and 17. In the two remaining sectors, use minimum degree six, the 61 bound on three singleton cells plus twice the disjoint neighborhood, and the 9+8 and 10+7 pair exclusions. The complete corner price at maximum degree 15 has numerator 1,886,925,392. At maximum 16 the numerator is 1,896,983,008. Both are below 1,900,000,000 at scale 100,000,000. Consequently the maximum can never be achieved on nineteen actual points. [Two independent integer replays](independent_h61_first.log) · [New case-complete cell inequality](../board17_general/threshold61_receipt.log) · [Minimum degree](../low4/MINIMUM_SIX_56.md)

For size 55, the same prices reduce the maximum-15 case to at most 19 sites, with numerator 1,994,123,855. The maximum-14 and maximum-17 cases already obey that cap. The maximum-16 case still has the previously established upper 20 at this stage. [Sector prices](h61_corners.log)

The 56-row instance on eighteen labels has 240,990 variables and 964,560 clauses. Its satisfiability is unresolved. [Compressed formula](../finite/counterexample56_fin18.cnf.gz) · [Generator and uncompressed digest](../finite/order56_fin18.log)
