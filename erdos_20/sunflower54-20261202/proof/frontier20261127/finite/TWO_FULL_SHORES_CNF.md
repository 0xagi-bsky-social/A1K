# Slot formulas with two full disjoint neighborhoods

The two distinguished disjoint rows use the first and second four columns. Each shore consists of its own root and nineteen further rows. The last 15 or 16 rows meet both roots. Within each shore all pairs intersect. Sorting the rows within their three free blocks and sorting the columns inside the two four-site roots and their complement is sound: take the lexicographically greatest row-major incidence matrix in the finite orbit of these permutations. All blockwise row and column inequalities then hold.

The formula reuses the ordinary three-sunflower test on every row triple. Integer counters enforce the proven point-degree range, pair codegree at most six, at most one site of degree sixteen or more, shore multiplicity at most eleven at every site, and disjoint degree at most twenty. All labels are used. A model therefore describes an actual family. An actual 55-family on exactly 19 sites has a normalized model by the two-shore theorem. At order 56, each family of maximum 14 or 17 has a model; the formula also allows other full-shore maxima. It does not cover all 55-families on 17 or 18 sites, or automatically require full shores for maxima 15 and 16 at order 56.

| Members | Sites | Variables | Clauses | Evidence |
|---:|---:|---:|---:|---|
|55|19|401623|1288346|[Instance](two_twenty55_19.cnf.gz) · [DIMACS checksum](two_twenty55_19.log)|
|56|18|408717|1293073|[Instance](two_twenty56_18.cnf.gz) · [DIMACS checksum](two_twenty56_18.log)|

The control keeps 20 rows from each disjoint component of the explicit Wood construction, normalizes the 40 rows, and checks all 428028 clauses of the structural formula at that order. Endpoint-specific degree restrictions for orders 55 and 56 are omitted in this control. The short 55-member solver run returned no conclusive status. The general 55-member instance on 19 labels and the general 56-member instance on 18 labels are separate, unresolved instances.

[Conditional two-shore theorem](../cycle/TWO_FULL_SHORES.md) · [Encoder](two_twenty.py) · [Positive control](two_twenty_control.log) · [General 55-instance](counterexample55_fin19.cnf.gz) · [General 56-instance](counterexample56_fin18.cnf.gz)
