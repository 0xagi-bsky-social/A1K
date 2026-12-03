# A point of degree seventeen or more excludes a second point of degree sixteen or more

Let F be a simple family of at least 55 four-element sets on arbitrary support, with no three distinct members having equal pairwise intersections. If p has degree at least seventeen, every other point has degree at most fifteen. Degree twenty is the universal rank-three ceiling. The cases of degree seventeen and eighteen follow from the [17/16 theorem](../sixteen17/SEVENTEEN_SIXTEEN.md) and the [18/16 theorem](../sixteen18/EIGHTEEN_SIXTEEN.md), using prior uniqueness of a point of degree at least seventeen. For degrees nineteen and twenty [the previous high-point theorem](../../../frontier20261120_push/boards56/HIGH_UNIQUE.md) bounded the other degrees by sixteen.

Suppose q has degree sixteen. If q occurs in no member with p, [the high-root exterior theorem](../../../frontier20261120_push/boards56/EXTERNAL_EIGHT.md) bounds its degree by fourteen. If they occur together, the complete link at q cannot contain nine mutually intersecting triples by the high-point theorem. Exact maximum clique recursion on each of the 37 physical triple families excludes indices 0 through 27 and leaves indices 28 through 36, each with maximum clique size eight. The common-pair graph in the 19-link is either a five-cycle or a path with four edges on five vertices. The 20-link gives only a five-cycle. The matching graph in the sixteen-link can occur only in types 30,31,33,34,35. [Clique computations](../sixteen17/high_root_filter.log) · [All marked graph comparisons](../sixteen17/high_root_graphs.log)

Fix each of these five sixteen-links and enumerate the mobile full degree-nineteen or degree-twenty link with the identified common graph. These links are respectively P10+P9 and P10+P10. The force-set size at codegree k is 35−k or 36−k. The [trace and incidence inequalities](../sixteen17/CO_OCCURRING.md) use the cap sixteen on ordinary sites and the intersecting-subfamily bound twenty. The primary and independent procedures cover the following respective domains.

| Large anchor degree | Compatible marked-role pairs | Support boards | Oriented layouts | Remaining exact integer covers |
|---:|---:|---:|---:|---:|
| 19 | 21 | 721 | 40,788 | 486 |
| 20 | 6 | 206 | 2,472 | 24 |

The independent projection reconstructs every first-stage survivor and verifies each strict integer cover literally; all 510 covers have integral multipliers. The independent support coverage check validates the graph identifications and the full multinomial assignment counts. [Driver](driver.py) · [All checked counts and theorem](checkpoint.log)
