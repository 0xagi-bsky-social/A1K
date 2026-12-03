# Four rows have at most nineteen common disjoint neighbors

Assume the ordinary 57-row foundations for sunflower-free families of distinct four-sets. Four rows cannot have twenty common disjoint neighbors. The exterior reduction below first forces a seven-site square. An independent [twelve-site lower bound for the support of a twenty-neighborhood](../density/SHORE_SUPPORT.md) now excludes it. Any larger family containing the same configuration has a 57-row subfamily preserving all 24 prescribed rows, so the occurrence of a K20,4 imposes an ambient upper bound of 56.

The neighborhood H is intersecting, since three mutually disjoint sets would already form a sunflower. Its support has size at least eleven and the ambient support at most eighteen. Pad the exterior to seven sites. The [exclusion of five common neighbors of a twenty-shore](K20_5.md) shows that the four T rows are all the rows disjoint from the support of H. Each of the other 33 rows is disjoint from some H member since the ambient independence number is twenty. It meets all T rows to avoid three mutually disjoint sets. The [canonical exterior census](NARROW.md) leaves 29 labeled representatives at exterior size seven and target 33. Seven fail the catalogue-based exterior degree caps. Six more fail simple overlap inequalities and eleven fail point projections using the upper-degree models and the low-degree simplex. The ordinary bound thirteen on the closed overlap of a root can be relaxed to fourteen throughout this reduction.

For the remaining five boards add the [pairwise intersection of all outer triples](OUTER_TRIPLES.md). The outer triples that can occur form a clique of their intersection graph. For each maximal clique fill the individual multiplicity capacities and price any nonnegative coordinate functional on it. The all-zero vector and all coordinatewise smaller vectors lie in the covering relaxation. In concert with exact projections of the point links of degrees at least c and the low-degree simplex, the following four strict upper bounds are sufficient.

| Board index | Degree cutoff c | Maximal cliques | Upper numerator over 100,000 |
|---:|---:|---:|---:|
| 2 | 13 | 1,094 | 3,299,604 |
| 6 | 12 | 885 | 3,273,487 |
| 7 | 11 | 1,930 | 3,271,300 |
| 9 | 12 | 414 | 3,292,331 |

Only board 17 remains after this enumeration. Its four masks are 71,75,116,120, corresponding to {0,1,2,6}, {0,1,3,6}, {2,4,5,6}, {3,4,5,6}. Its actual seven exterior sites leave at most eleven sites for H. The twelve-site lower bound gives the contradiction. The unrestricted numerical upper bound 56 continues to require the treatment of families without this configuration. [Canonical input and degree caps](fullcaps_20_7_4.json) · [Integer replay of all 29 cases](verify_four_last.py) · [Result](four_last_replay.log) · [Shore support proof](../density/SHORE_SUPPORT.md)
