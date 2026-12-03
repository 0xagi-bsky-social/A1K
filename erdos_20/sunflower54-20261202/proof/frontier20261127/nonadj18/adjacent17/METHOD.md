# A degree-eighteen point forces all other degrees to be at most sixteen

In a simple sunflower-free family of at least 55 distinct four-sets, if one site has degree eighteen then all other sites have degree at most sixteen. The preceding [two-eighteen exclusion](../adjacent/UNIQUE_EIGHTEEN.md) excludes another degree-eighteen site. The high-point theorem excludes a point of higher degree. The computation below rules out a site q of degree seventeen next to a site p of degree eighteen. Both the shared-core enumeration and its certificate checker use the complete unrestricted rank-three catalogues of size eighteen (four types) and seventeen (eleven types). The complement of the two links is allowed arbitrary size. The [noncooccurrence proof](../PAIR_AVOIDANCE.md) already gives |F|≤50 when p and q share no row.

The adjacent computation uses ordered anchored links. There are 15 possible marked roles at the degree-eighteen anchor and 53 at the degree-seventeen anchor after taking the component automorphism orbits. Match the graph of common rows containing both anchors exactly. The degree-eighteen link has no vertex of degree two. For each graph match, choose locations of unshared sites in the opposite near and far components, include fresh sites for positions outside the first support, and enumerate all orientations consistent with the common graph. The complete trace test is the one described in the [corresponding degree-eighteen pair argument](../adjacent/UNIQUE_EIGHTEEN.md). There are now 35−k forced rows at anchor codegree k.

| Codegree | Ordered role pairs | Relative support boards | Oriented layouts | First-stage layouts at or above 55 |
|---:|---:|---:|---:|---:|
| 1 | 3 | 2,181 | 618,396 | 0 |
| 3 | 10 | 261 | 11,652 | 31 |
| 4 | 56 | 910 | 101,664 | 840 |
| 5 | 92 | 2,103 | 1,141,968 | 26,145 |
| Total | 161 | 5,455 | 1,873,680 | 27,016 |

At size at least 55, the presence of an eighteen-site excludes a third site of degree nineteen or twenty by the earlier high-point theorem. Conditional degree cap 18 and intersecting-family cap 20 therefore apply in the certificate stage. Give a nonnegative integer price to a set of nonempty trace fibres. Indexing the traces in increasing mask order, their sum is bounded using singleton, pair and triple incidences, exact four-sets, forced-row disjointness, or an intersecting family extended by a clique of forced rows. A strict price total below the threshold 55−(35−k), with all fibres covered, excludes the layout.

To reconstruct the census, run [domains17.py](domains17.py), compile [check.cpp](../adjacent/check.cpp) with C++20, and pass the four fields of each [task](tasks.txt) together with the final argument 17. The raw receipts are in the corresponding marked-role directories as `results.log`. [tight17.py](tight17.py) computes fractional dual prices and rounds them to certified nonnegative integers. [fast17.py](fast17.py) additionally tries integer covers first. They write `tight.jsonl` and `fast.jsonl` respectively. The independent standard-library [replay17.py](replay17.py) accepts a complete receipt from either generator for each marked-role pair. It checks orbit weights against all labeled assignments, reconstructs the literal 35−k rows and their trace fibres by bit vectors, verifies every strict bound via integer arithmetic, and checks weighted intersecting inequalities by exact forced-clique maximization. The final record is [replay.log](replay.log).

The independent replay completed all 161 role pairs, 5,455 relative support boards and all 27,016 integer certificates. No orientation survived. This is an ordinary computer-assisted structural theorem relative to the cited rank-three and intersecting-subfamily premises.
