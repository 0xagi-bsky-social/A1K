# A degree-nine site at order 55 and maximum fourteen requires at least four maximum sites

Let F be a family of 55 distinct sets of size four avoiding three members with equal pairwise intersections, including the empty core. Suppose every site belongs to at most fourteen members and at most three sites have degree fourteen. Every site in the support then has degree at least ten.

Degree ceiling thirteen has extremum 54, and the single degree-fourteen case at order 55 has already been excluded. The support has 17 or 18 sites. Minimum degree nine has been established for all degree-fourteen families of order 55. It is enough to examine an assumed site p of degree nine. [Minimum-nine proof](MINIMUM_NINE.md) · [Single-maximum exclusion](../one14_faces/h62/SOLE14_ALL_SUPPORTS.md)

Write L for the nine triples remaining after removing p, and c(Y) for the sum of intersection cardinalities of Y with all other triples of L. For a triple Y, the three other ambient degrees have sum at least 35+c(Y), by the three-singleton bound at 55. Consequently c(Y) is at most four plus the number of degree-fourteen sites in Y. Each neighbor of p has degree at least ten since two sites in a common row have sum at least nineteen. After choosing which coordinates have degree fourteen, the slack in each of its incident triples bounds the deficit of any ordinary site's degree below thirteen. Apply these integer inequalities, including the bounds on the total degree of the unused sites on each of the two possible supports, to every allowable nine-triple isomorphism class.

For each colored link, every one of the nine rows must have four compatible corner records. The six pair graphs must agree at both ends, with the other two sites of the row distinguished in order. At the three ordinary sites the complementary triple multiplicities must agree, the four corner scores must sum to six times 56 minus six times the disjoint degree, and the row must obey the known three-singleton inequalities. If an ordinary site appears in more than one of the nine rows, its roles at every two such rows must be available simultaneously in one physical link, at the same coordinate marked as p. Complete finite coloring and joint row-option search gives the following counts. [Labelled marks](nine_marks.py) · [Whole-row test and simultaneous matching](nine_search.py) · [Independent literal graph generation](nine_independent_paired.py)

| Number of degree-fourteen sites | High marks | Colored links | Survive individual row tests | Survive simultaneous matching |
|---:|---:|---:|---:|---:|
| 2 | 264 | 4,938 | 1,367 | 0 |
| 3 | 2,950 | 63,895 | 22,168 | 60 |

In all sixty survivors the nine-link has an isolated Pasch component of four triples on six sites. There are three orbits of ordinary-site grades on it. The double occurrence of twelve is on opposite sites in the edge model of the complete graph on four vertices. At each of the four marked rows the p-corner score is 42, its singleton count is five, and the slack for the six-site compatibility check equals the sum of its three ordinary degrees minus 38. [All sixty assignments to orbits](nine_pasch_orbits.log)

| Grades on the six Pasch sites | Colored cases | Nodes of complete six-site search | Terminals |
|---|---:|---:|---:|
| Two opposite 12, four 13 | 18 | 26 | 0 |
| One 12, five 13 | 36 | 25 | 0 |
| Six 13 | 6 | 24 | 0 |

The six-site search assigns a complete physical degree-twelve or degree-thirteen link at each ordinary site. In that link the marked p occurs in exactly two triples containing four distinct additional coordinates. Place the four adjacent named Pasch sites in these two triples in every order, then place or omit the remaining opposite site. At each pair of ordinary sites compare the actual disjoint paths or cycles in the pair graph with the other names distinguished. At each marked row require a compatible triple of corner records. A completion in F necessarily gives one of the enumerated assignments. A separate C++ computation instead matches the multisets of traces of all outside rows on the seven names and the entire marked row roles. Each of the three domains becomes empty in both computations. [Literal named-graph procedure](nine_pasch.py) · [Independent exterior-trace calculation](nine_fullcore.cpp) · [Exterior-trace results](nine_pasch_cpp.log)

The two complete generation methods retained the same labelled high subsets, actual ordinary grades, and nine row-option cardinalities on each surviving coloring. [Exact independent comparison](low_nine_checked.log)

A local consequence holds without the global degree-fourteen ceiling. If a degree-nine site in any 55-member family has an isolated Pasch component in its link, at least one of the six Pasch sites has ambient degree fourteen or larger. Indeed, if all six have degree at most thirteen, their sum in each Pasch row must be at least 38. Thus the only possible grades are twelve and thirteen, and no two grade-twelve sites belong to the same Pasch triple. They form an edge matching in the complete graph on four vertices, of size zero, one or two. These are precisely the three empty domains above. The full family has at most eighteen actual sites by the general support theorem. [General support calculation](../cycle/order55_19_all_checked.log)

This proves the stated restriction under the existing catalogue and preceding order-55 extremal counts. The result has an ordinary computer-assisted proof and has not been formally checked end to end in Lean.
