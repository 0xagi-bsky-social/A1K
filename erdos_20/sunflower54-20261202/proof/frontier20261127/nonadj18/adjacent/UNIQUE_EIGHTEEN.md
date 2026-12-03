# At most one point of degree at least eighteen

Let F be a finite family of at least 55 distinct four-element sets, with no three distinct members having all three pairwise intersections equal. Its ground set is arbitrary. There is at most one point of degree at least eighteen. In particular, when a point has degree eighteen, all other sites have degree at most seventeen. This structural conclusion leaves open families with a single point of degree eighteen and families in which all degrees are at most seventeen.

The [previous high-point theorem](../../../frontier20261120_push/boards56/HIGH_UNIQUE.md) shows that a point of degree nineteen or twenty forces all other points to have degree at most sixteen. The maximum possible degree is twenty. It remains to exclude two distinct sites p,q of degree exactly eighteen. Codegree zero is excluded by [the noncooccurrence theorem](../NONADJACENT_EIGHTEEN.md) and codegree one by [the leaf-pair theorem](../ADJACENT_LEAVES.md). This file closes every higher codegree using finite, integer-checked certificates with ordinary literature and catalogue premises.

## Rooted links and exhaustive relative placements

Each link is one of the four complete eighteen-triple types. Mark the other anchor in its near component. The other component is called the far component. For each marked role, let G be the graph whose edges are obtained by removing the marked vertex from its incident triples. The two graphs must coincide after identifying their common sites, because both graphs encode the same four-sets containing p and q. The codegree is the number of edges of G. There are fifteen marked roles in total after quotienting each complete triple link by its automorphisms. Their codegrees lie in {1,3,4,5}.

Enumerate unordered role pairs with isomorphic nonempty G, fixing the graph on the first link. For the second near component, try every permutation of its unmarked sites that carries its graph to this fixed G. For all other positions assign each first-link site outside G to the second near component, second far component, or neither. The remaining positions needed for the second near and far components receive distinct fresh sites. All orientations of the far component on its assigned sites are tested. The first near-component automorphisms used for pruning fix each G site and its marked vertex. The first far component may use its full automorphism group. Unidentified points outside both complete links are allowed.

| Codegree | Compatible unordered role pairs | Relative support boards | Oriented layouts | Layouts requiring incidence certificates |
|---:|---:|---:|---:|---:|
| 3 | 2 | 47 | 660 | 2 |
| 4 | 11 | 238 | 7,104 | 58 |
| 5 | 22 | 496 | 90,696 | 1,593 |
| Total | 35 | 781 | 98,460 | 1,653 |

For each role pair the independent verifier sums both-component assignment orbit weights, separated by counts of sites actually shared with the two second-link components. These sums agree with the multinomial counts on all distinguishable available sites. It reconstructs the near-component face orientations from all permutations and compares the literal common graph and first-link rows.

## Trace and incidence inequalities

There are 36−k forced rows for codegree k. An outsider avoids both anchors. Let T be its trace on the sites of these links other than the anchors. The only forced pairs that can make a sunflower with the outsider are pairs of a p-only and a q-only row. After omitting the anchor bits from these rows, their two triples A and B rule out T exactly when T contains A∩B and is disjoint from their symmetric difference. This discards the empty trace in every case.

For a four-site trace there is at most one realizing row. For a one-, two-, or three-site trace use the respective caps 20,6,2, reduced by the number of forced rows containing the trace. Summing positive fibre capacities closes all but 1,653 layouts at size 55. For the remaining layouts assume there are at least 55 rows. The high-point theorem and the presence of both eighteen-sites lower every singleton cap to eighteen. Let x_T be the number of outside rows of each admissible trace. The following upper bounds hold.

1. All rows whose traces include fixed one-, two-, or three-site subset S share S. Their sum is bounded by the corresponding cap 18,6,2 minus forced rows through S. A four-site trace contributes at most one.
2. For any forced row R the rows disjoint from it form an intersecting subfamily, since three disjoint rows would be a sunflower. The [intersecting-subfamily theorem for 55 or more rows](../../../frontier20261107/research/target56/intersecting_cap/INTERSECTING_21.md) gives an upper bound of twenty. Subtract the forced rows disjoint from R.
3. Let a group of nonempty traces pairwise intersect on the board. All rows realizing these traces pairwise intersect. If each trace meets every member of a pairwise-intersecting group of m forced rows, the sum of these outsider counts is at most 20−m by the same theorem.

Each surviving layout has a list of nonnegative integer prices over trace groups. In units of 1/10,000, every trace is covered by prices summing to at least 10,000. The corresponding price times capacity total is strictly less than 10,000 times the quantity 55−(36−k) required from outside the stars. Consequently none of the 1,653 layouts can occur in a 55-member or larger family. The proof counts by trace and imposes no universe size bound.

## Reproduction

Run [domains.py](domains.py) from this directory. Compile [check.cpp](check.cpp) under C++20. Give it each four-field line of [tasks.txt](tasks.txt) as four separate arguments and save its output as the corresponding role-pair directory's `results.log`. Every open orientation is retained by exact board and face indices. [tight.py](tight.py) generates prices using SciPy; the resulting `tight.jsonl` files contain all 1,653 certificates. The recorded source and output counts are [domains.log](domains.log) and [tight.log](tight.log).

Run [replay.py](replay.py) with standard Python 3. It reconstructs the graph identifications and assignment orbit counts, independently computes all trace exclusions as large integer bit vectors, checks each open orientation against the literal first-stage bound, reconstructs all relevant capacities without the optimizer, and computes the maximum size of a compatible forced clique by exact graph recursion. It verifies that all prices have the necessary coverage and that their integer cost is bounded as claimed. Its final receipt counts 35 role pairs, 781 boards and 1,653 verified price certificates. [Replay log](replay.log)

No fully formal Lean certificate is asserted for this ordinary computer-assisted proof.
