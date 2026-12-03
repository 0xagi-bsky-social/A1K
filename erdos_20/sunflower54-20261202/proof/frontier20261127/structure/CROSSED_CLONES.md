# Crossed subsets of a point link

Let a sunflower-free family of N=55 or 56 four-sets have link K at p. Its d incident rows are p+A for A in K. Write E(X,Y) for the exterior rows C for which some A in X, B in Y satisfy A∩B=A∩C=B∩C. The pairs include A=B; their condition is A⊆C.

For any two subsets X,Y of K with nonempty intersection,

    |E(X,Y)| ≥ |X|+|Y|−d+N−54.

Keep the old p-rows indexed by Y. Choose one A₀ in X∩Y. Add a second copy of each residual triple in X. Give A₀ a new private tip and all other members of X the same other fresh tip. Delete exactly the exterior rows E(X,Y). The resulting family has N−d+|Y|+|X|−|E(X,Y)| distinct members, including a private point.

To verify sunflower avoidance, take three rows. If at least two are exterior, their original realization witnesses avoidance, with tip labels irrelevant. If just one row C is exterior, two root copies of the same color have a common tip missing from C. With different colors, either their residuals have representatives in X and Y in some order, or both come from X with exactly one residual A₀. In the latter case A₀ also belongs to Y, so the pair comparison is again covered by E(X,Y).

If all three rows have tips, a color used exactly twice prevents a sunflower. With all tip colors equal or all distinct, three distinct residuals cannot form a sunflower since K itself is sunflower-free. When two residuals are equal and a third is different, some site in the repeated residual and absent from the third witnesses avoidance by uniformity. No residual has three copies. Thus the [55-member private-point exclusion](NO_PRIVATE55.md) bounds the resulting family by 54 and gives the inequality. Setting Y=K recovers the [one-sided clone inequality](CLONE_EXPANSION.md).

There is a second cut even when X and Y partition K into two nonempty classes. After deleting E(X,Y), color all X by one fresh point and all Y by p. This splitting keeps all d rows. If either class has at most three members then the [degree-four minimum](MINIMUM_FOUR_55.md) implies |E(X,Y)|≥N−54. For N=56 and a class of size four the same reasoning gives |E(X,Y)|≥1. More generally the components of the graph joining distinct A,B for which some C witnesses equality all have size at least four at N=55 and at least five at N=56. A proper component may be split off with zero deletions. The one-component case uses the direct minimum-degree theorem. Thus that graph is connected at every site of degree at most seven at N=55 and at most nine at N=56, on the original ground set.

The predicates depend only on C∩union(K). For fixed Y form masks of all A having a witnessing B in Y. An exact subset-sum transform then evaluates the new inequality for every eligible X in O(d 2^d) additions after forming those masks. [Computation and direct small examples](crossed_clones.py) · [Control receipt](crossed_clones.log)
