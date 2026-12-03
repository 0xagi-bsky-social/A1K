# Pair counts on a bounded ground set

Fix a family of order 55 or 56 having a point of degree 17. The support theorem gives at most 19 points at order 55 and exactly 18 at order 56. Write *n* for the number of labels seen in the 17 root triples. After padding the ground set with unused labels at order 55, there are (B=18-n) or (17-n) remaining labels respectively.

For a fixed ordinary trace (r), put (k=4-|r|) and let (X_r) count the selected rows whose ordinary trace is (r). For a second fixed trace (u) with (l=4-|u|), (J_{r,u,h}) counts ordered pairs of distinct selected rows with those traces whose remaining-label sets intersect in (h) elements. Every represented ordered pair of labels in this relation comprises two distinct foursets. Self-pairs for coinciding traces at full overlap are omitted. The implementation also omits pair positions incompatible with a root row.

For fixed first remaining-label set there are exactly

```
a = C(k,h) C(B-k,l-h)
```

potential second sets, and a fixed second set has (b=C(l,h)C(B-l,k-h)) potential first sets. Thus X_r ≤ C(B,k), J(r,u,h) ≤ aX_r, and

```
J_{r,u,h} ≥ a X_r + b X_u − C(B,k) a .
```

For the final inequality count all pairs in the relation and remove all with an unselected first or unselected second endpoint. These inequalities hold before averaging and remain valid for the orbit-normalized variables. If (a=0), the pair count is zero.

For an optional further cut fix three ordinary traces satisfying r ∩ u = r ∩ v = u ∩ v. Let the anonymous subset sizes be (k,l,m). A triple with common anonymous core of size (h) exists exactly when h ≤ min(k,l,m) and k+l+m−2h ≤ B. Require also that the three physical foursets are distinct. Averaging the pointwise implication that at most one of the second and third chosen rows occurs alongside the first yields J(r,u,h)/a + J(r,v,h)/a′ ≤ X_r, with (a') defined by using (m) instead of (l). Uniform averaging over label permutations gives both required pair marginals. The optional triangle cuts are separate from the basic finite-bound run.

The code is in `finite_board.py`. Running `python3 finite_moments_check.py` independently enumerates all subset pairs and triples for complements of sizes 4, 5 and 6. The saved receipt is `FINITE_RELATIONS.log`. The two Boolean indicator inequalities are kernel checked in `FiniteMoments.lean`. The orbit construction, subset enumeration and application to the full sunflower family are computational and ordinary mathematical steps.

Conditional named and anonymous codegrees give more cuts on the same variables. Fix a specific selected row R with k anonymous sites, and a target consisting of an ordinary set S, i sites in the anonymous part of R and j sites outside it. Its size m is between one and three. Averaged over all targets with the same S,i,j, a second selected row with ordinary trace u, anonymous size l and anonymous overlap h contributes when S is contained in u with coefficient

    C(h,i) C(l−h,j) / (C(k,i) C(B−k,j)).

Count also the first row and each root row that contains the target. The aggregate divided by the frequency of R is the target codegree. For m=1,2,3 it is bounded above by 14,6,2 respectively. At order 56 every anonymous site has degree at least eight, and an ordinary site has degree at least eight unless its common graph permits one of the four seven-point roles. Orienting the proof around any selected R preserves all of these lower bounds. At order 55 a padded anonymous site can have degree zero unless it lies in R. This implementation uses the high-root minimum six only at sites known to occur. [Code](conditional_degrees.py) · [All literal coefficients](CONDITIONAL_DEGREES.log) · [Seven-point roles](SEVEN_ROLE56.log)

There is a second lift using explicit incompatible families of neighbors of R. For each chosen list of possible rows distinct from R, the verifier checks every pair. Two rows on a list must form a sunflower with R or with a fixed root row. In a family containing R at most one listed row occurs. For given u,h, each listed physical row contributes the average joint frequency J(r,u,h) divided by C(k,h)C(B−k,l−h). The sum of these terms over the list is at most the frequency of R. A deterministic C++ search proposes such lists. The Python verifier performs all distinctness, domain and pair-witness checks on actual bitmasks before accepting each inequality. [Clique search](anchor_cliques.cpp) · [Exact verifier](anchor_cliques.py)

At order 56 the entire support has exactly 18 points. Fix a support point q, delete q from all its rows, and form a graph on the resulting triples. Join two triples if a row avoiding q has intersection with both equal to their mutual intersection. The graph is connected. Otherwise, replace q by a fresh point in all q-rows belonging to one component. A newly generated sunflower would have to use two differently recolored rows and a witness avoiding q, contrary to the definition of components. This operation preserves cardinality and adds one used point. For the central root apply the necessary crossing inequality to every orbit of bipartitions. [Root cuts](hall_rows.py) · [Support theorem](../../support26/ACTUAL18_AT56.md)

There are also conditional pair constraints from the other ordinary sites. At a named site q the part of its link comprising rows through p is known. An edge between two of these triples can only have a witness also containing p. Thus the graph induced on the known part can be computed exactly. Every such known component must touch a triple avoiding p, since q has degree at least seven and at most six rows contain both p and q. A witness for that edge necessarily avoids both q and p. An ordered pair of exterior rows records the q-row R and the witness W. The latter and R have no common anonymous site, and their ordinary intersection equals both of their intersections with some known triple of the component after omitting p and q. Count at least one such pair for each known component. [Integer coefficients](secondary_connectivity.py)
