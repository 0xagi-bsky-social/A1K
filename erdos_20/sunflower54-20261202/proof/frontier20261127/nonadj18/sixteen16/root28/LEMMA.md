# A restricted pair of degree-sixteen points

Let $F$ be a finite simple family of at least 55 four-element sets with no three-petal sunflower of any core. Suppose $p,q$ are distinct points of degree sixteen and each of their triple links has physical catalogue type in ({0,1,2,5,6}). Form their common link graph
$$
 G_{p,q}=\{A\setminus\{p,q\}: A\in F,\ \{p,q\}\subseteq A\}.
$$
This graph cannot have a three-vertex path as a connected component with its remaining edges forming an intersecting graph on at most three edges.

The common graph has maximum degree two by the three-point codegree bound. Its remaining intersecting component can therefore be empty, a single edge, a second three-vertex path or a triangle. Each connected path or cycle is identified exactly by its number of vertices and number of degree-one vertices. This yields 18 compatible pairs of marked link roles across the 15 unordered types. Types 0 and 5 have no compatible role pair, and the same holds for types 5 and 6. The [complete role inventory](roles.log) records each graph signature.

For every compatible marked role pair, the independent checker reconstructs both rooted stars, counts all possible overlaps of their supports and verifies each required bound at size 55. The 5,205 representative support charts describe 342,324 relative layouts. Each of the 1,577 layouts that reaches the initial threshold has an integer cover below the required number of outside rows. There are zero residual layouts. The [per-pair counts](verified.log) and [replay program](verify.py) give the precise scope of this ordinary computer-assisted calculation.

For any application in which three designated points are known to have these link types when their degrees reach sixteen and the common link of each pair has the indicated shape, at most one designated point can have degree sixteen.
