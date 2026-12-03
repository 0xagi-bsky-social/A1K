# Low point degrees at four two-component seventeen-link types

Let the maximum-degree point p of a three-sunflower-free family of 55 or 56 four-sets have one of the seventeen-link types 3, 7, 9, or 10. In each of these cases p is the only point of degree above fourteen. The two components of its link each have six sites. The four degree-fifteen partner exclusions and the separate external-eight exclusion hold on unrestricted support. [Type 3](../degree15/ROOT3.log) · [Type 7](../degree15/ROOT7.log) · [Type 9](../degree15/ROOT9.log) · [Type 10](../degree15/ROOT10.log) · [External sites](../external8/INDEPENDENT.log)

At 55 members all used points have degree at least five, and every degree-five point occurs together with p in exactly three members. Its two other incident members intersect each other in exactly one additional site besides the degree-five point. At 56 members **all used points have degree at least seven**.

Fix q distinct from p. In the triple link of q, write w(T) for the sum of the sizes of the intersections of T with all other triples. This sum counts each restored q-row meeting the row on T in two sites once and each one meeting it in three sites twice. The [unrestricted bound of 62 for three singleton cells](../../board17_general/threshold62_receipt.log) and the [four-corner identity](../../board17_general/FourCornerTrace.lean) imply

    w(T) ≤ 2 d(q) + 42 + 3 [p belongs to T] − (2N − 59).

Indeed the other three points of the row have degree sum at most 42 if p is absent and 45 if p is present. The discarded term counting other rows with the unique complementary three-site trace is nonnegative. The intersection graph of the link has independence number at most two.

Set d₀ = N−50. When d(q) < d₀, the displayed inequality forbids any triple avoiding p. Thus all d(q) triples contain p, so w(T) ≥ d(q)−1. Comparing the two inequalities at a triple containing p gives d(q) ≥ 2N−105. At N=55 this already gives d(q) ≥ 5, and at N=56 it gives d(q) ≥ 7. Both contradict d(q) < d₀.

Now take d(q) = d₀. Every triple avoiding p has w(T) at most one and a triple containing p has w(T) at most four. Write m for the number of triples avoiding p and k for the number containing p. If m≥5 the graph on those triples has maximum degree at most one, hence contains an independent triple. If m=4, independence number two forces two disjoint graph edges. Their endpoints have no edges to any p-triple, and k≥1, giving an independent triple. If m=3, independence number two forces exactly one edge. Its endpoints are saturated; therefore the remaining free triple must meet every one of the k≥2 triples through p, contrary to w(T)≤1. Thus m≤2. If k≥5, each triple through p already has weight at least k−1, leaving no additional intersection among the residual pairs when k=5 and giving an immediate contradiction when k≥6. Five disjoint residual pairs would contain a three-matching. Hence k≤4.

If k=4, the four distinct residual pairs at p have intersection graph of maximum degree one, since each of their triples through p already has weight three from the other occurrences of p. They have matching number at most two. Their intersection graph must therefore be two disjoint edges. Equivalently, their underlying pair graph comprises two vertex-disjoint paths of length two, using six distinct sites. All those sites occur in the component containing q in the given seventeen-link at p. Each component has only five sites other than q. This contradiction excludes k=4.

We have k≤3 and m≤2. At N=56 their sum cannot equal six. At N=55, equality forces k=3, m=2. If those two free triples were disjoint, each of the three through p would have to intersect one of them, exceeding their total intersection-weight allowance of two. Thus the two free triples intersect in one site and neither meets any triple through p. The displayed inequality also forces all three other points of either corresponding four-set to have degree fourteen.

An independent enumeration of complete physical links finds exactly four possible degree-five links before comparing their common pair graph, and exactly one possible degree-six link at N=56. The literal root labels permitting degree five at 55 are just 9 in type 3, 6 in types 7 and 9, and 6 or 7 in type 10. [Three-cell test](local_geometry.py) · [Graph comparison](low_roles.py) · [Numerical receipt](LOW_ROLES.log)

## All eleven complete seventeen-links

The [unrestricted exclusion of a fifteen-point beside a seventeen-point](../degree15/UNIQUE_SEVENTEEN.md) makes the weight inequality valid for every seventeen-link type. The same independent complete-link comparison supplies the following full list of ordinary sites where the extremal low degree is even possible.

| Physical seventeen-link | Labels permitting degree five at 55 |
|---:|---|
| 0 | 7, 10, 12 |
| 1 | none |
| 2 | none |
| 3 | 9 |
| 4 | 6, 7, 10 |
| 5 | 6, 7, 9, 10 |
| 6 | 6, 9, 10 |
| 7 | 6 |
| 8 | 6, 8 |
| 9 | 6 |
| 10 | 6, 7 |

At order 56 the only possible degree-six site in any seventeen-link is label 12 of type 0. Every external site at order 55 has degree at least six, and at order 56 it has degree at least seven. These are necessary conditions. The table makes no claim that a family of either order exists. [Complete graph roles](LOW_ROLES.log)
