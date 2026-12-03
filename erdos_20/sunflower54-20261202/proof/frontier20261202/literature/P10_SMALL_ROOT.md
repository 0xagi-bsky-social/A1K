# The unique minimum-weight degree-ten root has at most seventeen intersecting rows

Let H be an intersecting three-sunflower-free four-family of maximum point degree ten. Choose a maximum-degree point p with greatest link weight w=3d²+6m−2b among the ties. Suppose its link is the ten intersecting triples P on a six-point set W, each pair occurring twice and each point having degree five. Then **|H|≤17**.

Among all 11,529 unlabelled physical ten-triple links the unique one with weight at most 270 is P itself, at weight 270. Its transversals of size at most three are exactly its own ten triples. Each four-subset of W contains exactly two triples from P. These properties are checked directly, including the minimum over the complete triple-link catalogue. [Computation](ten_dominance19.py) · [Receipt](ten_dominance19.log)

Write k for the number of rows outside p. Each of them meets every triple from P, hence uses at least three W sites. An outside row using exactly three has one P-triple, while one using four has two. Each P-triple occurs already in a p-row and can appear in at most one additional row. If t of the outside rows use four W sites, this gives k+t≤10.

Suppose k≥8. Any q∈W appearing in five outside rows reaches point degree ten. Its link must then have weight at most 270 and hence must also be P on six sites. Its five incident rows through p already expose p and all five sites in W other than q. Thus each of the five outside rows through q lies entirely in W, giving t≥5, against k+t≤10. Every W site therefore occurs in at most four outside rows. From 3k+t≤6·4 it follows that k=8 and t=0, with equality at every site. The eight traces are distinct triples of P, since p already used every P-triple once. The two omitted triples must consequently cover every site exactly once. This is impossible since P is intersecting. Hence k≤7.

This argument applies unchanged to the greatest-weight degree-ten root of a disjoint neighborhood with eighteen, nineteen or twenty rows. It gives an independent proof that catalogue index one can be removed at the start of all three such searches.
