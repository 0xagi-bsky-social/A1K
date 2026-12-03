# How many degree-fourteen sites a low point forces

Let a simple four-uniform family with maximum point degree fourteen have N members and contain no ordinary three-sunflower. For each indicated degree of a point, the following lower bound on the number of distinct degree-fourteen points holds on any ground set.

| Members | Point degree | Minimum number of degree-fourteen sites | Physical link types passing the local test |
|---:|---:|---:|---:|
| 55 | 5 | impossible | 0 of 181 |
| 55 | 6 | 6 | 18 of 858 |
| 55 | 7 | 2 | 369 of 3,157 |
| 56 | 6 | impossible | 0 of 858 |
| 56 | 7 | 9 | 3 of 3,157 |
| 56 | 8 | 4 | 244 of 8,486 |
| 56 | 9 | 1 | 3,164 of 13,004 |

These are necessary lower bounds. A row in the last column denotes an isomorphism class of local links satisfying necessary degree inequalities.

For a point p of degree d, let K be its link of d triples and H the subset of its support consisting of sites of degree fourteen. For Y in K define c(Y) as the sum of the sizes of its intersections with all other triples in K. The four-corner identity and the unrestricted threshold 62 imply
[
  2d + sum_{ain Y}d(a)  ge 2N-59+c(Y)+t,
]
where t counts the rows whose exact trace on Y∪{p} is Y. Since t≥0 and the three degrees on Y sum to at most 39+|H∩Y|, each triple enforces |H∩Y|≥2N−98−2d+c(Y). For each unlabelled ordinary three-sunflower-free rank-three link, take the minimum number of marked sites satisfying those requirements. A requirement larger than three discards the link immediately. The first checker attempts the total number of marks in increasing order; the second branches on all minimal ways to meet one unsatisfied triple, then repeats. The second method is complete because every completion contains at least one of its minimal choices. The minima agree for all links. [Unrestricted threshold and identity](../../board17_general/THREE_CELLS_UNRESTRICTED.md) · [Cardinality enumeration](../minimal_high_links.py) · [Independent covering recursion](../minimal_high_replay.py) · [55-row complete histograms](number_high55_verified.json) · [56-row complete histograms](number_high56_verified.json)

For 56 members, a degree-seven point admits a short direct argument. Every residual triple satisfies c(Y)≤|H∩Y|≤3, so their intersection graph has maximum degree three and independence number at most two. Its complement is K₃,₄ by the seven-vertex classification, giving disjoint K₃ and K₄ components in the original graph. In the K₄ each triple has c(Y)=3 and contains only degree-fourteen sites. Each of its six pair intersections is a single distinct point: a repeated intersection would put a point in at least three triples and produce a sunflower, since their three pair intersections have size one. In the K₃ every triple has c(Y)≥2 and therefore contains at least two degree-fourteen sites. If their union contained only two such sites, all three triples would contain that pair, and their third points would be distinct, giving a sunflower. Thus the K₃ uses at least three more degree-fourteen sites, reaching nine. [Seven-vertex classification](../MINIMUM_EIGHT.md)

For 56 members with exactly one degree-fourteen site, an eight-point link has c(Y)≤3. The complement of its intersection graph is triangle-free on eight vertices with minimum degree at least four; Mantel's equality case gives K₄,₄. All residual triples have c(Y)=3. Consequently they must all contain the same degree-fourteen point, contradicting the two disjoint components. The four-mark bound above applies even when several degree-fourteen points occur.
