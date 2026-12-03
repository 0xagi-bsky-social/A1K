# At least eight sites of maximum degree fourteen at order 56

Every ordinary three-sunflower-free family of 56 distinct four-sets with maximum point degree fourteen has at least eight sites of degree fourteen. The unrestricted support results give exactly eighteen sites. The preceding argument excludes six or fewer maximum sites, and the scalar moment bound leaves nine of 56 ordinary degree inventories at seven maximum sites. [Through six](SEVEN_MAXIMUM_SITES.md) · [Nine remaining inventories, in their original order](h61_five_verified.json)

When there are seven maximum sites, every remaining site has degree from nine to thirteen, and the nine-degree sites have pairwise disjoint incident row sets. Rebuild the complete marked triple links and row margins as in the six-high case, replacing six by seven in the high-label feasibility test. In three degree inventories the resulting corner prices suffice. In the others retain an additional identity. If a site x has degree nine and y has larger degree, the rows containing both yield a graph after deleting x and y. Its components are paths or cycles because its maximum degree is two. It contains no three disjoint edges, so it has at most two nontrivial components. The degree-nine star and the y-star compute the same graph after point relabeling.

For each nonempty cross-pair record the sorted component vertex counts and the path/cycle status. At a degree-nine center take the whole multiset across all neighboring sites. At any other center take the multiset over precisely the marked degree-nine sites. A genuine global family has identical multisets summed on these two shores. The new signed price assigns an integer charge to each graph type in addition to the corner charges, with opposite signs on the two shores. The integer cap and row minimum are verified after removing absent cross-pair graph types or unsupported corner or row signatures. The table lists either a Farkas upper with required value zero, a weight upper with required value 1,248,000,000, or the degree whose entire star domain is empty. The degree-nine class is present in all nine candidate inventories.

| Ordinary degree inventory (seven additional 14s) | Upper | Required |
|---|---:|---:|
| 9⁴,12,13⁶ | −387,741 | 0 |
| 9³,10,11,13⁶ | 1,244,942,063 | 1,248,000,000 |
| 9³,10,12²,13⁵ | −18,800 | 0 |
| 9³,11²,12,13⁵ | 1,247,071,820 | 1,248,000,000 |
| 9³,11,12³,13⁴ | 1,246,461,427 | 1,248,000,000 |
| 9³,12⁵,13³ | 1,244,194,724 | 1,248,000,000 |
| 9²,10³,13⁶ | 1,247,927,040 | 1,248,000,000 |
| 9²,10²,11,12,13⁵ | −60,045 | 0 |
| 9²,10²,12³,13⁴ | no degree-nine stars | two required |

The independent link reconstruction uses a second subset search for the high-site constraints and builds each cross graph by repeatedly merging incident edge sets, in contrast with the first program's traversal of adjacency lists. Its complete star projections match byte for byte. The reverse row routine reconstructs the six pair cells from compatible physical corners; the separate direct trace enumerator fixes the pair and triple counts before constructing a corner. All nine branches have integer replays. [Graph construction](../nines_graph_build.py) · [Separate physical construction](../nines_graph_rebuild.py) · [Integer graph-price replay](../nines_graph_verify.py) · [Three ordinary-corner certificates](../nines_seven_verified.log) · [Graph certificates 0,1,2](../nines_graph_more_verify.log) · [Graph certificates 6,7,8](../nines_graph_verify.log)
