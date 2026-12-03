# Exact grid singletons have pair capacity four

8 November 2026. Universal ordinary SF4 lemma, independently read by high.
No finite search, classification, endpoint or ambient degree bound is used.

Fix any finite ground subset V and an exterior pair P. Let S consist of
actual members of a simple SF4 family whose exact V-trace is a singleton
and which contain P. Deleting P gives distinct edges, each joining one
point of V to one point outside V. This is a bipartite SF2 graph.

An SF2 graph has maximum degree at most2 and matching number at most2.
A bipartite graph with these properties has at most4 edges: each nontrivial
component is a path or an even cycle; a path with e edges has matching
number ceil(e/2), and an even cycle has matching number e/2. Summing gives
at least half as many matching edges as edges, hence e<=4. Therefore

    |S|<=4.

For a full grid and a chosen singleton pool H at center y, every two-cover
pair P of its tails lies outside the grid. Consequently at most
4-d_H(P) opposite singleton members can contain P. This replaces6-d_H(P)
in the earlier ordinary cover-count argument. The seven-pool bounds for
H0 through H7 become19,19,15,19,15,15,13,9, using the already checked
literal table and subtracting2 for each listed two-cover. The maximum19
is unchanged. For I8 the bounds become Q8:8, adjacentP8:12,
nonadjacentP8:16. These are ordinary consequences, not changes to the
earlier frozen Lean table (which continues to prove its own stated bound).

## A marked pair-row extension

In some selected-member applications, besides singleton lifts at y and
opposite centers X, one also knows pair members with grid trace{y,h},
for one fixed other center h in the same factor as y. For a fixed exterior
pair P, at most one such member can contain P, since its full four-set
is determined. Its pair-link edge is yh. The singleton pair-link edges
join X union{y} to exterior points and avoid h. Thus h is a leaf when
the pair member is included, and the graph remains bipartite: place h
on the exterior side of the bipartition. The same total capacity4 applies
to these selected singleton and pair members together.

This extension is only for one selected pair category incident to y.
No bipartite claim is made for arbitrary pair members in both grid factors.
