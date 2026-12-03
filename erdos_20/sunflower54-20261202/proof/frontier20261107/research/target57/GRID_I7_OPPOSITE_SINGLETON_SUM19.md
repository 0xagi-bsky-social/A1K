# A seven-pool in a full grid bounds the opposite singleton total by19

8 November 2026. Ordinary universal lemma with an explicit external complete
I7 classification premise. The finite cover table is stated separately for
kernel checking; this note is not itself a full Lean family theorem.

Let F be simple SF4, including the empty-core prohibition. Suppose it contains
all nine cells of a grid on two disjoint triads X,Y. At x in X suppose there
are seven actual members with exact grid trace{x}, whose residual triples
form H. For each y in Y let S_y be any collection of actual members with
exact grid trace{y}. Then

    sum_(y in Y) |S_y| <=19.

The type bounds for the external canonical models H0,...,H7 are respectively
19,19,17,19,17,17,17,13. No endpoint, noR15, support cutoff, factor completion,
or degree improvement is assumed.

## Literal capacity argument

The seven tails H are intersecting: two disjoint tails together with an
actual grid triple in L_x would be an empty sunflower. Every opposite tail
T meets every member of H, since the grid cell omitting x and its opposite
center would otherwise be disjoint from both lifted members.

Put U=support(H). No one-point set covers H: otherwise deleting that point
would give an SF2 family with seven members, exceeding the universal bound6.
Consequently every three-cover T either contains a two-cover e of H wholly
inside U, or is a triple contained in U which contains no two-cover. This
also handles arbitrary outside points: if T has an outside point, T intersect
U is a cover of size at most2, and must be a two-cover.

For each two-cover e, the total number of opposite lifted members containing
e is at most6-d_H(e), since its d_H(e) original x-lifts already use that
many ambient pair-codegree slots. We may sum these bounds even when a tail
contains more than one two-cover; this overcounts and remains an upper bound.

For each remaining triple t inside U, its opposite lift multiplicity is at
most2 minus the indicator that t belongs to H. Its original x-lift has
already used one ambient triple-codegree slot in that case. These lifts are
distinct across opposite centers and from the original seven lifts.

Thus the asserted bound is the following explicit finite expression:

    sum_(two-covers e) (6-d_H(e))
      + sum_(three-covers t containing no two-cover) (2-1[t in H]).

## Complete eight-model table

The models are the primary rank-three H0--H7 table already pinned in the
research foundation; their exact literal triples are repeated in the
accompanying finite artifact. A pair is a two-cover exactly when it meets
all seven listed triples. The remaining triples are tested by the same
predicate after excluding those containing a listed two-cover.

|Model|Two-covers, with their H-codegrees|Remaining retained triples|Remaining new triples|Bound|
|---|---|---:|---|---:|
|H0|none|7|015,024,045,123,135,234|19|
|H1|none|7|025,035,045,123,124,134|19|
|H2|12:1|6|034,035,045|17|
|H3|none|7|015,023,035,124,145,234|19|
|H4|24:1|6|013,015,135|17|
|H5|45:2|5|013,024,123,135|17|
|H6|35:2;45:2|3|012,014,023|17|
|H7|01:2;04:2|3|123|13|

The first seven models have support012345, the last0123456. Enumerating
all pairs/triples on0123456 is also valid for all models: for a six-point
model the extra point6 cannot create an additional pair-cover, and every
triple-cover using6 contains an existing two-cover and is excluded from the
remaining-triple category. This convention is used in the finite artifact.

The worst value19 proves the claim. The selected-Q7 bound17 already proved
in descent/full_grid_q7_opposite_singleton_sum17.md is the H2 case. This new
lemma does not assert that an arbitrary grid has a singleton-seven pool or
exclude the full grid at N58; those are separate obligations.
