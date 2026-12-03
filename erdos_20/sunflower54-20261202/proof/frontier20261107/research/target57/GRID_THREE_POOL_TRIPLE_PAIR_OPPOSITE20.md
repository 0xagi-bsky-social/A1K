# Three tails beside a triple pair category bound the opposite total by twenty

13 November 2026. Ordinary selected-member proof under maximum ambient
point degree16. No catalogue, support cutoff or endpoint is used.

Let X,Y be disjoint triads of an actual full SF4 grid. Suppose y,h are
distinct members of Y and their exact pair category has three members.
Their exterior residues form a triangle on T={a,b,c}: the pair-link
also contains the disjoint X-triangle, so the three exterior residue
edges are intersecting and SF2. Suppose the singleton pool at y has
three selected tails H. Each H-tail covers that T-triangle.

In the y-link, each T-pair already occurs in its h-row and can occur
in at most one H-tail. The three tails therefore each use exactly one
different T-pair; a tail equal to T would exhaust all three capacities
and leave no room for the other tails. Write

    H={ab alpha, ac beta, bc gamma},

where alpha,beta,gamma avoid T and the grid. Opposite singleton tails
are three-covers of H. For any exterior pair P the marked-pair extension
of GRID_SINGLETON_PAIR_CAPACITY4.md gives remaining capacity

    4 - d_H(P) - 1_(P is a T-pair).

The completions have three possible equality patterns, up to permuting T.

## All completions coincide

Put alpha=beta=gamma=v. Opposite singleton members through v number at
most16-3=13, since the three selected H-lifts already contain v.
An opposite tail avoiding v contains a T-pair. Each of the three
T-pairs has remaining capacity2. The opposite total is at most19.

## Exactly two completions coincide

Put alpha=beta=v, gamma=w, with v different from w. The two-covers of H
are exactly

    ab, ac, bc, aw, bv, cv, vw,

with remaining capacities2,2,2,4,3,3,4, whose sum is20. Every internal
triple contains one of these pairs: the complementary pair graph has
only av,bw,cw and contains no triangle. H has no common point, so any
three-cover using a point outside its support contains a two-cover.
Thus the listed pair capacities bound all opposite singleton members.

## All completions are distinct

The two-covers are exactly

    ab, ac, bc, a gamma, b beta, c alpha,

with remaining capacities2,2,2,4,4,4, whose sum is18. An internal
three-cover containing none of these pairs must be {alpha,beta,gamma}:
it uses at most one point of T, and if it uses a, the third H-tail
requires b,c or gamma, each creating one of the prohibited pairs.
The same holds for b,c. That last triple has global triple capacity2.
Every exterior three-cover contains a two-cover, since H has no common
point. The opposite singleton total is therefore at most20.

These cases exhaust the possible coincidences and prove the bound20.
In a fresh one-positive-factor board where the zero-pair factor has
singleton total at least21, every endpoint of a triple category must
therefore have singleton count at most2. The additional21 premise must
be established separately before using that consequence.
