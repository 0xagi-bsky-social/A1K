# One grid eight-pool bounds the opposite singleton total by16

8 November 2026. Ordinary strengthening proposed by the parent and
independently checked by descent. The earlier bound20 note is preserved.
This proof removes its factor-completion and intersecting-SF4 bound27
premises. Only universal I8 classification and pair/triple capacities
remain as named structural imports.

Let F be simple SF4, including the empty-core prohibition. Let X,Y
be disjoint triads with all nine grid cells actual, and put V=X union Y.
Suppose at some x in X there are eight actual members with exact
V-trace{x}. Let H be their residual triples. For every y in Y let
S_y be any actual collection with exact V-trace{y}. Then

    sum_(y in Y) |S_y| <=16.                         (1)

The sharper type-dependent bounds are10 when H is Q8,14 for adjacent
P8, and16 for nonadjacent P8. There is no endpoint, maximum-degree,
noR15, full trace-partition, or factor-completion assumption.

## Grid witnesses and exact capacities

The tails H avoid V and are intersecting: in L_x, two disjoint
tails and any actual grid triple would be an empty sunflower.
Thus H has one of the three I8 types listed below. Every opposite
singleton tail T meets every H-member A, since otherwise the
actual grid cell (X minus{x}) union(Y minus{y}) would be disjoint
from both x+A and y+T. Consequently every T is a three-cover of H.

All marked centers lie in V, outside every tail support under
consideration. A tail triple already used in H has its actual
x-completion, so at most ONE other actual member can use that
triple. A different fixed triple has capacity at most TWO.
A fixed pair has ambient codegree at most SIX. All opposite
singleton lifts are distinct from the x-pool and from one another;
coincidences of their tails are counted against these capacities.

## Q8: bound10

Write H=Q8(h,k;A;u,v). A three-cover not containing the hub pair hk
must be one of its six core triples h+P or k+P, with P an A-pair.
Indeed a cover with neither hub needs two A-points and both leaves,
requiring four points; a cover with just one hub needs two A-points.
Those six core triples have already used one completion each in H,
so they permit at most six opposite lifts. The hub pair hk already
occurs in H's two leaf members, leaving at most four other ambient
members through hk. The total is at most10, with arbitrary outside
points retained in the hk category.

## Adjacent P8: bound14

Normalize the support to A=012345 and the deleted P10 blocks to012,015.
The retained blocks are023,034,045,124,134,135,235,245. The unique
two-cover is34: every pair is avoided by exactly two P10 blocks,
and both have been deleted only for the pair complementary to the
union0125 of the deleted blocks.

Any three-cover with a point outside A therefore contains34. On A,
exactly twelve triples are covers, because failure means that the
complementary triple is one of the eight retained blocks. Four
cover triples contain34:034,134,234,345. The other eight are

    023,045,124,135,235,245,012,015.

The first six are retained H-members and each has only one remaining
ambient completion. The last two have at most two. Hence opposite
lifts whose tails do not contain34 number at most6+2*2=10.
The pair34 already occurs in the two H-members034 and134, leaving
at most four other ambient pair completions. Thus the total is at
most10+4=14. No finite exterior-support restriction is imposed on
the34-containing tails.

## Nonadjacent P8: bound16

Normalize the deleted blocks to012,034, intersecting in one point.
No pair covers H: the two P10 blocks avoiding any pair have union
of size four, whereas the deleted blocks have union of size five.
Every three-cover consequently lies wholly in A=012345.

There are exactly twelve such triples. They comprise all eight
retained H-members, together with the two deleted blocks012,034
and their complements345,125. The retained triples each permit
at most one further actual completion; the other four permit at
most two. Therefore the total opposite singleton lifts are at most

    8*1+4*2=16.

This is a direct capacity count. It does not require the opposite
collections to be mutually intersecting, P8 support isolation, a
factor-completion point, or the intersecting rank4 bound27.

## Fresh full-grid use

Whenever a fresh grid board has any exact singleton class of size8
on one factor, (1) bounds the total singleton classes on the other
factor by16. In particular the proposed Oempty boundary with factor
sizes888 and777 is impossible, since21>16. Deriving the complete
fresh grid board, or forcing a size8 class when none is given, is
separate from this universal lemma. No global no-grid conclusion
is asserted by this note alone.
