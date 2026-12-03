# Minimum point degrees at sizes 55 and 56

**Theorem.** Every point used by a sunflower-free family of 55 four-sets belongs to at least two members. At size 56 every used point belongs to at least three. For both cardinalities these assertions concern the original family on its actual support.

The [unrestricted three-cell bound of 64](../board17_general/THREE_CELLS_UNRESTRICTED.md) and the four-corner trace identity give, at a private point x of a row R in an N-member family,

    2 + sum of the other three point degrees ≥ 2N − 61 + t,

where t is the number of other rows containing the triple R minus x. There is at most one point of degree at least sixteen, and the maximum point degree is seventeen. The sum of any three distinct point degrees is therefore at most 17+15+15=47. [Degree cap](../single18/MAXIMUM_SEVENTEEN.md) · [High-point uniqueness](../nonadj18/sixteen16/AT_MOST_ONE_SIXTEEN.md)

At size 56 even t=0 would require that sum to be at least 49. At size 55 a repeated residual triple has t=1 and would require at least 48. If a 55-member private row has a unique residual triple, duplicate that row using a fresh label in place of its private endpoint. This preserves sunflower avoidance and gives 56 members with private points, just excluded. Thus 55 members also have no private point. A point of degree two in a 56-family would become private in the 55-family obtained by deleting either incident row.

The [unrestricted affine and zero-private support prices](../private27/PRIVATE_REQUIRED.md) now place every individual 55- or 56-member family on at most 26 actually used points. At 56 rows the earlier degree-sector calculations already improve this to 23: the maximum-degree-fourteen sector uses at most eighteen points, the sectors of degrees fifteen and sixteen at most twenty-two, and degree seventeen at most twenty-three. [Small-degree sector](../board17_general/NINETEEN_CLOSED.md) · [Independent integer prices](../support26/independent_base.log)
