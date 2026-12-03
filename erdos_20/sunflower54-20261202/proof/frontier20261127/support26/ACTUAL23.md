# Actual support at orders 55 and 56

Every 55-member family of four-sets without an ordinary three-petal sunflower uses at most **23** points. Every 56-member family uses at most **21**. Each bound applies directly to the union of the original family's members. Point degrees can attain only the following maxima in a hypothetical family.

| Number of sets | Maximum point degree 14 | 15 | 16 | 17 |
|---:|---:|---:|---:|---:|
| 55 | 20 | 22 | 23 | 23 |
| 56 | 18 | 21 | 21 | 21 |

The entries are upper bounds on actual support. The minimum possible maximum point degree is fourteen by the [degree-thirteen exclusion](../regular18/ROW_COMPATIBILITY.md). The [degree-eighteen exclusion](../single18/MAXIMUM_SEVENTEEN.md) supplies the other endpoint. Every 55-family has minimum degree at least two; at size 56 the minimum is at least three. Every 56-family under the degree-fourteen cap uses at most eighteen points and has minimum degree at least six. [Private-site and deletion argument](../structure/NO_PRIVATE55.md) · [Eighteen-point bound](../board17_general/NINETEEN_CLOSED.md) · [Restricted minimum degree](../board17_general/FOUR_SITE_DEGREE_EXCLUSION.md)

Use the complete catalogue of triple links at each point and the simultaneous four corner tokens of every row. In the token at a corner of degree d, the three entries have quotient and remainder upon division by four. Their sums r,s count the other rows meeting the present one in three and two places through this corner. Its singleton-cell size is u=d−1−r−s and its corner score is 3(d+u)−r. For a row with g disjoint neighbors, the four scores add to 6(N+1−g). Drop every row whose three largest singleton sizes plus 2g exceed 64. Restrict point degrees to the relevant sector and iterate the following implications: a complete link cannot use an absent row token, and a row cannot use a token with no supporting complete link. [General cell bound](../board17_general/THREE_CELLS_UNRESTRICTED.md)

Count all complete stars, but retain as separate row columns only those with at least one point of degree at most five. At such degrees, total token supply equals demand from these rows. For other degrees the supply is at least this partial demand. The incidence total is 4N. The full sum of point weights is at least 11,952 at 55 rows and 12,492 at 56; it is also at least the sum of 6(N+1−20) over every row plus the exact excess in the selected rows. Include the bounds on private, degree-two, and high sites. For the first 56-sector prices the weaker degree-two restrictions in the [separate classification](../structure/NO_PRIVATE56.md) suffice. [55-member point weights](../cycle/TEN_DEFICIT.md) · [56-member point weights](../cycle/EIGHT_DEFICIT.md)

For the dual price y at integer scale L=100,000,000, subtract the signed price of each column from L times its contribution to support. If the greatest positive residual for a star is a and that for a selected row is b, any true family has

    L times its support ≤ price of the prescribed totals + (previous support upper) times a + N times b.

The earlier bound on actual support is initially 26 in both cardinalities. An initial 55-degree-fourteen price reduces it to 20; the initial 56 prices reduce the fifteen, sixteen and seventeen sectors to 22,22,23. The stronger price reuses these upper bounds. For example, at size 55 and maximum degree 16 the numerator is 2,385,300,357, strictly smaller than 24 times the scale. For size 56 and maximum degree 17 it is 2,152,321,462, strictly smaller than 22 times the scale. A separately written C++ checker reads the physical stars and binary row census afresh and reproduces all seven strengthened integer numerators. [Prices and domain construction](corner_support.py) · [Independent implementation](check_corner.cpp) · [Initial replays](independent_base.log) · [Seven strengthened replays](independent_64.log)

The 55-row [23-label SAT instance](../finite/counterexample55_fin23.cnf.gz) has 230,461 variables and 1,067,187 clauses. The 56-row [21-label instance](../finite/counterexample56_fin21.cnf.gz) has 242,160 variables and 1,053,588 clauses. [55-row receipt](../finite/order55_fin23.log) · [56-row receipt](../finite/order56_fin21.log). A trial on the strengthened 23-label formula was interrupted under memory pressure and produced no decision. Both finite exclusions are open.
