# Noncooccurring degree-eighteen and degree-sixteen points force at most 54 rows

Let F be any finite family of distinct four-sets without a three-petal sunflower, on arbitrary support. Suppose p and q have degrees eighteen and sixteen, respectively, and never occur together. Their full stars contain 34 rows. All outsiders avoid both p and q.

Delete a single row through p. The degrees become seventeen and sixteen, and the number of outsiders is exactly unchanged. The first-stage outsider bound for every sixteen/seventeen type pair in the [previous census](../sixteen17/SEVENTEEN_SIXTEEN.md) uses only the unconditional incidence caps 20,6,2. Thus every such *first-stage* bound applies to the family after the row deletion, even when it has only 54 rows. For each eighteen-link type, deleting different rows may give different seventeen-link types. The inherited outsider upper is the minimum over all these valid reductions. This reasoning uses no intersecting-subfamily cap at order 55.

The [deletion verifier](deletions.py) compares every one of the 18 literal row deletions of each of the four eighteen-triple types to the full oriented permutation orbits of the eleven size-seventeen types. For 147 of the resulting 37×4 pairs of complete sixteen- and eighteen-links, the inherited outsider upper is at most twenty. The sole exception is the sixteen type 25 with eighteen type 2 (P10+P8b), for which the inherited upper is 21. [Complete deletion table](deletions.log)

For that last pair fix the complete sixteen-link, enumerate both mobile components of the full eighteen-link, and count feasible outsider traces exactly as for the seventeen-link. The complete direct and independent projections both give an outsider upper of 20 on 4,317 relative support boards and 9,324,720 oriented layouts covering 15,745,930 board traces. Hence every noncooccurring pair has |F|≤34+20=54. [Direct enumeration](batch_25_2.log) · [Independent enumeration](multiverify_25_2.log)

The bound twenty is an upper estimate for each case. No extremizer at equality is asserted.
