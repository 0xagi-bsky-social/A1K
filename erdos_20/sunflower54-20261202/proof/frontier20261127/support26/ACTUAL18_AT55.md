# Every 55-member family uses at most eighteen points

Let F be any family of 55 distinct four-element sets avoiding a three-member sunflower, with empty core allowed. Its actual union has size either 17 or 18. This improves the unrestricted finite decision for the upper bound 54 to eighteen labels. There is an explicit 54-family on exactly eighteen sites.

Previous results exclude fewer than seventeen or more than nineteen sites. At nineteen sites the only possible maximum degree is sixteen, attained once. Let E be the number of disjoint pairs and D=1100−2E. The independent disjoint-edge lower bound at this support is E≥536 and the upper bound at this order is E≤544. Therefore D is one of the nine even integers 12 through 28. The total link weight is W=6·55·36+6D; it equals the sum of the four token weights over each row. Some row has deficit at least two. [Nineteen-site maximum restriction](NINETEEN_ONLY_SIXTEEN.md) · [Lower edge bound](../cycle/TWO_FULL_SHORES.md) · [Upper edge bound](../cycle/TEN_DEFICIT.md) · [Low disjoint-degree row](../cycle/LOW_DISJOINT_ROW.md)

Fix D and assign an integer price z to each incidence token and a signed integer rate to the link weight. Give a physical point-link minus the sum of its token prices plus its weight times the rate, and give each whole-row type the sum of its four token prices. The total must be rate·W. On the link side compute the maximum over nineteen choices, exactly one of degree sixteen, with total degree deficit 19·16−220=84. On the row side maximize over 55 choices of total deficit D, with one row designated to have deficit at least two. Repeating types is allowed in both independent maximizations. For each possible single link or row, compute the corresponding upper bound with that item required. Drop it if the bound falls below rate·W. Also discard an item that uses a token missing on the opposite side. These operations retain every possible realization, by substituting its other 18 links or 54 rows into the recurrence.

On each remaining domain use a second signed vector for the token-incidence differences and the seven counts: number of links, number of degree-sixteen links, summed link-degree deficit, exact W, number of rows, order-D sum of row deficits and number of rows of deficit at least two. The target vector is (19,1,84,W,55,D,1) with last coordinate a lower bound. Its price is nonpositive. Correct for negative individual column prices by subtracting 19 times the smaller of zero and the minimum link price and 55 times the smaller of zero and the minimum row price. The resulting upper must be nonnegative in any actual family. The direct C++ reconstruction gives the opposite strict sign in every case.

| D | Surviving link signatures | Surviving row signatures | Final integer upper |
|---:|---:|---:|---:|
|12|27803|239829|−19140554|
|14|24857|179843|−17230150|
|16|21764|158352|−35331280|
|18|18165|142722|−32597893|
|20|14133|106124|−44697795|
|22|9775|51610|−32092024|
|24|6842|23615|−29800931|
|26|4345|5887|−51308393|
|28|213|336|−314497267|

The independent verifier reads the raw triples, tokens, row signatures and forbidden profiles and reevaluates all selected inequalities in integer arithmetic. No linear-programming status is used in this last inference. The encoded finite problem tests 55 distinct four-sets on 18 labels, allowing unused labels, so it encompasses both possible actual support sizes. Satisfiability is unresolved. [All nine exact certificates](../cycle/order55_19_all_prices.txt) · [Independent C++ verifier](../cycle/check_sector.cpp) · [Final numerical replay](../cycle/order55_19_all_checked.log) · [18-label instance](../finite/counterexample55_fin18.cnf.gz) · [DIMACS receipt](../finite/order55_fin18.log) · [54-family control](../finite/control54_fin18.log)
