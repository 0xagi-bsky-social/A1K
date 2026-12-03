# Six link prices force 525 disjoint pairs on eighteen sites at maximum degree fourteen

Suppose a 55-member four-family with no ordinary three-sunflower uses eighteen points and has maximum point degree fourteen. Its minimum degree is at least nine and it has at most nine degree-fourteen points. Write E for the number of unordered disjoint member pairs, T for the number of pairs meeting in exactly three points, and d for an individual point degree. [Minimum degree](../../frontier20261127/m14_55/MINIMUM_NINE.md) · [Upper limit on maximum-degree points](../../frontier20261127/m14_55/TEN_MAXIMA_EIGHTEEN.md)

The direct link-weight inequality in the parallel calculation already yields the same six final prices and the same edge bound. The calculation below reconstructs those six constants by combining the triple-intersection count with the parity bound. [Direct calculation](../shores/NEAR_FULL.md)

At a given point count disjoint pairs m and two-element overlaps b in its complete triple link, and put w=3d²+6m−2b. Thus Σw=18480−12E and Σb=3T. For degrees d from nine to fourteen let η(d) be the minimum of 4b−w over the physical triple links on at most seventeen satellites. The last column gives Q(d)=3d²−(d mod 2)−η(d)/3.

| d | η(d) | Q(d) |
| ---: | ---: | ---: |
|9|−351|359|
|10|−426|442|
|11|−513|533|
|12|−612|636|
|13|−705|741|
|14|−810|858|

Since 12T≥18480−12E+Ση(d), substitution into the parity-corrected overlap inequality 8E≥12320+4T−Σ(3d²−(d mod 2)) yields

    12E ≥ 18480 − ΣQ(d).

The five successive differences of Q are 83, 91, 103, 105 and 117. Thus Q is discretely convex. Sort the eighteen degrees in decreasing order. Their prefix sums are bounded by 14k, by 126+13(k−9) for k≥9, and by 220−9(18−k). The vector with nine fourteens, three thirteens, one ten and five nines attains the least of these bounds for every k. It majorizes the actual degree sequence, so ΣQ(d)≤9·858+3·741+442+5·359=12182. It follows that **E≥525**. [Link-table calculation](six_prices.py) · [Integer receipt](six_prices.log) · [Overlap inequality](TRIPLE_GRAPH_55.md)
