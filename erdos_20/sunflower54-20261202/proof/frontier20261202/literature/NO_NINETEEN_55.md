# No nineteen-row neighborhood in the remaining size-55 sector

Suppose that F is an ordinary three-sunflower-free family of 55 four-sets on eighteen occupied points, with maximum point degree sixteen. No member of F has nineteen disjoint neighbors.

The proof fixes a putative defining row R, its full neighborhood H and a point of maximum degree within H. An independently regenerated catalogue covers all triple links on thirteen satellites. The neighborhood has at most fourteen sites and maximum degree at most eleven. Degrees at most seven contradict the sharp independent extremum seventeen. Degree eight has 2,133 marks on the smaller board, all excluded, and none on exactly fourteen sites. In degree ten the minimum-weight rooted triple system gives a direct contradiction. The doubled-pentagon reduction, including its one-missing-copy case, applies on both boards. [Mathematical reductions and exterior inequalities](GLOBAL_NINETEEN_WORKING.md) · [Independent link inventory](link_domain11.log) · [Degree-eight evidence](NO_NINETEEN_17_14.md) · [Pentagonal obstruction](GLOBAL_NEAR_DOUBLE19.md)

| Actual shore board | Maximum shore point degree | Root classes | Traversal nodes | Marked neighborhoods | Remaining |
| --- | ---: | ---: | ---: | ---: | ---: |
| At most thirteen sites | 9 | 12,765 | 83,554,830 | 676,235 | 0 |
| At most thirteen sites | 10 | 10,899 | 55,390,180 | 6,698,976 | 0 |
| At most thirteen sites | 11 | 4,883 | 12,076,641 | 3,291,807 | 0 |
| Exactly fourteen sites | 9 | 12,968 | 94,226,376 | 63 | 0 |
| Exactly fourteen sites | 10 | 11,390 | 48,209,835 | 349,381 | 0 |
| Exactly fourteen sites | 11 | 5,459 | 9,355,722 | 469,761 | 0 |

The two degree-ten entries each include the analytically excluded root. The six domains cover 58,364 root–board pairs. The generator visits 302,813,584 nodes and produces 11,486,223 marked neighborhoods. Every marked neighborhood fails a necessary integer exterior bound for size 55. The smaller-board generation streams also match the earlier computation for seventeen ambient sites, shard by shard, byte for byte. The four exact checker and generator binaries match independent recompilation. [Terminal reconciliation](no_global19.json) · [Domains and commitments](global19_full_stage.json) · [Binary reproduction](global19_binaries.json) · [Reconciliation source](close_global19.py)

The independent proof that every remaining size-55 family must have such a neighborhood gives a contradiction. Together with the exclusions of the other support and degree sectors and the classical 54-row witness, this proves the ordinary four-uniform, three-petal extremum equals 54. This is an ordinary computer-assisted proof using the stated prior classifications. The full enumeration and its composition have no end-to-end Lean certificate here. [Existence of a nineteen-neighborhood](../sixteen/REQUIRED_NINETEEN_55.md) · [Other sectors and dependencies](../UPPER55.md) · [Concrete kernel-checked lower witness](../../frontier20261107/research/target56/lower/README.md)
