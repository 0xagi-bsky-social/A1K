# Complete degree-17 link sectors at order 56

A hypothetical sunflower-free 56-member family with maximum degree seventeen uses exactly eighteen points, including the central point. Eleven physical classes exhaust its possible complete link. The following strict integer prices use the labelled inputs in the eleven files `../first_i.txt`. The independent replay reconstructs the complete secondary triple-link catalogue from a second set of enumeration files and recomputes both exact integer objectives.

| Class | Strongest order excluded in this index | Strict margin | Evidence |
|---:|---:|---:|---|
| 0 | 56 | 3,483,020 | [Certificate](price_0_-1_56_1_hall_tight_nine_cells_c62_h61_local_outer_support20_exact18_ten8_augment_flips_board_global9.json) · [Independent replay](root0_exact18_56_integer_replay.log) |
| 1 | 56 | 3,242,374 | [Certificate](price_1_-1_56_1_hall_connect_sc_tight_nine_cells_c62_h60_pair8_local_outer_support20_exact18_ten8_board_global9.json) · [Independent replay](root1_exact18_56_integer_replay.log) |
| 2 | 55 | 96,666,695 | [Certificate on a padded eighteen-point board](price_2_-1_55_1_hall_tight_nine_cells_c62_h60_pair8_s40_local_outer_support20_s19_b18_ten8_augment_flips_fresh_named_board_ac_allcap_int_global9.json) · [Independent replay](root2_exact18_55_integer_replay.log) · [Earlier order-56 check](TYPE_TWO_56.md) |
| 3 | 56 | 1,495,875 | [Certificate](price_3_-1_56_1_hall_tight_nine_cells_c62_h61_local_outer_support20_exact18_ten8_augment_flips_named_global9.json) · [Independent replay](root3_exact18_56_integer_replay.log) |
| 4 | 55 | 2,687,777 | [Argument and certificate](TYPE_FOUR.md) · [Independent replay](root4_full_55_integer_replay.log) |
| 5 | 56 | 6,779,981 | [Certificate](price_5_-1_56_1_hall_connect_tight_nine_cells_c62_h61_local_outer_support20_exact18_ten8_augment_flips_board_ac_global9.json) · [Independent replay](root5_exact18_56_integer_replay.log) |
| 6 | 55 | 72,625,405 | [Argument and certificate](TYPE_SIX.md) · [Independent replay](root6_global9_55_integer_replay.log) |
| 8 | 56 | 5,365,171 | [Certificate](price_8_-1_56_1_hall_connect_sc_tight_nine_cells_c62_h60_pair8_local_outer_support20_exact18_ten8_augment_flips_fresh_board_allcap_int_global9.json) · [Independent replay](root8_exact18_56_integer_replay.log) |
| 7 | 55 | 74,676,219 | [Argument and certificate](TYPE_SEVEN.md) · [Independent replay](root7_55_integer_replay.log) |
| 10 | 56 | 4,723,312 | [Certificate](price_10_-1_56_1_hall_connect_sc_tight_nine_cells_c62_h60_pair8_local_outer_support20_exact18_ten8_board_global9.json) · [Independent replay](root10_exact18_56_integer_replay.log) |

Each order-55 exclusion also excludes the same complete link at higher orders by retaining all seventeen designated members while restricting the family. For classes 0, 2, 3 and 5 the current certificates use the order-56 ground-set result. The positive exterior-site hull excludes unused positions. Classes 0, 2 and 5 use the capacities of the finite exterior complement. In class 5, the connected blocker graph is imposed at the central root. The augmented model also uses 3,400 cliques conditional on one selected exterior row. Its verifier explicitly tests all 179,740 pair witnesses. [Finite counting argument and code](FINITE_COMPLEMENT.md) · [Root connectivity theorem](../../support26/ACTUAL18_AT56.md)

Only class 9 remains at order 56. Classes 0, 1, 3, 5, 8, 9 and 10 remain at order 55. These calculations establish computer-assisted partial cases. The original target also includes every family of order 55 of maximum degree at most sixteen.

All remaining links split into an intersecting nine and a disjoint intersecting eight. Thus every singleton cell at any anchor has size at most nine in this entire maximum-seventeen sector. Only the central point p can attain nine. Each of its seventeen rows meets eight or nine of the others in p alone, so its three remaining singleton cells have size at most seven. The frequency of the singleton at p is eight on the nine-row component and nine on the eight-row component.
