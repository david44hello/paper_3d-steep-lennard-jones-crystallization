# Kernel axiom audit

Lean reported dependencies for 87 distinct declarations in 105 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Crystal.Main.theorem_1_1` | 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Main.theorem_1_2` | 13, 14, 15, 16, 17, 18, 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Main.theorem_1_3_gaussian` | 20, 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Main.theorem_1_3_power` | 22, 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Main.theorem_1_3_riesz` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Main.theorem_6_1` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_10_tangent` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_1_pressure` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_1_unit` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_2_balance` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_2_stackings` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_3_relaxed` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_4_gap` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_5_derivative` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_6_jump` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_6_pressure` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_7_shape` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_8_axis` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_3_9_band` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_4_10_near` | 78 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_4_3_stacking` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_4_4_value` | 72 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_4_5_constant` | 73 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_4_6_tail` | 74 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_4_7_value` | 75 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_4_8_cancel` | 76 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_4_9_far` | 77 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_5_2_balance` | 82 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_5_2_nonneg` | 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_5_2_weights` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_5_3_radial` | 84 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.formula_6_2_exceptional` | 93 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.gauss_sum_converges` | 105 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_1_cells` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_1_contacts_and_types` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_1_fixed_charts` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_1_incidences` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_1_labelled_chart` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_1_layers` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_1_pure_patch` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_2_changed_reference` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_2_linear_rigidity` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_2_octahedron` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_2_rigidity` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_2_tetrahedron` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_3_differentials` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_3_partition` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_3_share` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_3_tiling` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_3_voronoi` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_4_long_pairs` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_2_4_zero_strain` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_5_2_balance` | 87 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_5_2_bounded` | 88 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_5_2_flux` | 90 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lemma_5_2_periodic` | 89 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.lj_sum_converges` | 104 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.model_sum_converges` | 106 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.power_sum_converges` | 103 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.prop_4_1` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.prop_4_1_cut` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.prop_4_1_regular_energy` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.prop_5_1_localized_volume` | 79 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_1_parameter` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_2_axial_pressure` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_2_axial_ratio` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_2_branches` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_2_crossing` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_2_gaussian_parameter` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_2_repulsive_gap` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_2_volumes` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_3_3_off_band` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_4_1_site_sum` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_5_1_gap` | 83 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_5_1_reassigned` | 86 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_5_1_transfers` | 85 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_6_equality` | 95 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_6_exceptional_sites` | 94 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_6_pruning` | 91 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_6_regular_sites` | 92 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_7_1_deficient_sites` | 97 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_7_1_minimum` | 96 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_7_2_gaussian_minimum` | 99 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_7_2_minimum` | 98 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_7_3_classification` | 100 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_7_4_cube_constant` | 101 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.section_7_4_minimum` | 102 | `Classical.choice`, `Quot.sound`, `propext` |
