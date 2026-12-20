#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Scanning ATG/, ATG.lean, Challenge.lean, and Solution.lean for cheat tokens ==="
if grep -rnE "(^|[^[:alnum:]_])(skipKernelTC|implemented_by|extern|native_decide|admit|axiom|opaque)([^[:alnum:]_]|$)" \
  ATG ATG.lean Challenge.lean Solution.lean; then
  echo "FAIL: Found forbidden cheat token!"
  exit 1
fi
echo "PASS: Zero cheat tokens in ATG/, ATG.lean, Challenge.lean, and Solution.lean."

echo "=== 2. Scanning ATG/, ATG.lean, and Solution.lean for proof sorrys ==="
if grep -rnE "^[[:space:]]*sorry([^[:alnum:]_]|$)|([^[:alnum:]_]|^)by[[:space:]]+sorry([^[:alnum:]_]|$)" \
  ATG ATG.lean Solution.lean; then
  echo "FAIL: Found sorry in ATG/, ATG.lean, or Solution.lean!"
  exit 1
fi
echo "PASS: Zero proof sorrys across all 18 modules in ATG/, ATG.lean, and Solution.lean."

if [[ "${1:-}" == "--full-clean" ]]; then
  echo "=== 3. Running full clean Lean 4 build (lake clean && lake build ATG Solution) ==="
  lake clean
else
  echo "=== 3. Running cold ATG + Solution package build (rm -rf .lake/build && lake build ATG Solution) ==="
  rm -rf .lake/build
fi
build_log="$(mktemp)"
trap 'rm -f "${build_log}"' EXIT
lake build ATG Solution 2>&1 | tee "${build_log}"
if grep -qiE "warning:" "${build_log}"; then
  echo "FAIL: Warnings detected during lake build ATG Solution!"
  exit 1
fi
echo "PASS: Cold build succeeded with 0 errors and 0 warnings."

echo "=== 4. Running built-in Lean kernel checker (all 18 ATG modules and Solution) ==="
ulimit -n 65536 2>/dev/null || ulimit -n 32768 2>/dev/null || ulimit -n 8192 2>/dev/null || ulimit -n 4096 2>/dev/null || true
if [[ "$(uname -s)" == "Darwin" ]]; then
  while IFS= read -r mod; do
    lake env leanchecker "${mod}"
  done < <(sed -n 's/^public import //p' ATG.lean)
  lake env leanchecker Solution
else
  lake env leanchecker ATG
  lake env leanchecker Solution
fi
echo "PASS: leanchecker verified all exported declarations in ATG and Solution."

echo "=== 5. Running Lean kernel #print axioms audit ==="
axioms_out="$(lake env lean --stdin <<'EOF'
import Solution

#print axioms ATG.Tier1.adelic_matrix_product_inequality
#print axioms ATG.Tier1.localDeficit_pos_of_bruhatTitsSpan_pos
#print axioms ATG.Geometry.croftonWidth_triple
#print axioms ATG.Geometry.euc2_dist_calib
#print axioms ATG.Geometry.euc2_equilateral_croftonWidth
#print axioms ATG.Geometry.euc2_rect_croftonWidth
#print axioms ATG.Geometry.hyp_cut_finite
#print axioms ATG.Geometry.hyp_croftonDist_vertical
#print axioms ATG.Geometry.hyp_croftonDist_eq_dist
#print axioms ATG.Geometry.croftonWidth_convex_quad
#print axioms ATG.Geometry.hyp_horocycle_crossingWalls_empty
#print axioms ATG.Geometry.hyp_horocycle_quad_croftonWidth
#print axioms ATG.Geometry.cw4_curvature_phase_shift
#print axioms ATG.Geometry.cw4_strict_separation_hyperbolic_ideal_at_254
#print axioms ATG.Geometry.cw4_flat_upper_exceeds_ghz_at_254
#print axioms ATG.Geometry.hypRegularSquare_crossingWalls_empty
#print axioms ATG.Geometry.hypRegularSquare_crofton_geometry
#print axioms ATG.Geometry.hypRegularSquare_600_strict_separation_at_360
#print axioms ATG.Geometry.cw4_flat_upper_exceeds_ghz_at_360
#print axioms ATG.Tier2.cw_holographic_separation
#print axioms ATG.Tier2.cw_strict_separation_at_25
#print axioms ATG.Tier2.nonempty_twoPoint_croftonSpectralSystem
#print axioms ATG.Tier3.mod2_two_site_spectral_rigidity
#print axioms ATG.Tier3.mod2_sharedIndexDiagram_cut_rank_ge
#print axioms ATG.Tier3.mod2_cayleyHyperdet_ne_zero
#print axioms ATG.Tier3.mod2_unconditional_croftonCutEnergy_rigidity
#print axioms ATG.Tier3.mod2_hyperbolic_croftonCutEnergy_rigidity
#print axioms ATG.Tier3.tao_sliceRank_ghz3_ge
#print axioms ATG.Tier3.exists_valuationSubring_two_mem_maximalIdeal
#print axioms ATG.Tier3.mod2_charZero_field_sliceRank_ge
#print axioms ATG.Tier3.mod2_rational_sliceRank_ge
#print axioms ATG.Tier3.mod2_complex_sliceRank_ge
#print axioms ATG.Geometry.sharedIndex4_cut_rank_eq
#print axioms ATG.Geometry.sharedIndex_fin4_cut_rank_eq
#print axioms ATG.Geometry.cw4_cut_rank_1_3
#print axioms ATG.Geometry.cw4_cut_rank_one_three
#print axioms ATG.Geometry.cw4_cut_rank_2_2
#print axioms ATG.Geometry.cw4_cut_rank_two_two
#print axioms ATG.Geometry.cw4_cut_rank_ge
#print axioms ATG.Geometry.cw4_strict_separation_hyperbolic_ideal_of_253_le
#print axioms ATG.Geometry.cw4_strict_separation_hyperbolic_ideal_at_253
#print axioms ATG.Geometry.cw4_ideal_upper_ge_ghz_of_le_252
#print axioms ATG.Geometry.cw4_no_separation_hyperbolic_ideal_le_252
#print axioms ATG.Geometry.cw4_flat_upper_exceeds_ghz_of_le_12910
#print axioms ATG.Geometry.cw4_flat_upper_exceeds_ghz_at_12910
#print axioms ATG.Geometry.cw4_flat_strict_separation_of_12911_le
#print axioms ATG.Geometry.cw4_flat_strict_separation_at_12911
#print axioms ATG.Geometry.cw4_flat_square_strict_separation_of_12911_le
#print axioms ATG.Tier2.cw_cut_rank_all
#print axioms ATG.Tier2.no_bipartite_cut_rank_spectral_system_fin3
#print axioms ATG.Tier2.no_cutRank_only_croftonSpectralSystem_fin3
#print axioms ATG.Tier3.kSliceDecomp_implies_vanishesOnSubspaces
#print axioms ATG.Tier3.vanishesOnSubspaces_implies_kSliceDecomp
#print axioms ATG.Tier3.exists_valuationSubring_prime_mem_maximalIdeal
#print axioms ATG.Tier3.finrank_reduceSubspace_ge
#print axioms ATG.Tier3.chevalley_sliceRank_reduction
#print axioms ATG.Tier3.chevalley_rational_sliceRank_reduction
#print axioms ATG.Tier3.tao_vanishesOnSubspaces_diagK_ge
#print axioms ATG.Tier3.tao_sliceRank_ghzK_ge
#print axioms ATG.Tier3.modp_charZero_sliceRank_ghzK_ge
#print axioms ATG.Tier3.mod_prime_charZero_field_sliceRank_ge
#print axioms ATG.Tier3.modp_complex_sliceRank_ghzK_ge
#print axioms ATG.Tier3.modp_littleCW4_ne_restrict_ghz4
#print axioms ATG.Tier3.mod_prime_cw4_not_restrict_ghz4
#print axioms ATG.Tier3.two_error_matrix_rank_lower_bound
#print axioms ATG.Geometry.hyp_croftonWidth_shift
#print axioms ATG.Geometry.hyp_croftonWidth_scale
#print axioms ATG.Geometry.hyp_croftonWidth_inv
#print axioms ATG.Geometry.hyp_croftonWidth_sl2
#print axioms ATG.Geometry.hyp_croftonWidth_moebius
#print axioms ATG.Geometry.croftonWidth_convex_polygon
#print axioms ATG.Geometry.hyp_horocycle_polygon_nonConvexWalls_empty
#print axioms ATG.Geometry.hyp_horocycle_polygon_croftonWidth
#print axioms ATG.Geometry.cwk_softRank_le
#print axioms ATG.Geometry.flat_vs_hyp_kgon_steiner_ratio
#print axioms ATG.Geometry.γ_hyp_ideal_sub_one_eq
#print axioms ATG.Geometry.γ_flat_sub_one_le
#print axioms ATG.Geometry.cw5_hyperbolic_ideal_at_3121
#print axioms ATG.Geometry.cw5_hyperbolic_ideal_no_sep_at_3120
#print axioms ATG.Tier3.croftonWidth_submodular_of_nonempty_inter
#print axioms ATG.Tier3.croftonAnchorWidth_submodular
#print axioms ATG.Tier3.croftonAnchorWidth_co_mmi
#print axioms ATG.Tier3.wireDiagram_cutDim_mmi
#print axioms ATG.Tier3.ghz4_violates_mmi
#print axioms ATG.Tier3.flattenCut_tprod_rank
#print axioms ATG.Tier3.croftonCutEnergy_tprod
#print axioms ATG.Tier3.flattenCut_dsum_rank
#print axioms ATG.Tier3.croftonCutEnergy_dsum_le_sum_max
#print axioms ATG.Tier3.croftonCutEnergy_dsum_le
#print axioms ATG.Tier3.croftonCutEnergy_dsum_self
#print axioms ATG.Tier3.prime_matrix_two_error_rank_lower_bound
#print axioms ATG.Tier3.prime_two_error_matrix_rank_lower_bound
#print axioms ATG.Tier3.diagram_cut_two_error_rank_lower_bound
#print axioms ATG.Tier3.unconditional_two_error_croftonCutEnergy_bound
#print axioms ATG.Tier3.hyperbolic_two_error_croftonCutEnergy_bound
#print axioms ATG.Tier3.mod2_two_error_cayleyHyperdet_ne_zero
#print axioms ATG.Tier3.wireDiagram_cutDim_five_party_cyclic
#print axioms ATG.Tier3.ghz4_nonadj_violates_five_party_cyclic
#print axioms ATG.Tier3.ghz6_violates_five_party_cyclic
#print axioms ATG.Geometry.hypCircle_sorted_nonConvexWalls_empty
#print axioms ATG.Geometry.hypRegularPolygon_nonConvexWalls_empty
#print axioms ATG.Geometry.hypCirclePt_croftonDist
#print axioms ATG.Geometry.hypRegularPolygon_croftonWidth
#print axioms ATG.Geometry.hypRegularPolygon_erase_croftonWidth
#print axioms ATG.Geometry.hypRegularPentagon_strict_separation_at_5000
#print axioms ATG.Geometry.cw5_flat_no_separation_at_5000
#print axioms ATG.Tier3.crossesCut_compl
#print axioms ATG.Tier3.cutDim_compl
#print axioms ATG.Tier3.diagramCutEntropy_compl
#print axioms ATG.Tier3.sharedIndexDiagram_cutEntropy_sa
#print axioms ATG.Tier3.wireDiagram_C5_orbit1_sa
#print axioms ATG.Tier3.wireDiagram_C5_orbit2_mmi
#print axioms ATG.Tier3.wireDiagram_C5_orbit3_uplifted_mmi
#print axioms ATG.Tier3.wireDiagram_C5_orbit4_cyclic
#print axioms ATG.Tier3.wireDiagram_C5_orbit5
#print axioms ATG.Tier3.wireDiagram_C5_orbit6
#print axioms ATG.Tier3.wireDiagram_C5_orbit7
#print axioms ATG.Tier3.wireDiagram_C5_orbit8
#print axioms ATG.Tier3.wireDiagram_satisfies_complete_C5_cone
#print axioms ATG.Tier3.ghz4_violates_C5_orbits_2_to_8
#print axioms ATG.Geometry.arcosh_one_add_mul_lt
#print axioms ATG.Geometry.hypRegularPolygon_chord_lt_side_add_two_log_two
#print axioms ATG.Geometry.exists_finite_hypRegularPolygon_gamma_ge
#print axioms ATG.Geometry.all_k_finite_hyperbolic_separation_at_pow
#print axioms ATG.Geometry.all_k_flat_no_separation_at_pow
#print axioms ATG.Geometry.euc1_croftonWidth_eq_span
#print axioms ATG.Geometry.euc1_dist_calib
#print axioms ATG.Tier3.euc1_two_error_croftonCutEnergy_bound
#print axioms ATG.Tier3.prime_two_error_cayleyHyperdet_ne_zero
#print axioms ATG.Tier3.unquantized_continuous_rank_collapse
#print axioms ATG.Tier3.unquantized_placedTensor_rank_collapse
#print axioms ATG.Tier3.hyperedge_le_three_cut_eq_star
#print axioms ATG.Tier3.pair_cut_odd_cyclic_eq
#print axioms ATG.Tier3.wireDiagram_odd_cyclic_eq
#print axioms ATG.Tier3.wireDiagram_all_odd_cyclic_facets
#print axioms ATG.Tier3.ghz4_violates_all_odd_cyclic_facets
#print axioms ATG.Tier3.ghz_even_violates_odd_cyclic_facet
#print axioms ATG.Geometry.eucD_dist_calib
#print axioms ATG.Geometry.eucD_translate_inv
#print axioms ATG.Geometry.eucD_dilate_homog
#print axioms ATG.Geometry.instCalibratedEuclideanCrofton3
#print axioms ATG.Geometry.eucD_box_croftonWidth
#print axioms ATG.Geometry.euc3_box_croftonWidth
#print axioms ATG.Tier3.eucD_two_error_croftonCutEnergy_bound
#print axioms ATG.Tier3.euc3_two_error_croftonCutEnergy_bound
#print axioms ATG.Tier2.phi_ge_one_of_ne_zero
#print axioms ATG.Tier2.softRank_nonneg
#print axioms ATG.Tier2.spectralSup_nonneg
#print axioms ATG.Tier3.euc2_croftonWidth_le_bounding_rect
#print axioms ATG.Tier3.planarGridBoundary_croftonWidth_le
#print axioms ATG.Tier3.nonempty_planarBoxBoundaryContraction
#print axioms ATG.Tier3.planarGrid_bulk_wire_weight
#print axioms ATG.Tier3.planarGrid_boundary_shell_width
#print axioms ATG.Tier3.planarGrid_contracted_boundary_weight
#print axioms ATG.Tier3.planarGrid_horizontal_bisection_flux_eq
#print axioms ATG.Tier3.ghzK_tprodPow_eq
#print axioms ATG.Tier3.modp_complex_sliceRank_ghzK_tprodPow_ge
#print axioms ATG.Tier3.littleCWK_tprodPow_mul_sliceRank_le
#print axioms ATG.Tier3.littleCW_cube_sliceRank_le
#print axioms ATG.Tier3.unconditional_modp_cwK_pow_not_restrict_ghzK_pow
#print axioms ATG.Tier3.unconditional_modp_cw3_pow_25
#print axioms ATG.Tier3.unconditional_modp_cw3_cube_ge_7
#print axioms ATG.Tier3.unconditional_modp_cw4_pow_253
#print axioms ATG.Tier3.unconditional_modp_cw5_pow_3121
#print axioms ATG.Tier3.mpsRing_tprodPow_not_restrict_ghzK_modp
#print axioms ATG.Tier3.mod2_triangle_single_bit_rigidity_of_conjecture
#print axioms ATG.Tier3.theorem81_implies_mod2_triangle_spectral
#print axioms ATG.Tier3.twoPoint_two_error_spectralSup_bound
#print axioms ATG.Tier3.twoPoint_mod2_spectralSup_bound
#print axioms ATG.Tier3.mod2_triangle_croftonCutEnergy_rigidity
#print axioms ATG.Geometry.cwk_threshold_pow_gt
#print axioms ATG.Geometry.cwk_threshold_prev_pow_lt
#print axioms ATG.Geometry.cwk_pow_ratio_mono
#print axioms ATG.Geometry.cwk_threshold_pow_iff
#print axioms ATG.Geometry.cwk_ideal_hyperbolic_sharp_iff
#print axioms ATG.Tier3.unconditional_modp_cwk_pow_at_idealThreshold
#print axioms ATG.Geometry.contractBond_gl_gauge_invariant
#print axioms ATG.Geometry.contractBond_gl_flattenCut_rank_invariant
#print axioms ATG.Geometry.contractBond_gl_croftonCutEnergy_invariant
#print axioms ATG.Geometry.contractBond_gl_softRank_invariant
#print axioms ATG.Geometry.tree_croftonWidth_eq_steinerWeight
#print axioms ATG.Geometry.tree_croftonDist_eq_pathWeight
#print axioms ATG.Geometry.tree_croftonDist_four_point_hyperbolic
#print axioms ATG.Geometry.tree_quartet_reconstructs_bulk_weight
#print axioms ATG.Geometry.tree_bulk_weights_unique_from_boundary_croftonDist
#print axioms ATG.Geometry.fourLeafQuartetTree_reconstructs_internal
#print axioms ATG.Geometry.hyperbolic_polygon_crofton_curvature_separation
#print axioms ATG.Tier3.hyperbolic_diagram_two_error_stability
#print axioms ATG.nonvacuity_atg_challenge_bundle
EOF
)"
echo "${axioms_out}"

python3 - "${axioms_out}" <<'PY'
import re
import sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, flags=re.S)
dep_lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln]
if len(entries) != 189 or len(dep_lines) != 189:
    print(f"FAIL: Expected 189 audited theorems, got {len(entries)} entries / {len(dep_lines)} lines")
    sys.exit(1)
for thm, body in entries:
    axs = {a.strip() for a in body.split(",") if a.strip()}
    extra = axs - allowed
    if extra:
        print(f"FAIL: Non-standard axioms {extra} in {thm}")
        sys.exit(1)
print(f"PASS: All {len(entries)} audited theorems use only subsets of {sorted(allowed)}.")
PY
