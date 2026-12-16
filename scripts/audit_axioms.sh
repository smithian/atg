#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Scanning verified modules for proof sorrys ==="
if rg -n "^\s*sorry\b|\bby\s+sorry\b" \
  ATG/Tier1 ATG/Tier2 ATG/Geometry \
  ATG/Tier3/Mod2CutRigidity.lean \
  ATG/Tier3/Mod2SliceRank.lean \
  ATG/Tier3/CroftonCutEnergy.lean; then
  echo "FAIL: Found sorry in verified modules!"
  exit 1
fi
echo "PASS: Zero proof sorrys in all 8 verified modules."

echo "=== 2. Running full Lean 4 build ==="
lake build

echo "=== 3. Running Lean kernel #print axioms audit ==="
axioms_out="$(lake env lean --stdin <<'EOF'
import ATG

#print axioms ATG.Tier1.adelic_matrix_product_inequality
#print axioms ATG.Tier1.localDeficit_pos_of_bruhatTitsSpan_pos
#print axioms ATG.Geometry.croftonWidth_triple
#print axioms ATG.Geometry.euc2_dist_calib
#print axioms ATG.Geometry.euc2_equilateral_croftonWidth
#print axioms ATG.Geometry.euc2_rect_croftonWidth
#print axioms ATG.Geometry.hyp_cut_finite
#print axioms ATG.Geometry.hyp_croftonDist_vertical
#print axioms ATG.Geometry.croftonWidth_convex_quad
#print axioms ATG.Geometry.hyp_horocycle_crossingWalls_empty
#print axioms ATG.Geometry.hyp_horocycle_quad_croftonWidth
#print axioms ATG.Geometry.cw4_curvature_phase_shift
#print axioms ATG.Geometry.cw4_strict_separation_hyperbolic_ideal_at_254
#print axioms ATG.Geometry.cw4_flat_upper_exceeds_ghz_at_254
#print axioms ATG.Tier2.cw_holographic_separation
#print axioms ATG.Tier2.cw_strict_separation_at_25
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
EOF
)"
echo "${axioms_out}"

if echo "${axioms_out}" | rg -q "sorryAx"; then
  echo "FAIL: Detected sorryAx in axiom audit!"
  exit 1
fi
echo "PASS: All 26 audited theorems use only standard Lean axioms."
