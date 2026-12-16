#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Scanning ATG/ and ATG.lean for cheat tokens ==="
if rg -n "\bskipKernelTC\b|\bimplemented_by\b|\bextern\b|\bnative_decide\b|\badmit\b|\baxiom\b|\bopaque\b" \
  ATG ATG.lean; then
  echo "FAIL: Found forbidden cheat token!"
  exit 1
fi
echo "PASS: Zero cheat tokens in ATG/ and ATG.lean."

echo "=== 2. Scanning 8 verified modules for proof sorrys ==="
if rg -n "^\s*sorry\b|\bby\s+sorry\b" \
  ATG/Tier1 ATG/Tier2 ATG/Geometry \
  ATG/Tier3/Mod2CutRigidity.lean \
  ATG/Tier3/Mod2SliceRank.lean \
  ATG/Tier3/CroftonCutEnergy.lean; then
  echo "FAIL: Found sorry in verified modules!"
  exit 1
fi
echo "PASS: Zero proof sorrys in all 8 verified modules."

if [[ "${1:-}" == "--full-clean" ]]; then
  echo "=== 3. Running full clean Lean 4 build (lake clean && lake build) ==="
  lake clean
else
  echo "=== 3. Running cold ATG package build (rm -rf .lake/build && lake build) ==="
  rm -rf .lake/build
fi
lake build

echo "=== 4. Running Lean kernel #print axioms audit ==="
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
EOF
)"
echo "${axioms_out}"

python3 - "${axioms_out}" <<'PY'
import sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln]
if len(lines) != 32:
    print(f"FAIL: Expected 32 audited theorems, got {len(lines)}")
    sys.exit(1)
for ln in lines:
    _, rhs = ln.split("depends on axioms:", 1)
    rhs = rhs.strip()
    if rhs.startswith("[") and rhs.endswith("]"):
        axs = {a.strip() for a in rhs[1:-1].split(",") if a.strip()}
    elif rhs == "[]":
        axs = set()
    else:
        print(f"FAIL: Unexpected axiom line format: {ln}")
        sys.exit(1)
    extra = axs - allowed
    if extra:
        print(f"FAIL: Non-standard axioms {extra} in: {ln}")
        sys.exit(1)
print(f"PASS: All {len(lines)} audited theorems use only subsets of {sorted(allowed)}.")
PY
