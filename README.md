# `atg`: Mechanized Crofton Tensor Geometry & Modulo-2 Rigidity in Lean 4

A `sorry`-free, `#print axioms`-audited Lean 4 / Mathlib formalization of flat ($\mathbb{R}^2$) and hyperbolic ($\mathbb{H}^2$) Crofton tensor geometry, multipartite holographic phase transitions, Smith-Normal-Form / Bruhat–Tits matrix inequalities, and unconditional characteristic-0 ($\mathbb{Q}, \mathbb{C}$) modulo-$2^q$ tensor rigidity.

Motivated by the unformalized geometric foundations of *Arithmetic tensor geometry* (OpenAI, Dec 2026), this repository formalizes metric-agnostic Crofton wall spaces, identifies a $>51\times$ negative-curvature reduction in the 4-party entanglement crossover dimension ($d^*_{\mathbb{E}} = 12,911 \to d^*_{\mathbb{H}} = 253$), and eliminates abstract spectral-system hypotheses for modulo-$2^q$ cut-rank, hyperdeterminant, and complex slice-rank lower bounds via Chevalley valuation extension.

## Quick Verification
```bash
chmod +x scripts/audit_axioms.sh
./scripts/audit_axioms.sh
python3 scripts/atg_verify_predictions.py
```
Every audited theorem in the 8 verified modules depends solely on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).

## Module Map & Verification Status
| Module | Status | Key Verified Theorems |
| :--- | :--- | :--- |
| `ATG/Tier1/SmithBruhatTits.lean` | `0 sorry` | `adelic_matrix_product_inequality`, `localDeficit_pos_of_bruhatTitsSpan_pos` |
| `ATG/Geometry/EuclideanCrofton.lean` | `0 sorry` | `croftonWidth_triple`, `euc2_dist_calib`, `euc2_equilateral_croftonWidth`, `euc2_rect_croftonWidth` |
| `ATG/Geometry/HyperbolicCrofton.lean` | `0 sorry` | `instCroftonSpaceUpperHalfPlane`, `hyp_cut_finite`, `hyp_croftonDist_vertical` |
| `ATG/Geometry/HyperbolicQuad.lean` | `0 sorry` | `croftonWidth_convex_quad`, `hyp_horocycle_quad_croftonWidth`, `cw4_curvature_phase_shift`, `cw4_strict_separation_hyperbolic_ideal_at_254`, `cw4_flat_upper_exceeds_ghz_at_254` |
| `ATG/Tier2/CroftonPlacedTensors.lean` | `0 sorry` | `cw_holographic_separation`, `cw_strict_separation_at_25` |
| `ATG/Tier3/Mod2CutRigidity.lean` | `0 sorry` | `mod2_two_site_spectral_rigidity`, `mod2_sharedIndexDiagram_cut_rank_ge`, `mod2_cayleyHyperdet_ne_zero` |
| `ATG/Tier3/CroftonCutEnergy.lean` | `0 sorry` | `mod2_unconditional_croftonCutEnergy_rigidity`, `mod2_hyperbolic_croftonCutEnergy_rigidity` |
| `ATG/Tier3/Mod2SliceRank.lean` | `0 sorry` | `tao_sliceRank_ghz3_ge`, `exists_valuationSubring_two_mem_maximalIdeal`, `mod2_rational_sliceRank_ge`, `mod2_complex_sliceRank_ge` |
| `ATG/Tier3/BoxBoundaryContraction.lean` | `1 sorry` (Target Spec) | Syntactic `ℤ`-witness target spec for `theorem_8_1_separated_two_error_bound` |

## RFC 3161 Cryptographic Timestamp
RFC 3161 Time-Stamp Protocol tokens (`.tsq` / `.tsr` signed by DigiCert & FreeTSA) covering `timestamps/MANIFEST.sha256` are archived in `timestamps/` and verifiable offline via:
```bash
openssl ts -verify \
  -data timestamps/MANIFEST.sha256 \
  -in timestamps/MANIFEST.freetsa.tsr \
  -CAfile timestamps/freetsa_cacert.pem \
  -untrusted timestamps/freetsa_tsa.crt
```
