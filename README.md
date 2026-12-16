# `atg`: Mechanized Crofton Tensor Geometry & Modulo-2 Rigidity in Lean 4

> **Scope & Neutrality:** This repository formalizes and stress-tests the general geometric and algebraic tensor foundations omitted from OpenAI’s *Arithmetic tensor geometry* Lean releases (Dec 9–14, 2026). It neither endorses nor verifies the downstream analytic number theory claims (`ERH`, `abc`, `Beal`) in `openai/math`; all claims reported here are standalone, machine-checked theorems on Euclidean/hyperbolic Crofton wall spaces, Strassen-type spectral functionals, and characteristic-$0$ tensor rigidity.

A `sorry`-free, `#print axioms`-audited Lean 4 / Mathlib formalization across 8 verified modules (`[propext, Classical.choice, Quot.sound]`) covering flat ($\mathbb{R}^2$) and hyperbolic ($\mathbb{H}^2$) Crofton tensor geometry, curvature-driven multipartite holographic phase transitions, Smith-Normal-Form / Bruhat–Tits matrix inequalities, and unconditional characteristic-$0$ ($\mathbb{Q}, \mathbb{C}$) modulo-$2^q$ tensor rigidity.

## Quick Verification
```bash
lake exe cache get   # optional on fresh clone to fetch prebuilt Mathlib .oleans
chmod +x scripts/audit_axioms.sh
./scripts/audit_axioms.sh
python3 scripts/atg_verify_predictions.py
```
`scripts/audit_axioms.sh` verifies zero cheat tokens (`skipKernelTC`, `implemented_by`, `extern`, `native_decide`, `admit`, `axiom`, `opaque`), zero proof `sorry`s in all 8 verified modules, a cold package build (`rm -rf .lake/build && lake build`, or `lake clean && lake build` with `--full-clean`), and `#print axioms` across 32 headline theorems (every one depending solely on subsets of `[propext, Classical.choice, Quot.sound]`).

## Unconditional vs. Conditional Verification Split

### 1. Unconditional Theorems (Zero `CroftonSpectralSystem` Hypothesis)
- **Adelic SNF / Bruhat–Tits Matrix Shadow (`ATG/Tier1/SmithBruhatTits.lean`):** `adelic_matrix_product_inequality` and `localDeficit_pos_of_bruhatTitsSpan_pos` using explicit unimodular `SNFCertificate` witnesses over `ℤ`.
- **Calibrated Euclidean & Hyperbolic Crofton Geometry (`ATG/Geometry/EuclideanCrofton.lean`, `ATG/Geometry/HyperbolicCrofton.lean`, `ATG/Geometry/HyperbolicQuad.lean`):**
  - Universal `CroftonSpace` perimeter identities (`croftonWidth_triple`, `croftonWidth_convex_quad`).
  - Flat `ℝ²` calibration (`instCalibratedEuclideanCrofton2`, `euc2_dist_calib`, `euc2_equilateral_croftonWidth`, `euc2_rect_croftonWidth`).
  - General hyperbolic calibration (`instCroftonSpaceUpperHalfPlane`, `hyp_cut_finite`, `hyp_croftonDist_vertical`, and arbitrary-pair `hyp_croftonDist_eq_dist : croftonDist z₁ z₂ = dist z₁ z₂`).
  - Finite-`ℍ` rational-coordinate regular square `hypRegularSquare s hs` (`hypRegularSquare_crossingWalls_empty`, `hypRegularSquare_crofton_geometry`) and flat-space impossibility bounds (`cw4_flat_upper_exceeds_ghz_at_254`, `cw4_flat_upper_exceeds_ghz_at_360`).
- **Anti-Vacuity Spectral System Witness (`ATG/Tier2/CroftonPlacedTensors.lean`):** Guarding `CroftonSpectralSystem.add_dsum` with `0 < croftonWidth (Finset.univ.map emb)` (`Δ(S) > 0`, as required in OpenAI Theorem 1.1 because a single-point `add_dsum` contradicts `mono_restrict` via `[1]` vs. `[1, 1]`), `nonempty_twoPoint_croftonSpectralSystem` constructively inhabits `CroftonSpectralSystem TwoPoint` in the Lean kernel using bipartite matrix rank.
- **Unconditional Modulo-$2^q$ Rigidity (`ATG/Tier3/*.lean`):**
  - Direct finite-cut energy conservation on `ℝ²` and `ℍ` (`mod2_unconditional_croftonCutEnergy_rigidity`, `mod2_hyperbolic_croftonCutEnergy_rigidity`).
  - Cut-rank and Cayley $2\times 2\times 2$ hyperdeterminant SLOCC protection (`mod2_two_site_spectral_rigidity`, `mod2_sharedIndexDiagram_cut_rank_ge`, `mod2_cayleyHyperdet_ne_zero`).
  - Chevalley valuation extension (`exists_valuationSubring_two_mem_maximalIdeal`) + Tao slice-rank rigidity over `ℚ` and `ℂ` (`tao_sliceRank_ghz3_ge`, `mod2_charZero_field_sliceRank_ge`, `mod2_rational_sliceRank_ge`, `mod2_complex_sliceRank_ge`).

### 2. Spectral-System Conditional Consequences (`sys : CroftonSpectralSystem X`, `Δ(S) > 0`)
- **Flat `k = 3` Crossover (`ATG/Tier2/CroftonPlacedTensors.lean`):** `cw_holographic_separation` and `cw_strict_separation_at_25` ($d^* = 25$, curvature-invariant for regular triangles).
- **Hyperbolic `k = 4` Curvature Phase Shift (`ATG/Geometry/HyperbolicQuad.lean`):** `cw4_curvature_phase_shift` shows bulk-diving hyperbolic diagonals reduce the 4-party `littleCW4 d` vs. $D_{\{0,1,2,3\}}(d)$ separation threshold from **$d^*_{\mathbb{E}} = 12,911$** in flat `ℝ²` down to **$d^*_{\mathbb{H}} = 253$** in the ideal $\mathrm{AdS}_3$ limit (`cw4_strict_separation_hyperbolic_ideal_at_254`), and **`hypRegularSquare_600_strict_separation_at_360`** machine-certifies separation on explicit finite rational coordinates (`s = 600`, `L ≈ 12.1007`, `D_diag ≈ 12.7939`, critical `d* = 356`) at `d = 360`.

## Module Map & Verification Status
| Module | Status | Key Verified Theorems |
| :--- | :--- | :--- |
| `ATG/Tier1/SmithBruhatTits.lean` | `0 sorry` | `adelic_matrix_product_inequality`, `localDeficit_pos_of_bruhatTitsSpan_pos` |
| `ATG/Geometry/EuclideanCrofton.lean` | `0 sorry` | `croftonWidth_triple`, `euc2_dist_calib`, `euc2_equilateral_croftonWidth`, `euc2_rect_croftonWidth` |
| `ATG/Geometry/HyperbolicCrofton.lean` | `0 sorry` | `instCroftonSpaceUpperHalfPlane`, `hyp_cut_finite`, `hyp_croftonDist_vertical`, `hyp_croftonDist_eq_dist` |
| `ATG/Geometry/HyperbolicQuad.lean` | `0 sorry` | `croftonWidth_convex_quad`, `hyp_horocycle_quad_croftonWidth`, `cw4_curvature_phase_shift`, `cw4_strict_separation_hyperbolic_ideal_at_254`, `hypRegularSquare_crossingWalls_empty`, `hypRegularSquare_crofton_geometry`, `hypRegularSquare_600_strict_separation_at_360`, `cw4_flat_upper_exceeds_ghz_at_360` |
| `ATG/Tier2/CroftonPlacedTensors.lean` | `0 sorry` | `cw_holographic_separation`, `cw_strict_separation_at_25`, `nonempty_twoPoint_croftonSpectralSystem` |
| `ATG/Tier3/Mod2CutRigidity.lean` | `0 sorry` | `mod2_two_site_spectral_rigidity`, `mod2_sharedIndexDiagram_cut_rank_ge`, `mod2_cayleyHyperdet_ne_zero` |
| `ATG/Tier3/CroftonCutEnergy.lean` | `0 sorry` | `mod2_unconditional_croftonCutEnergy_rigidity`, `mod2_hyperbolic_croftonCutEnergy_rigidity` |
| `ATG/Tier3/Mod2SliceRank.lean` | `0 sorry` | `tao_sliceRank_ghz3_ge`, `exists_valuationSubring_two_mem_maximalIdeal`, `mod2_rational_sliceRank_ge`, `mod2_complex_sliceRank_ge` |
| `ATG/Tier3/BoxBoundaryContraction.lean` | `1 sorry` (Target Spec) | Syntactic `ℤ`-witness target spec for `theorem_8_1_separated_two_error_bound` |

## Classical Foundations & Methodology
- **Classical Sources:** Santaló (1976) and Robertson (1998) for integral/hyperbolic Crofton formulas; Strassen (1988, 1991) and Christandl–Vrana–Zuiddam for asymptotic tensor spectra; Tao (2016) for diagonal slice rank; Cayley (1845) and Dür–Vidal–Cirac (2000) for `2×2×2` hyperdeterminant GHZ/W SLOCC invariants; and Chevalley's valuation extension theorem (`Mathlib.RingTheory.Valuation.ValuationSubring`).
- **Methodology:** Human-steered AI-assisted Lean 4 / Mathlib4 formalization combined with numerical quadrature and alternating-least-squares stress-testing (`scripts/atg_verify_predictions.py`) and zero-trust kernel/axiom auditing (`scripts/audit_axioms.sh`).

## RFC 3161 Cryptographic Timestamp
RFC 3161 Time-Stamp Protocol tokens (`.tsq` / `.tsr` signed by DigiCert & FreeTSA) covering `timestamps/MANIFEST.sha256` are archived in `timestamps/` and verifiable offline via:
```bash
openssl ts -verify \
  -data timestamps/MANIFEST.sha256 \
  -in timestamps/MANIFEST.freetsa.tsr \
  -CAfile timestamps/freetsa_cacert.pem \
  -untrusted timestamps/freetsa_tsa.crt
```
