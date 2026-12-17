# `atg`: Mechanized Crofton Tensor Geometry & Modulo-$p$ Rigidity in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25312794.svg)](https://doi.org/10.5281/zenodo.25312794)

> **Scope & Neutrality:** This repository formalizes and stress-tests the general geometric and algebraic tensor foundations omitted from OpenAI’s *Arithmetic tensor geometry* Lean releases (Dec 9–14, 2026). It neither endorses nor verifies the downstream analytic number theory claims (`ERH`, `abc`, `Beal`) in `openai/math`; all claims reported here are standalone, machine-checked theorems on Euclidean/hyperbolic Crofton wall spaces, Strassen-type spectral functionals, and characteristic-$0$ tensor rigidity.

A `sorry`-free, `leanchecker`- and `#print axioms`-audited Lean 4 / Mathlib formalization across **13 verified modules** (`[propext, Classical.choice, Quot.sound]`) covering calibrated flat ($\mathbb{R}^1, \mathbb{R}^2$) and $\mathrm{SL}(2,\mathbb{R})$-invariant hyperbolic ($\mathbb{H}^2$) Crofton tensor geometry, finite-$\mathbb{H}$ regular $k$-gon curvature phase transitions ($O(k^{-3})$ vs. $O(k^{-1})$ and universal all-$k \ge 4$ separation at $d = k^{k+1}$), the complete 5-party holographic entropy cone $\mathcal{C}_5$ (all 8 symmetry orbits / 372 facets) vs. 4-GHZ sharpness, Smith-Normal-Form / Bruhat–Tits matrix inequalities, universal $\bmod\ p^q$ Chevalley slice-rank rigidity over $\mathbb{C}$, and simultaneous two-error ($L \neq 0$, $p^q G \neq 0$) bounds across arbitrary hypergraph diagrams and prime-$p$ 3-qubit SLOCC invariants.

## Quick Verification
```bash
lake exe cache get   # optional on fresh clone to fetch prebuilt Mathlib .oleans
chmod +x scripts/audit_axioms.sh
./scripts/audit_axioms.sh
python3 scripts/atg_verify_predictions.py
```
`scripts/audit_axioms.sh` verifies zero cheat tokens (`skipKernelTC`, `implemented_by`, `extern`, `native_decide`, `admit`, `axiom`, `opaque`), zero proof `sorry`s in all 13 verified modules, a cold package build (`rm -rf .lake/build && lake build`, or `lake clean && lake build` with `--full-clean`), built-in `lake env leanchecker ATG` kernel verification, and `#print axioms` across **131 headline theorems** (every one depending solely on subsets of `[propext, Classical.choice, Quot.sound]`). Automated verification also runs on every push via [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

## Unconditional vs. Conditional Verification Split

### 1. Unconditional Theorems (Zero `CroftonSpectralSystem` Hypothesis)
- **Adelic SNF / Bruhat–Tits Matrix Shadow (`ATG/Tier1/SmithBruhatTits.lean`):** `adelic_matrix_product_inequality` and `localDeficit_pos_of_bruhatTitsSpan_pos` using explicit unimodular `SNFCertificate` witnesses over `ℤ`.
- **Calibrated Euclidean (`ℝ¹`, `ℝ²`) & $\mathrm{SL}(2,\mathbb{R})$-Invariant Hyperbolic Crofton Geometry (`ATG/Geometry/*.lean`):**
  - Universal `CroftonSpace` perimeter identities (`croftonWidth_triple`, `croftonWidth_convex_quad`, `croftonWidth_convex_polygon`).
  - Submodularity & Anchor Co-MMI (`croftonWidth_submodular_of_nonempty_inter`, `croftonAnchorWidth_submodular`, `croftonAnchorWidth_co_mmi`).
  - Flat `ℝ¹` & `ℝ²` calibration (`instCalibratedEuclideanCrofton1`, `euc1_croftonWidth_eq_span`, `euc1_dist_calib`, `instCalibratedEuclideanCrofton2`, `euc2_dist_calib`, `euc2_equilateral_croftonWidth`, `euc2_rect_croftonWidth`).
  - General hyperbolic calibration & full $\mathrm{SL}(2,\mathbb{R})$ isometry invariance (`instCroftonSpaceUpperHalfPlane`, `hyp_cut_finite`, `hyp_croftonDist_vertical`, `hyp_croftonDist_eq_dist : croftonDist z₁ z₂ = dist z₁ z₂`, `hyp_croftonWidth_shift`, `hyp_croftonWidth_scale`, `hyp_croftonWidth_inv`, `hyp_croftonWidth_sl2`, `hyp_croftonWidth_moebius`, `hyp_horocycle_polygon_nonConvexWalls_empty`, `hyp_horocycle_polygon_croftonWidth`).
  - Finite-`ℍ` rational-coordinate regular square `hypRegularSquare s hs` (`hypRegularSquare_crossingWalls_empty`, `hypRegularSquare_crofton_geometry`), finite-`ℍ` Poincaré circle/regular $k$-gons `hypCirclePt` / `hypRegularPolygon` (`hypCircle_sorted_nonConvexWalls_empty`, `hypRegularPolygon_nonConvexWalls_empty`, `hypCirclePt_croftonDist`, `hypRegularPolygon_croftonWidth`, `hypRegularPolygon_erase_croftonWidth`), $k$-gon Steiner scaling & chord bounds (`arcosh_one_add_mul_lt`, `hypRegularPolygon_chord_lt_side_add_two_log_two`, `exists_finite_hypRegularPolygon_gamma_ge`, `flat_vs_hyp_kgon_steiner_ratio`, `γ_hyp_ideal_sub_one_eq`, `γ_flat_sub_one_le`, `cw5_hyperbolic_ideal_at_3121`, `cw5_hyperbolic_ideal_no_sep_at_3120`, `cw5_flat_no_separation_at_5000`, `all_k_flat_no_separation_at_pow`), and sharp flat/hyperbolic arithmetic crossover bounds (`cw4_no_separation_hyperbolic_ideal_le_252`, `cw4_flat_upper_exceeds_ghz_at_254`, `cw4_flat_upper_exceeds_ghz_at_360`, `cw4_flat_upper_exceeds_ghz_at_12910`, `cw4_flat_strict_separation_at_12911`).
- **Anti-Vacuity Spectral System Witness & Bipartite-Cut Impossibility (`ATG/Tier2/CroftonPlacedTensors.lean`, `ATG/Geometry/HyperbolicQuad.lean`):**
  - Guarding `CroftonSpectralSystem.add_dsum` with `0 < croftonWidth (Finset.univ.map emb)` (`Δ(S) > 0`, as required in OpenAI Theorem 1.1 because a single-point `add_dsum` contradicts `mono_restrict` via `[1]` vs. `[1, 1]`), `nonempty_twoPoint_croftonSpectralSystem` constructively inhabits `CroftonSpectralSystem TwoPoint` in the Lean kernel using bipartite matrix rank.
  - Conversely, `no_cutRank_only_croftonSpectralSystem_fin3` proves no bipartite-cut-rank functional can satisfy `CroftonSpectralSystem` on `Fin 3`, and `cw4_cut_rank_one_three` (`rank = d`) + `cw4_cut_rank_two_two` (`rank = 2(d - 1) ≥ d`) prove `littleCW4 d` strictly dominates or matches every bipartite cut of $D_{\{0,1,2,3\}}(d)$ (`sharedIndex_fin4_cut_rank_eq`).
- **Complete 5-Party Holographic Entropy Cone `𝒞₅` & Cut-Energy Algebra (`ATG/Tier3/CroftonCutEnergy.lean`, `ATG/Tier3/HolographicEntropyCone.lean`):**
  - `crossesCut_compl`, `cutDim_compl`, `diagramCutEntropy_compl`: cut-complement invariance `S_cut(S \ A) = S_cut(A)`.
  - `sharedIndexDiagram_cutEntropy_sa` (Orbit 1, unconditional across all arities) and `wireDiagram_C5_orbit1_sa` .. `wireDiagram_C5_orbit8`, bundled in **`wireDiagram_satisfies_complete_C5_cone`**: every `≤ 3`-site `SharedIndexDiagram S` satisfies all 8 facet symmetry orbits of `𝒞₅` (covering all 372 facets under `S₆` permutation + `diagramCutEntropy_compl`), whereas **`ghz4_violates_C5_orbits_2_to_8`** proves `|e| = 4` (`4`-GHZ) strictly violates every non-subadditivity orbit (`Orbits 2–8`). Also re-exports `wireDiagram_cutDim_mmi`, `ghz4_violates_mmi`, `wireDiagram_cutDim_five_party_cyclic`, `ghz4_nonadj_violates_five_party_cyclic`, `ghz6_violates_five_party_cyclic`.
  - `flattenCut_tprod_rank`, `croftonCutEnergy_tprod` (for `T₁ ≠ 0`, `T₂ ≠ 0`), `flattenCut_dsum_rank`, `croftonCutEnergy_dsum_le_sum_max`, `croftonCutEnergy_dsum_le`, `croftonCutEnergy_dsum_self`, and direct finite-cut conservation (`mod2_unconditional_croftonCutEnergy_rigidity`, `mod2_hyperbolic_croftonCutEnergy_rigidity`).
- **Unconditional Modulo-$p^q$ Chevalley, Two-Error Rigidity, & Precision Tightness (`ATG/Tier3/*.lean`):**
  - Cut-rank and simultaneous prime-$p$ two-error Cayley $2\times 2\times 2$ hyperdeterminant SLOCC protection (`mod2_two_site_spectral_rigidity`, `mod2_sharedIndexDiagram_cut_rank_ge`, `mod2_cayleyHyperdet_ne_zero`, `mod2_two_error_cayleyHyperdet_ne_zero`, and `prime_two_error_cayleyHyperdet_ne_zero` for arbitrary prime `p`, `3*b < q`, and `tensorNorm dec.L < (1/64) * p^(-(4*b))`).
  - Mod-$2^q$ `Fin 3` Chevalley + Tao slice-rank rigidity (`tao_sliceRank_ghz3_ge`, `exists_valuationSubring_two_mem_maximalIdeal`, `mod2_charZero_field_sliceRank_ge`, `mod2_rational_sliceRank_ge`, `mod2_complex_sliceRank_ge`).
  - Universal prime-$p$ $k$-party Chevalley slice-rank rigidity (`ATG/Tier3/ChevalleySliceRank.lean`: `exists_valuationSubring_prime_mem_maximalIdeal`, `chevalley_sliceRank_reduction`, `tao_sliceRank_ghzK_ge`, `mod_prime_charZero_field_sliceRank_ge`, `modp_complex_sliceRank_ghzK_ge`, `mod_prime_cw4_not_restrict_ghz4` for $d \ge 5$).
  - Simultaneous two-error (`L ≠ 0`, `p^q G ≠ 0`) matrix and diagram bounds (`ATG/Tier3/TwoErrorMatrix.lean`, `ATG/Tier3/TwoErrorDiagram.lean`: `prime_matrix_two_error_rank_lower_bound`, `prime_two_error_matrix_rank_lower_bound`, `two_error_matrix_rank_lower_bound`, `diagram_cut_two_error_rank_lower_bound`, `unconditional_two_error_croftonCutEnergy_bound`, `hyperbolic_two_error_croftonCutEnergy_bound`, `euc1_two_error_croftonCutEnergy_bound`), plus tightness (`unquantized_continuous_rank_collapse`, `unquantized_placedTensor_rank_collapse`: without bounded precision `b`, `I₂` collapses to rank `1` under `p^q G_int` and arbitrarily small `‖L‖_F < ε`).

### 2. Spectral-System Conditional Consequences (`sys : CroftonSpectralSystem X`, `Δ(S) > 0`)
- **Flat `k = 3` Crossover (`ATG/Tier2/CroftonPlacedTensors.lean`):** `cw_holographic_separation` and `cw_strict_separation_at_25` ($d^* = 25$, curvature-invariant for regular triangles).
- **Hyperbolic `k = 4` Curvature Phase Shift (`ATG/Geometry/HyperbolicQuad.lean`):** `cw4_curvature_phase_shift` shows bulk-diving hyperbolic diagonals reduce the 4-party `littleCW4 d` vs. $D_{\{0,1,2,3\}}(d)$ separation threshold from **$d^*_{\mathbb{E}} = 12,911$** (`cw4_flat_square_strict_separation_of_12911_le`) in flat `ℝ²` down to **$d^*_{\mathbb{H}} = 253$** in the ideal $\mathrm{AdS}_3$ limit (`cw4_strict_separation_hyperbolic_ideal_at_253`), and **`hypRegularSquare_600_strict_separation_at_360`** machine-certifies separation on explicit finite rational coordinates (`s = 600`, `L ≈ 12.1007`, `D_diag ≈ 12.7939`, critical `d* = 356`) at `d = 360`.
- **Universal All-`k ≥ 4` Finite-`ℍ` Separation & Pentagon Witness (`ATG/Geometry/HyperbolicPolygon.lean`):** `cwk_softRank_le` bounds `softRank sys emb (littleCWK k d) ≤ Δ_sub · log₂(d - 1) + Δ_k · log₂ k`, driving the flat $O(k^{-3})$ vs. hyperbolic $O(k^{-1})$ Steiner excess separation: **`all_k_finite_hyperbolic_separation_at_pow`** proves strict finite-`ℍ` separation at closed-form `d = k^(k + 1)` and radius `hypSepRadius k` for **all `k ≥ 4`**, directly contrasting with `all_k_flat_no_separation_at_pow` in flat `ℝ²` (together with ideal pentagon threshold $d^*_{\mathbb{H}}(5) = 3,121$ in `cw5_hyperbolic_ideal_at_3121` and finite pentagon witness `hypRegularPentagon_strict_separation_at_5000`).

## Module Map & Verification Status
| Module | Status | Key Verified Theorems |
| :--- | :--- | :--- |
| `ATG/Tier1/SmithBruhatTits.lean` | `0 sorry` | `adelic_matrix_product_inequality`, `localDeficit_pos_of_bruhatTitsSpan_pos` |
| `ATG/Geometry/EuclideanCrofton.lean` | `0 sorry` | `croftonWidth_triple`, `euc1_croftonWidth_eq_span`, `euc1_dist_calib`, `euc2_dist_calib`, `euc2_equilateral_croftonWidth`, `euc2_rect_croftonWidth` |
| `ATG/Geometry/HyperbolicCrofton.lean` | `0 sorry` | `instCroftonSpaceUpperHalfPlane`, `hyp_cut_finite`, `hyp_croftonDist_eq_dist`, `hyp_croftonWidth_sl2`, `hyp_croftonWidth_moebius` |
| `ATG/Geometry/HyperbolicQuad.lean` | `0 sorry` | `croftonWidth_convex_quad`, `cw4_cut_rank_one_three`, `cw4_cut_rank_two_two`, `cw4_strict_separation_hyperbolic_ideal_at_253`, `cw4_flat_strict_separation_at_12911`, `hypRegularSquare_600_strict_separation_at_360` |
| `ATG/Geometry/HyperbolicPolygon.lean` | `0 sorry` | `croftonWidth_convex_polygon`, `arcosh_one_add_mul_lt`, `exists_finite_hypRegularPolygon_gamma_ge`, `all_k_finite_hyperbolic_separation_at_pow`, `all_k_flat_no_separation_at_pow`, `cw5_hyperbolic_ideal_at_3121`, `hypRegularPentagon_strict_separation_at_5000` |
| `ATG/Tier2/CroftonPlacedTensors.lean` | `0 sorry` | `cw_holographic_separation`, `cw_strict_separation_at_25`, `nonempty_twoPoint_croftonSpectralSystem`, `no_cutRank_only_croftonSpectralSystem_fin3` |
| `ATG/Tier3/Mod2CutRigidity.lean` | `0 sorry` | `mod2_two_site_spectral_rigidity`, `mod2_sharedIndexDiagram_cut_rank_ge`, `mod2_cayleyHyperdet_ne_zero`, `mod2_two_error_cayleyHyperdet_ne_zero`, `prime_two_error_cayleyHyperdet_ne_zero` |
| `ATG/Tier3/CroftonCutEnergy.lean` | `0 sorry` | `mod2_unconditional_croftonCutEnergy_rigidity`, `croftonAnchorWidth_co_mmi`, `wireDiagram_cutDim_mmi`, `wireDiagram_cutDim_five_party_cyclic`, `croftonCutEnergy_tprod`, `croftonCutEnergy_dsum_self` |
| `ATG/Tier3/HolographicEntropyCone.lean` | `0 sorry` | `cutDim_compl`, `diagramCutEntropy_compl`, `sharedIndexDiagram_cutEntropy_sa`, `wireDiagram_C5_orbit1_sa`..`wireDiagram_C5_orbit8`, `wireDiagram_satisfies_complete_C5_cone`, `ghz4_violates_C5_orbits_2_to_8` |
| `ATG/Tier3/Mod2SliceRank.lean` | `0 sorry` | `tao_sliceRank_ghz3_ge`, `exists_valuationSubring_two_mem_maximalIdeal`, `mod2_rational_sliceRank_ge`, `mod2_complex_sliceRank_ge` |
| `ATG/Tier3/ChevalleySliceRank.lean` | `0 sorry` | `exists_valuationSubring_prime_mem_maximalIdeal`, `chevalley_sliceRank_reduction`, `tao_sliceRank_ghzK_ge`, `mod_prime_charZero_field_sliceRank_ge`, `modp_complex_sliceRank_ghzK_ge`, `mod_prime_cw4_not_restrict_ghz4` |
| `ATG/Tier3/TwoErrorMatrix.lean` | `0 sorry` | `prime_matrix_two_error_rank_lower_bound`, `prime_two_error_matrix_rank_lower_bound`, `two_error_matrix_rank_lower_bound`, `unquantized_continuous_rank_collapse`, `unquantized_placedTensor_rank_collapse` |
| `ATG/Tier3/TwoErrorDiagram.lean` | `0 sorry` | `diagram_cut_two_error_rank_lower_bound`, `unconditional_two_error_croftonCutEnergy_bound`, `hyperbolic_two_error_croftonCutEnergy_bound`, `euc1_two_error_croftonCutEnergy_bound` |
| `ATG/Tier3/BoxBoundaryContraction.lean` | `1 sorry` (Target Spec) | Syntactic `ℤ`-witness target spec for `theorem_8_1_separated_two_error_bound` |

## Citation & Archival Metadata
- **Zenodo DOI:** [10.5281/zenodo.25312794](https://doi.org/10.5281/zenodo.25312794)
- **Citation & Zenodo Metadata:** See [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json) (Apache-2.0).
- **Software Heritage:** Archival save request queued for `https://github.com/smithian/atg/` (`id: 2771091`).

## Classical Foundations & Methodology
- **Classical Sources:** Santaló (1976) and Robertson (1998) for integral/hyperbolic Crofton formulas; Strassen (1988, 1991) and Christandl–Vrana–Zuiddam for asymptotic tensor spectra; Bao et al. (2015) for the holographic entropy cone / MMI; Tao (2016) for diagonal slice rank; Cayley (1845) and Dür–Vidal–Cirac (2000) for `2×2×2` hyperdeterminant GHZ/W SLOCC invariants; and Chevalley's valuation extension theorem (`Mathlib.RingTheory.Valuation.ValuationSubring`).
- **Methodology:** Human-steered AI-assisted Lean 4 / Mathlib4 formalization combined with numerical quadrature and alternating-least-squares stress-testing (`scripts/atg_verify_predictions.py`) and zero-trust kernel auditing (`scripts/audit_axioms.sh`).

## RFC 3161 Cryptographic Timestamp
RFC 3161 Time-Stamp Protocol tokens (`.tsq` / `.tsr` signed by DigiCert & FreeTSA) covering `timestamps/MANIFEST.sha256` are archived in `timestamps/` and verifiable offline via:
```bash
openssl ts -verify \
  -data timestamps/MANIFEST.sha256 \
  -in timestamps/MANIFEST.freetsa.tsr \
  -CAfile timestamps/freetsa_cacert.pem \
  -untrusted timestamps/freetsa_tsa.crt
```
