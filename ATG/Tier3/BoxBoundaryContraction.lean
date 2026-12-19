module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded
public import ATG.Tier2.CroftonPlacedTensors

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory ATG.Tier2

namespace ATG.Tier3

/-!
## 1. Euclidean Space `ℝ^D` as a Crofton Space
In any finite dimension `D ≥ 1`, `EuclideanSpace ℝ (Fin D)` carries an `E(D)`-invariant measure
on oriented affine hyperplanes `{x | ⟪u, x⟫ ≤ t}` (`‖u‖ = 1, t ∈ ℝ`), normalized by the sphere
constant `c_D` so that `croftonDist x y = dist x y` for every segment.
-/

abbrev Euc (D : ℕ) := EuclideanSpace ℝ (Fin D)

/-- Canonical `E(D)`-invariant Crofton hyperplane structure on `ℝ^D` (`D ≥ 1`), calibrated so that:
1. For two points `{x, y}`, `croftonDist x y = dist x y`.
2. For `D = 2`, `croftonWidth I` is half the Euclidean perimeter of `convexHull ℝ I`.
3. For an axis-aligned box `∏ᵢ [0, aᵢ]`, `croftonWidth` equals `∑ᵢ aᵢ`. -/
class CalibratedEuclideanCrofton (D : ℕ) extends CroftonSpace (Euc D) where
  dist_calib : ∀ x y : Euc D, croftonDist x y = dist x y
  translate_inv : ∀ (v : Euc D) (I : Finset (Euc D)),
    croftonWidth (I.image (· + v)) = croftonWidth I
  dilate_homog : ∀ (c : ℝ), 0 ≤ c → ∀ (I : Finset (Euc D)),
    croftonWidth (I.image (c • ·)) = c * croftonWidth I

/-!
## 2. Multi-Hyperedge Shared-Index Targets `Y = ⨂_ν D_{I_ν}(d_ν)`
-/

/-- A hyperedge specification `(I, d)` demanding a shared index of alphabet size `d ≥ 1`
synchronized across nonempty site subset `I ⊆ S`. -/
structure Hyperedge (S : Type) where
  sites : Finset S
  hne   : sites.Nonempty
  dim   : ℕ
  hdim  : 0 < dim

/-- A finite list of independent shared indices on `S`. -/
abbrev SharedIndexDiagram (S : Type) := List (Hyperedge S)

namespace SharedIndexDiagram

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Resulting sitewise bond dimension `∏_{e : x ∈ e.sites} e.dim`. -/
def bondProfile : SharedIndexDiagram S → BondProfile S
  | []      => fun _ => 1
  | e :: es => fun x => (if x ∈ e.sites then e.dim else 1) * bondProfile es x

/-- Total entry count `D_Y = ∏_{x ∈ S} (bondProfile Y x)` (counting all entries, including zeros). -/
def entryCount (diag : SharedIndexDiagram S) : ℕ :=
  ∏ x : S, bondProfile diag x

/-- Realization of `diag` as a complex `PlacedTensor` via iterated sitewise tensor product `⊗ₚ`. -/
def eval : (diag : SharedIndexDiagram S) → PlacedTensor ℂ S (bondProfile diag)
  | []      => fun _ => 1
  | e :: es => PlacedTensor.tprod (PlacedTensor.sharedIndex e.sites e.dim) (eval es)

/-- Total geometric hull wire cost `w(Y) = ∑_ν Δ(I_ν) log₂ d_ν`. -/
def totalWeight {D : ℕ} [CalibratedEuclideanCrofton D]
    (emb : S ↪ Euc D) (diag : SharedIndexDiagram S) : ℝ :=
  (diag.map fun e => croftonWidth (e.sites.map emb) * Real.logb 2 (e.dim : ℝ)).sum

end SharedIndexDiagram

/-!
## 3. Exact Two-Error Arithmetic Decomposition `Y = Z + G + L`
By witnessing `Z_int` and `G_int` directly over `ℤ`, it is syntactically impossible for `Z` to
smuggle extra fractional bits beyond `2^{-b}` or for `G` to violate `2^q ℤ` divisibility.
-/

/-- Squared Euclidean (Frobenius) norm `‖T‖_F² = ∑_idx ‖T idx‖²` of a complex placed tensor. -/
def tensorNormSq {S : Type} [Fintype S] [DecidableEq S] {n : BondProfile S}
    (T : PlacedTensor ℂ S n) : ℝ :=
  ∑ idx : ((x : S) → Fin (n x)), ‖T idx‖ ^ 2

def tensorNorm {S : Type} [Fintype S] [DecidableEq S] {n : BondProfile S}
    (T : PlacedTensor ℂ S n) : ℝ :=
  Real.sqrt (tensorNormSq T)

/-- Certified decomposition `Y = Z + G + L` where:
- `Z = 2^{-b} • Z_int` has at most `b` binary fractional bits (`Z ∈ 2^{-b} ℤ`),
- `G = 2^q • G_int` is entrywise divisible by `2^q` (`G ∈ 2^q ℤ`, arbitrary norm!),
- `L = Y - Z - G` is the residual archimedean norm error. -/
structure TwoErrorDecomp {S : Type} [Fintype S] [DecidableEq S]
    {n : BondProfile S} (Y : PlacedTensor ℂ S n) (b q : ℕ) where
  hq_pos : 0 < q
  Z_int  : PlacedTensor ℤ S n
  G_int  : PlacedTensor ℤ S n

namespace TwoErrorDecomp

variable {S : Type} [Fintype S] [DecidableEq S] {n : BondProfile S}
  {Y : PlacedTensor ℂ S n} {b q : ℕ}

/-- The dyadic approximation tensor `Z ∈ 2^{-b} ℤ`. -/
def Z (dec : TwoErrorDecomp Y b q) : PlacedTensor ℂ S n :=
  fun idx => ((2 : ℂ) ^ (-(b : ℤ))) * (dec.Z_int idx : ℂ)

/-- The modular wraparound tensor `G ∈ 2^q ℤ` (may have arbitrarily huge Euclidean norm). -/
def G (dec : TwoErrorDecomp Y b q) : PlacedTensor ℂ S n :=
  fun idx => ((2 : ℂ) ^ (q : ℕ)) * (dec.G_int idx : ℂ)

/-- The archimedean residual `L = Y - Z - G` (automatically in `2^{-b} ℤ` when `Y` is integral). -/
def L (dec : TwoErrorDecomp Y b q) : PlacedTensor ℂ S n :=
  fun idx => Y idx - dec.Z idx - dec.G idx

/-- Relative Euclidean norm error `ε_norm = ‖L‖_F / ‖Y‖_F`. -/
def relNormError (dec : TwoErrorDecomp Y b q) : ℝ :=
  tensorNorm dec.L / tensorNorm Y

/-- Dyadic-to-2-adic leakage ratio `β = b / (b + q) ∈ [0, 1)`. Notice `b = 0 → β = 0`! -/
def modularLeakage (_ : TwoErrorDecomp Y b q) : ℝ :=
  (b : ℝ) / ((b : ℝ) + (q : ℝ))

end TwoErrorDecomp

/-!
## 4. Lattice-Box Tiling & Bulk-to-Boundary Contraction (The Holographic RG Operator)
To prove Theorem 8.1, Part II arranges copies of `(S, T)` across a `D`-dimensional lattice box
`B_N = (Fin N)^D` shifted by `z • Λ`, and contracts interior overlapping/paired legs out to the
boundary shell `∂B_N = {z ∈ B_N | ∃ i, z i = 0 ∨ z i = N - 1}`.
-/

/-- The discrete lattice box `B_N = {0, ..., N-1}^D`. -/
abbrev LatticeBox (D N : ℕ) := Fin D → Fin N

/-- Predicate identifying the outer boundary shell `∂B_N` of the `N^D` lattice box. -/
def isBoundaryTile {D N : ℕ} (z : LatticeBox D N) : Prop :=
  ∃ i : Fin D, (z i : ℕ) = 0 ∨ (z i : ℕ) + 1 = N

/-- Euclidean lattice shift vector `(z_0, ..., z_{D-1}) * spacing` in `ℝ^D`. -/
def latticeShift {D N : ℕ} (spacing : ℝ) (z : LatticeBox D N) : Euc D :=
  WithLp.toLp 2 (fun i => spacing * ((z i : ℕ) : ℝ))

/-- Abstract specification of Part II's **Lattice-Box Boundary Contraction Scheme**:
Given `N^D` translated copies of a placed site set `S` connected along lattice neighbors,
contracting all interior bulk indices produces a tensor supported strictly on sites adjacent to
`∂B_N` whose Crofton spectral value is bounded by `N^D · P(Z) + O(N^{D-1})` surface overhead,
while preserving `N^D · w(Y)` interior wire flux modulo `(2^q, ‖L‖_F)`. -/
structure BoxBoundaryContraction {D : ℕ} [CalibratedEuclideanCrofton D]
    {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ Euc D) (N : ℕ) where
  hN : 2 ≤ N
  /-- Boundary site set remaining after all interior tile-to-tile contractions. -/
  BoundarySite : Type
  instFinB     : Fintype BoundarySite
  instDecB     : DecidableEq BoundarySite
  embBoundary  : BoundarySite ↪ Euc D
  /-- Surface-to-volume scaling law: the Crofton width of the contracted boundary shell
  grows linearly with box side `N` (`≤ C · N · Δ(S)`), whereas tile count grows as `N^D` (for `D ≥ 2`). -/
  boundary_width_bound :
    croftonWidth (Finset.univ.map embBoundary) ≤
      (D : ℝ) * (N : ℝ) * Metric.diam (Set.range emb) + croftonWidth (Finset.univ.map emb)
  /-- Contraction operator mapping an `N^D`-tile assignment of tensors on `S` to a boundary tensor,
  realizable by sitewise local linear contractions (so monotone under `CroftonSpectralSystem`). -/
  contractMap : ∀ {n : BondProfile S},
    PlacedTensor ℂ S n → Σ (m : BondProfile BoundarySite), PlacedTensor ℂ BoundarySite m
  /-- Subadditivity of spectral cost across the `N^D` contracted tiles. -/
  spectral_subadditive : ∀ {n : BondProfile S} (T : PlacedTensor ℂ S n),
    spectralSup embBoundary (contractMap T).2 ≤ (N ^ D : ℝ) * spectralSup emb T

attribute [instance] BoxBoundaryContraction.instFinB BoxBoundaryContraction.instDecB

/-!
## 5. Theorem 8.1: Non-Asymptotic Two-Error Stability & Exact Mod-2 Rigidity in `ℝ^D`
Note: `Theorem81SeparatedTwoErrorConjecture` records the open Part II lattice-box boundary
contraction / Strassen-spectrum statement in `ℝ^D` explicitly as a `Prop` target
(`CroftonSpectralSystem` intentionally omits cross-embedding spatial gluing laws). Its resolved
`croftonCutEnergy` counterpart across all `ℝ^D` appears in `ATG/Tier3/TwoErrorDiagram.lean`,
and the resolved 2-site `spectralSup` bound appears in `ATG/Tier3/TwoErrorMatrix.lean`.
-/

def normPenalty (relErr : ℝ) : ℝ :=
  Real.logb 2 (1 + 3 * relErr)

/-- **Theorem 8.1 Target Specification (Separated Non-Asymptotic Two-Error Bound in `ℝ^D`):**
Open multi-crossing `spectralSup` conjecture recorded as an explicit `Prop`. -/
def Theorem81SeparatedTwoErrorConjecture : Prop :=
  ∀ {D : ℕ}, 0 < D → [CalibratedEuclideanCrofton.{0} D] →
    Nonempty (CroftonSpectralSystem.{0, 0} (Euc D)) →
    ∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ Euc D)
      (diag : SharedIndexDiagram S) {b q : ℕ}
      (dec : TwoErrorDecomp (SharedIndexDiagram.eval diag) b q),
      let wY   := SharedIndexDiagram.totalWeight emb diag
      let diam := Metric.diam (Set.range emb)
      let ΔS   := croftonWidth (Finset.univ.map emb)
      let DY   := (SharedIndexDiagram.entryCount diag : ℝ)
      let α    := normPenalty dec.relNormError
      let β    := dec.modularLeakage
      -- Part A: Separated two-error stability inequality (Equation 1.1 / Theorem 8.1 general case)
      (α + β < 1 →
        (1 - α - β) * wY - spectralSup emb dec.Z ≤
          (α + β) * diam * Real.logb 2 DY + ΔS * Real.logb 2 3) ∧
      -- Part B: Pure dyadic/modular error (`L = 0`, no norm error, `b < q` or general `β < 1`)
      (dec.L = 0 → β < 1 →
        (1 - β) * wY - spectralSup emb dec.Z ≤
          β * diam * Real.logb 2 DY) ∧
      -- Part C: Exact non-asymptotic mod-2 lower bound (`b = 0`, `L = 0`, `Y ≡ Z (mod 2^q)`)
      (b = 0 → dec.L = 0 →
        wY ≤ spectralSup emb dec.Z)

/-!
## 6. Spectral Mod-2 Triangle Statement & Conditional Reduction
-/

/-- Standalone `spectralSup` equilateral-triangle mod-2 rigidity target statement (`Prop`);
see `ATG/Tier3/TwoErrorDiagram.lean` (`mod2_triangle_croftonCutEnergy_rigidity`) for the
unconditional `croftonCutEnergy` theorem with zero extra hypotheses. -/
def Mod2TriangleSpectralConjecture : Prop :=
  ∀ (_inst : CalibratedEuclideanCrofton.{0} 2),
    Nonempty (CroftonSpectralSystem.{0, 0} (Euc 2)) →
    ∀ (emb : Fin 3 ↪ Euc 2),
      (dist (emb 0) (emb 1) = 1 ∧ dist (emb 1) (emb 2) = 1 ∧ dist (emb 0) (emb 2) = 1) →
      croftonWidth (Finset.univ.map emb) = (3 / 2 : ℝ) →
      ∀ (Z_int G_int : PlacedTensor ℤ (Fin 3)
        (SharedIndexDiagram.bondProfile [⟨Finset.univ, Finset.univ_nonempty, 2, by decide⟩])),
        (∀ idx, (SharedIndexDiagram.eval [⟨Finset.univ, Finset.univ_nonempty, 2, by decide⟩]) idx
                  = (Z_int idx : ℂ) + (2 : ℂ) * (G_int idx : ℂ)) →
        (3 / 2 : ℝ) ≤ spectralSup emb (fun idx => (Z_int idx : ℂ))

/-- Conditional reduction from `Theorem81SeparatedTwoErrorConjecture` to
`Mod2TriangleSpectralConjecture`. -/
theorem mod2_triangle_single_bit_rigidity_of_conjecture
    (h81 : Theorem81SeparatedTwoErrorConjecture)
    (_inst : CalibratedEuclideanCrofton.{0} 2)
    (hSys : Nonempty (CroftonSpectralSystem.{0, 0} (Euc 2)))
    (emb : Fin 3 ↪ Euc 2)
    (_hequil : dist (emb 0) (emb 1) = 1 ∧ dist (emb 1) (emb 2) = 1 ∧ dist (emb 0) (emb 2) = 1)
    (harea  : @croftonWidth (Euc 2) _inst.toCroftonSpace (Finset.univ.map emb) = (3 / 2 : ℝ))
    (Z_int G_int : PlacedTensor ℤ (Fin 3)
      (SharedIndexDiagram.bondProfile [⟨Finset.univ, Finset.univ_nonempty, 2, by decide⟩]))
    (hmod2 : ∀ idx, (SharedIndexDiagram.eval [⟨Finset.univ, Finset.univ_nonempty, 2, by decide⟩]) idx
                    = (Z_int idx : ℂ) + (2 : ℂ) * (G_int idx : ℂ)) :
    (3 / 2 : ℝ) ≤ @spectralSup (Euc 2) _inst.toCroftonSpace _ _ _ emb _ (fun idx => (Z_int idx : ℂ)) := by
  let _ : CalibratedEuclideanCrofton.{0} 2 := _inst
  let diag : SharedIndexDiagram (Fin 3) := [⟨Finset.univ, Finset.univ_nonempty, 2, by decide⟩]
  let dec : TwoErrorDecomp (SharedIndexDiagram.eval diag) 0 1 := ⟨Nat.one_pos, Z_int, G_int⟩
  have hZ : dec.Z = fun idx => (Z_int idx : ℂ) := by
    ext idx
    simp [TwoErrorDecomp.Z, dec]
  have hG : dec.G = fun idx => (2 : ℂ) * (G_int idx : ℂ) := by
    ext idx
    simp [TwoErrorDecomp.G, dec]
  have hL0 : dec.L = 0 := by
    ext idx
    change (SharedIndexDiagram.eval diag) idx - dec.Z idx - dec.G idx = 0
    rw [hZ, hG, hmod2 idx]
    ring
  have hwY : SharedIndexDiagram.totalWeight emb diag = (3 / 2 : ℝ) := by
    simp [SharedIndexDiagram.totalWeight, diag, harea, Real.logb_self_eq_one]
  have hPartC := (h81 (by decide : 0 < 2) hSys emb diag dec).2.2 rfl hL0
  rw [hwY, hZ] at hPartC
  exact hPartC

/-- `Theorem81SeparatedTwoErrorConjecture` implies `Mod2TriangleSpectralConjecture`. -/
theorem theorem81_implies_mod2_triangle_spectral
    (h81 : Theorem81SeparatedTwoErrorConjecture) : Mod2TriangleSpectralConjecture := by
  intro _inst hSys emb hequil harea Z_int G_int hmod2
  exact mod2_triangle_single_bit_rigidity_of_conjecture h81 _inst hSys emb hequil harea Z_int G_int hmod2

end ATG.Tier3
