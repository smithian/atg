module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace ATG.Tier2

/-!
## 1. Crofton Hyperplane Measure Spaces (Unifying Flat `ℝ²` and Hyperbolic `ℍ²`)
A `CroftonSpace X` equips a geometric bulk `X` with a measure space `(W, μ)` of oriented walls
(half-spaces / geodesics). A wall `w` cuts a finite site set `I ⊆ X` iff `I` has points on both
sides of `w`. By Crofton's / Santaló's formula:
- On `X = ℝ²` with kinematic line measure, `croftonWidth I` equals half the convex-hull perimeter `Δ_𝔼(I)`.
- On `X = ℍ²` with `PSL₂(ℝ)`-invariant geodesic measure, `croftonWidth I` equals hyperbolic diversity `Δ_ℍ(I)`.
-/

class CroftonSpace (X : Type*) where
  Wall       : Type*
  instMeas   : MeasurableSpace Wall
  mu         : Measure Wall
  /-- Which side of wall `w` point `x` lies on (`false` vs `true`). -/
  side       : Wall → X → Bool
  /-- Every finite configuration has finite separating wall measure. -/
  cut_finite : ∀ (I : Finset X),
    mu {w : Wall | (∃ x ∈ I, side w x = false) ∧ (∃ y ∈ I, side w y = true)} < ⊤

set_option warn.classDefReducibility false in
attribute [instance] CroftonSpace.instMeas

/-- The set of walls that strictly separate at least two points of `I`. -/
def separatingWalls {X : Type*} [CroftonSpace X] (I : Finset X) : Set (CroftonSpace.Wall X) :=
  {w | (∃ x ∈ I, CroftonSpace.side w x = false) ∧ (∃ y ∈ I, CroftonSpace.side w y = true)}

/-- The Crofton half-perimeter / diversity `Δ(I) = ½ μ(separatingWalls I)`.
Automatically satisfies monotonicity (`I ⊆ J → Δ(I) ≤ Δ(J)`), `Δ({x}) = 0`, and submodularity! -/
def croftonWidth {X : Type*} [CroftonSpace X] (I : Finset X) : ℝ :=
  (1 / 2 : ℝ) * (CroftonSpace.mu (separatingWalls I)).toReal

/-- On two points `{x, y}`, `croftonWidth {x, y}` defines an automatic pseudo-metric
(Euclidean distance on `ℝ²`, hyperbolic geodesic distance on `ℍ²`). -/
noncomputable def croftonDist {X : Type*} [CroftonSpace X] (x y : X) : ℝ :=
  letI := Classical.propDecidable
  croftonWidth ({x, y} : Finset X)

lemma croftonWidth_nonneg {X : Type*} [CroftonSpace X] (I : Finset X) :
    0 ≤ croftonWidth I := by
  unfold croftonWidth
  positivity

lemma croftonWidth_singleton {X : Type*} [CroftonSpace X] (x : X) :
    croftonWidth ({x} : Finset X) = 0 := by
  have hempty : separatingWalls ({x} : Finset X) = ∅ := by
    ext w
    simp [separatingWalls]
  simp [croftonWidth, hempty]

lemma croftonWidth_mono {X : Type*} [CroftonSpace X] {I J : Finset X} (hIJ : I ⊆ J) :
    croftonWidth I ≤ croftonWidth J := by
  unfold croftonWidth
  have hsub : separatingWalls I ⊆ separatingWalls J := by
    intro w hw
    rcases hw with ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
    exact ⟨⟨x, hIJ hx, hxf⟩, ⟨y, hIJ hy, hyt⟩⟩
  have hfin : CroftonSpace.mu (separatingWalls J) ≠ ⊤ :=
    (CroftonSpace.cut_finite J).ne
  have hle : (CroftonSpace.mu (separatingWalls I)).toReal ≤
      (CroftonSpace.mu (separatingWalls J)).toReal :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  linarith

lemma croftonDist_symm {X : Type*} [CroftonSpace X] (x y : X) :
    croftonDist x y = croftonDist y x := by
  unfold croftonDist
  congr 1
  ext z
  simp [or_comm]

lemma croftonDist_self {X : Type*} [CroftonSpace X] (x : X) :
    croftonDist x x = 0 := by
  unfold croftonDist
  have hpair : (letI := Classical.propDecidable; ({x, x} : Finset X)) = {x} := by
    ext z; simp
  rw [hpair]
  exact croftonWidth_singleton x

/-!
## 2. Placed Tensors, Local Restrictions, Shared Indices, and Bipartite Cuts
-/

/-- Local bond dimensions `n x` at each placed site `x ∈ S`. -/
abbrev BondProfile (S : Type*) := S → ℕ

/-- A placed tensor over ring `R` on finite site type `S` with bond dimensions `n`:
represented concretely as multi-index coordinates `((x : S) → Fin (n x)) → R`. -/
abbrev PlacedTensor (R : Type*) (S : Type*) (n : BondProfile S) :=
  ((x : S) → Fin (n x)) → R

namespace PlacedTensor

variable {R : Type*} [CommSemiring R] {S : Type*} [Fintype S] [DecidableEq S]

/-- Tensor product `T₁ ⊗ₚ T₂` bundling local indices at each site `x ∈ S` via `finProdFinEquiv`. -/
def tprod {n₁ n₂ : BondProfile S}
    (T₁ : PlacedTensor R S n₁) (T₂ : PlacedTensor R S n₂) :
    PlacedTensor R S (fun x => n₁ x * n₂ x) :=
  fun idx =>
    T₁ (fun x => (finProdFinEquiv.symm (idx x)).1) *
    T₂ (fun x => (finProdFinEquiv.symm (idx x)).2)

/-- Block-disjoint direct sum `T₁ ⊕ₚ T₂` using disjoint index blocks at every site. -/
def dsum {n₁ n₂ : BondProfile S}
    (T₁ : PlacedTensor R S n₁) (T₂ : PlacedTensor R S n₂) :
    PlacedTensor R S (fun x => n₁ x + n₂ x) :=
  fun idx =>
    if h₁ : ∀ x : S, (idx x : ℕ) < n₁ x then
      T₁ (fun x => ⟨(idx x).val, h₁ x⟩)
    else if h₂ : ∀ x : S, n₁ x ≤ (idx x : ℕ) then
      T₂ (fun x => ⟨(idx x).val - n₁ x, Nat.sub_lt_left_of_lt_add (h₂ x) (idx x).isLt⟩)
    else 0

/-- Local tensor restriction: applies an independent linear matrix `f x` at each site `x ∈ S`.
Models free local quantum operations / local changes of basis without inter-site communication. -/
def restrict {n m : BondProfile S}
    (f : ∀ x : S, Matrix (Fin (m x)) (Fin (n x)) R)
    (T : PlacedTensor R S n) : PlacedTensor R S m :=
  fun j => ∑ i : ((x : S) → Fin (n x)), (∏ x : S, f x (j x) (i x)) * T i

/-- The Shared-Index (GHZ / Diagonal) Tensor `D_I(d)` on subset `I ⊆ S`:
bond dimension is `d` on `x ∈ I` and `1` on `x ∉ I`, enforcing identical index value across `I`. -/
def sharedIndex (I : Finset S) (d : ℕ) :
    PlacedTensor R S (fun x => if x ∈ I then d else 1) :=
  fun idx =>
    ∑ k : Fin d,
      if ∀ x : S, x ∈ I → (idx x).val = k.val then 1 else 0

/-- Weighted wire/hull cost of a single shared index `w(D_I(d)) = Δ(I) log₂ d`. -/
def hullCost {X : Type*} [CroftonSpace X] (emb : S ↪ X) (I : Finset S) (d : ℕ) : ℝ :=
  croftonWidth (I.map emb) * Real.logb 2 (d : ℝ)

/-- Flattening a placed tensor across a bipartite cut `A ⊆ S` (`A` vs `S \ A`) into a matrix,
whose rank is the naive Ryu–Takayanagi bipartite cut-rank bound. -/
def flattenCut {n : BondProfile S} (T : PlacedTensor R S n) (A : Finset S) :
    Matrix ((x : {x : S // x ∈ A}) → Fin (n x.1))
           ((x : {x : S // x ∉ A}) → Fin (n x.1)) R :=
  fun r c => T (fun x => if h : x ∈ A then r ⟨x, h⟩ else c ⟨x, h⟩)

end PlacedTensor

/-!
## 3. Compatible Crofton Spectral Systems (ATG's `φ_S` and `H_S`)
-/

/-- A compatible system of spectral potentials `φ` over `ℂ` calibrated to a `CroftonSpace X`.
Matches Theorem 1.1 of OpenAI's *Arithmetic tensor geometry*, generalized from `ℝ²` to any `X`. -/
structure CroftonSpectralSystem (X : Type*) [CroftonSpace X] where
  /-- Underlying multiplicative/additive potential `φ_S(T) ≥ 0` for placed sites `emb : S ↪ X`. -/
  phi : ∀ {S : Type} [Fintype S] [DecidableEq S] (_emb : S ↪ X) (n : BondProfile S),
        PlacedTensor ℂ S n → ℝ
  phi_nonneg : ∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) n T, 0 ≤ phi emb n T
  phi_zero   : ∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) n, phi emb n 0 = 0
  /-- Monotonicity under sitewise local linear maps (tensor restrictions). -/
  mono_restrict : ∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) {n m}
    (f : ∀ x : S, Matrix (Fin (m x)) (Fin (n x)) ℂ) (T : PlacedTensor ℂ S n),
    phi emb m (PlacedTensor.restrict f T) ≤ phi emb n T
  /-- Multiplicativity under sitewise tensor products (`H` becomes additive). -/
  mul_tprod : ∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) {n₁ n₂}
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂),
    phi emb _ (PlacedTensor.tprod T₁ T₂) = phi emb n₁ T₁ * phi emb n₂ T₂
  /-- Additivity under sitewise disjoint direct sums (`H` obeys log-sum-exp at temp `Δ(S)`). -/
  add_dsum : ∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) {n₁ n₂}
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂),
    0 < croftonWidth (Finset.univ.map emb) →
    phi emb _ (PlacedTensor.dsum T₁ T₂) = phi emb n₁ T₁ + phi emb n₂ T₂
  /-- Exact Crofton calibration on shared indices: `Δ(S) log₂ φ_S(D_I(d)) = Δ(I) log₂ d`. -/
  calib_shared : ∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X)
    (I : Finset S) (d : ℕ), 0 < d → 0 < croftonWidth (Finset.univ.map emb) →
    phi emb _ (PlacedTensor.sharedIndex I d) =
      (d : ℝ) ^ (croftonWidth (I.map emb) / croftonWidth (Finset.univ.map emb))

/-- The soft-rank free energy `H_S(T) = Δ(S) log₂ φ_S(T)`. -/
def softRank {X : Type*} [CroftonSpace X] (sys : CroftonSpectralSystem X)
    {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) {n : BondProfile S}
    (T : PlacedTensor ℂ S n) : ℝ :=
  croftonWidth (Finset.univ.map emb) * Real.logb 2 (sys.phi emb n T)

/-- Pointwise supremum `P(T) = sup_sys H_S(T)` over all compatible Crofton spectral systems on `X`. -/
def spectralSup {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) {n : BondProfile S}
    (T : PlacedTensor ℂ S n) : ℝ :=
  sSup {v : ℝ | ∃ sys : CroftonSpectralSystem X, v = softRank sys emb T}

/-- Every nonzero tensor placed on sites of positive Crofton width satisfies `1 ≤ sys.phi emb n T`,
obtained by locally restricting a nonzero coordinate to the empty shared index `D_∅(1)`. -/
theorem phi_ge_one_of_ne_zero {X : Type*} [CroftonSpace X] (sys : CroftonSpectralSystem X)
    {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) {n : BondProfile S}
    (T : PlacedTensor ℂ S n) (hΔ : 0 < croftonWidth (Finset.univ.map emb)) (hT : T ≠ 0) :
    (1 : ℝ) ≤ sys.phi emb n T := by
  classical
  have hS_ne : (Finset.univ : Finset S).Nonempty := by
    by_contra hne
    have hem : (Finset.univ : Finset S) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsep : separatingWalls (Finset.univ.map emb) = ∅ := by
      ext w
      simp [separatingWalls, hem]
    simp [croftonWidth, hsep] at hΔ
  obtain ⟨x₀, _⟩ := hS_ne
  have hex : ∃ idx₀ : (x : S) → Fin (n x), T idx₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext h)
  obtain ⟨idx₀, hidx₀⟩ := hex
  let m₁ : BondProfile S := fun x => if x ∈ (∅ : Finset S) then 1 else 1
  let f : ∀ x : S, Matrix (Fin (m₁ x)) (Fin (n x)) ℂ := fun x _ c =>
    if c = idx₀ x then (if x = x₀ then (T idx₀)⁻¹ else 1) else 0
  have hres : PlacedTensor.restrict f T = PlacedTensor.sharedIndex (R := ℂ) ∅ 1 := by
    ext j
    simp only [PlacedTensor.restrict, PlacedTensor.sharedIndex, Finset.notMem_empty,
      false_implies, implies_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, one_smul]
    rw [Finset.sum_eq_single idx₀]
    · have hprod : (∏ x : S, f x (j x) (idx₀ x)) = (T idx₀)⁻¹ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
        have h1 : f x₀ (j x₀) (idx₀ x₀) = (T idx₀)⁻¹ := by simp [f]
        have h2 : (∏ x ∈ Finset.univ.erase x₀, f x (j x) (idx₀ x)) = 1 :=
          Finset.prod_eq_one fun x hx => by
            have hx0 : x ≠ x₀ := (Finset.mem_erase.mp hx).1
            simp [f, hx0]
        rw [h1, h2, mul_one]
      rw [hprod, inv_mul_cancel₀ hidx₀]
    · intro i _ hi
      have hdiff : ∃ x : S, i x ≠ idx₀ x := by
        by_contra h; push Not at h; exact hi (funext h)
      obtain ⟨x, hx⟩ := hdiff
      have hfx : f x (j x) (i x) = 0 := by simp [f, hx]
      have hprod0 : (∏ s : S, f s (j s) (i s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) hfx
      rw [hprod0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ idx₀) hm
  have hcalib := sys.calib_shared emb ∅ 1 one_pos hΔ
  have hΔ0 : croftonWidth ((∅ : Finset S).map emb) = 0 := by
    have hsep : separatingWalls ((∅ : Finset S).map emb) = ∅ := by
      ext w; simp [separatingWalls]
    unfold croftonWidth
    rw [hsep]
    simp
  rw [hΔ0, zero_div, Real.rpow_zero] at hcalib
  have hmono := sys.mono_restrict emb f T
  rw [hres, hcalib] at hmono
  exact hmono

/-- Soft rank `softRank sys emb T` is unconditionally nonnegative for every `sys`, `emb`, and `T`. -/
theorem softRank_nonneg {X : Type*} [CroftonSpace X] (sys : CroftonSpectralSystem X)
    {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) {n : BondProfile S}
    (T : PlacedTensor ℂ S n) :
    0 ≤ softRank sys emb T := by
  unfold softRank
  rcases eq_or_lt_of_le (croftonWidth_nonneg (Finset.univ.map emb)) with hΔ0 | hΔ_pos
  · rw [← hΔ0, zero_mul]
  · by_cases hT : T = 0
    · subst hT
      have h0 : sys.phi emb n 0 = 0 := sys.phi_zero emb n
      rw [h0, Real.logb_zero, mul_zero]
    · have hphi1 := phi_ge_one_of_ne_zero sys emb T hΔ_pos hT
      exact mul_nonneg hΔ_pos.le (Real.logb_nonneg (by norm_num) hphi1)

/-- Spectral supremum `spectralSup emb T` is unconditionally nonnegative for every `emb` and `T`. -/
theorem spectralSup_nonneg {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) {n : BondProfile S}
    (T : PlacedTensor ℂ S n) :
    0 ≤ spectralSup emb T := by
  unfold spectralSup
  refine Real.sSup_nonneg fun v hv => ?_
  rcases hv with ⟨sys, rfl⟩
  exact softRank_nonneg sys emb T

/-!
## 4. The `k = 3` Holographic / Coppersmith–Winograd Separation Theorem
-/

/-- The little Coppersmith–Winograd tensor `U_d` on `Fin 3` (`d ≥ 2`):
`∑_{j=1}^{d-1} (e₀ ⊗ eⱼ ⊗ eⱼ + eⱼ ⊗ e₀ ⊗ eⱼ + eⱼ ⊗ eⱼ ⊗ e₀)`. -/
def littleCW (d : ℕ) : PlacedTensor ℂ (Fin 3) (fun _ => d) :=
  fun idx =>
    let i0 := (idx 0).val; let i1 := (idx 1).val; let i2 := (idx 2).val
    if (i0 = 0 ∧ i1 = i2 ∧ 0 < i1) ∨
       (i1 = 0 ∧ i0 = i2 ∧ 0 < i0) ∨
       (i2 = 0 ∧ i0 = i1 ∧ 0 < i0) then 1 else 0

lemma restrict_dsum {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {n₁ n₂ m : BondProfile S}
    (f : ∀ x : S, Matrix (Fin (m x)) (Fin (n₁ x + n₂ x)) ℂ)
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂)
    (j : (x : S) → Fin (m x)) :
    PlacedTensor.restrict f (PlacedTensor.dsum T₁ T₂) j =
      PlacedTensor.restrict (fun x r c => f x r ⟨c.val, Nat.lt_add_right _ c.isLt⟩) T₁ j +
      PlacedTensor.restrict (fun x r c => f x r ⟨n₁ x + c.val, Nat.add_lt_add_left c.isLt _⟩) T₂ j := by
  classical
  let I := (x : S) → Fin (n₁ x + n₂ x)
  let S₁ : Finset I := Finset.univ.filter (fun i => ∀ x : S, (i x : ℕ) < n₁ x)
  let S₂ : Finset I := Finset.univ.filter (fun i => ∀ x : S, n₁ x ≤ (i x : ℕ))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨x₀⟩ := ‹Nonempty S›
    have h1 := (Finset.mem_filter.mp hi₁).2 x₀
    have h2 := (Finset.mem_filter.mp hi₂).2 x₀
    omega
  unfold PlacedTensor.restrict
  have hsplit :
      (∑ i : I, (∏ x : S, f x (j x) (i x)) * PlacedTensor.dsum T₁ T₂ i) =
      (∑ i ∈ S₁, (∏ x : S, f x (j x) (i x)) * PlacedTensor.dsum T₁ T₂ i) +
      (∑ i ∈ S₂, (∏ x : S, f x (j x) (i x)) * PlacedTensor.dsum T₁ T₂ i) := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    have hnot1 : ¬ ∀ x : S, (i x : ℕ) < n₁ x := fun h =>
      hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnot2 : ¬ ∀ x : S, n₁ x ≤ (i x : ℕ) := fun h =>
      hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    simp [PlacedTensor.dsum, hnot1, hnot2]
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij'
      (fun i hi => fun x => ⟨(i x).val, (Finset.mem_filter.mp hi).2 x⟩)
      (fun i₁ _ => fun x => ⟨(i₁ x).val, Nat.lt_add_right _ (i₁ x).isLt⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => (i₁ x).isLt⟩
    · intro _ _; ext x; rfl
    · intro _ _; ext x; rfl
    · intro i hi
      have h1 : ∀ x : S, (i x : ℕ) < n₁ x := (Finset.mem_filter.mp hi).2
      simp only [PlacedTensor.dsum, dite_eq_left h1]
  · refine Finset.sum_bij'
      (fun i hi => fun x => ⟨(i x).val - n₁ x,
        Nat.sub_lt_left_of_lt_add ((Finset.mem_filter.mp hi).2 x) (i x).isLt⟩)
      (fun i₂ _ => fun x => ⟨n₁ x + (i₂ x).val, Nat.add_lt_add_left (i₂ x).isLt _⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₂ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => Nat.le_add_right _ _⟩
    · intro i hi
      have h2 : ∀ x : S, n₁ x ≤ (i x : ℕ) := (Finset.mem_filter.mp hi).2
      ext x; exact Nat.add_sub_cancel' (h2 x)
    · intro i₂ _; ext x; exact Nat.add_sub_cancel_left _ _
    · intro i hi
      have h2 : ∀ x : S, n₁ x ≤ (i x : ℕ) := (Finset.mem_filter.mp hi).2
      have hnot1 : ¬ ∀ x : S, (i x : ℕ) < n₁ x := by
        obtain ⟨x₀⟩ := ‹Nonempty S›
        exact fun h => absurd (h x₀) (not_lt.mpr (h2 x₀))
      simp only [PlacedTensor.dsum, dite_eq_right hnot1, dite_eq_left h2]
      congr 1
      refine Finset.prod_congr rfl fun x _ => ?_
      congr 1
      ext
      exact (Nat.add_sub_cancel' (h2 x)).symm

private lemma restrict_pair_sharedIndex_0 (d : ℕ) (hd : 2 ≤ d)
    (g : ∀ x : Fin 3, Matrix (Fin d) (Fin (if x ∈ ({1, 2} : Finset (Fin 3)) then d - 1 else 1)) ℂ)
    (hg0 : ∀ r c, g 0 r c = if r.val = 0 then 1 else 0)
    (hg1 : ∀ r c, g 1 r c = if r.val = c.val + 1 then 1 else 0)
    (hg2 : ∀ r c, g 2 r c = if r.val = c.val + 1 then 1 else 0)
    (j : (x : Fin 3) → Fin d) :
    PlacedTensor.restrict g (PlacedTensor.sharedIndex ({1, 2} : Finset (Fin 3)) (d - 1)) j =
      if (j 0).val = 0 ∧ (j 1).val = (j 2).val ∧ 0 < (j 1).val then 1 else 0 := by
  let n : BondProfile (Fin 3) := fun x => if x ∈ ({1, 2} : Finset (Fin 3)) then d - 1 else 1
  let e : ((x : Fin 3) → Fin (n x)) ≃ Fin (n 0) × Fin (n 1) × Fin (n 2) :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun t x => match x with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
      left_inv := fun f => by ext x; fin_cases x <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  unfold PlacedTensor.restrict
  rw [Fintype.sum_equiv e _ (fun t =>
    (g 0 (j 0) t.1 * g 1 (j 1) t.2.1 * g 2 (j 2) t.2.2) *
      PlacedTensor.sharedIndex ({1, 2} : Finset (Fin 3)) (d - 1) (e.symm t))
    (fun i => by rw [Fin.prod_univ_three, e.symm_apply_apply]; simp [e, mul_assoc])]
  have hn0 : n 0 = 1 := by simp [n]
  have hn1 : n 1 = d - 1 := by simp [n]
  have hn2 : n 2 = d - 1 := by simp [n]
  have hsi : ∀ a b c,
      PlacedTensor.sharedIndex (R := ℂ) ({1, 2} : Finset (Fin 3)) (d - 1) (e.symm (a, b, c)) =
        if b.val = c.val then 1 else 0 := by
    intro a b c
    unfold PlacedTensor.sharedIndex
    by_cases hbc : b.val = c.val
    · rw [ite_eq_left hbc, Finset.sum_eq_single ⟨b.val, hn1 ▸ b.isLt⟩]
      · rw [ite_eq_left]
        intro x hx
        fin_cases x <;> simp_all [e]
      · intro k _ hk
        rw [ite_eq_right]
        intro hf
        apply hk
        have := hf 1 (by simp)
        exact Fin.ext (by simpa [e] using this.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hbc]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right]
      intro hf
      have h1 := hf 1 (by simp)
      have h2 := hf 2 (by simp)
      simp [e] at h1 h2
      omega
  have hsum : ∀ (f : Fin (n 0) × Fin (n 1) × Fin (n 2) → ℂ),
      (∑ t, f t) = ∑ a : Fin (n 0), ∑ b : Fin (n 1), ∑ c : Fin (n 2), f (a, b, c) := by
    intro f
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  rw [hsum]
  simp_rw [hsi, hg0, hg1, hg2]
  have ha_uniq : ∀ a : Fin (n 0), a = ⟨0, by omega⟩ := fun a => Fin.ext (by have := a.isLt; omega)
  rw [Finset.sum_eq_single ⟨0, by omega⟩ _ (fun hm => absurd (Finset.mem_univ _) hm)]
  · by_cases hcond : (j 0).val = 0 ∧ (j 1).val = (j 2).val ∧ 0 < (j 1).val
    · rw [ite_eq_left hcond]
      have hb_lt : (j 1).val - 1 < n 1 := by omega
      have hc_lt : (j 2).val - 1 < n 2 := by omega
      rw [Finset.sum_eq_single ⟨(j 1).val - 1, hb_lt⟩]
      · rw [Finset.sum_eq_single ⟨(j 2).val - 1, hc_lt⟩]
        · have hj1 : (j 1).val - 1 + 1 = (j 1).val := by omega
          have hj2 : (j 2).val - 1 + 1 = (j 2).val := by omega
          simp only [hcond.1, hj2, hcond.2.1, ↓reduceIte, mul_one]
        · intro c _ hc
          have hne : (c : ℕ) ≠ (j 2).val - 1 := fun h => hc (Fin.ext h)
          split_ifs <;> simp <;> omega
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : (b : ℕ) ≠ (j 1).val - 1 := fun h => hb (Fin.ext h)
        split_ifs <;> simp <;> omega
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      split_ifs <;> simp <;> omega
  · intro a _ ha
    exact absurd (ha_uniq a) ha

private lemma restrict_pair_sharedIndex_1 (d : ℕ) (hd : 2 ≤ d)
    (g : ∀ x : Fin 3, Matrix (Fin d) (Fin (if x ∈ ({0, 2} : Finset (Fin 3)) then d - 1 else 1)) ℂ)
    (hg0 : ∀ r c, g 0 r c = if r.val = c.val + 1 then 1 else 0)
    (hg1 : ∀ r c, g 1 r c = if r.val = 0 then 1 else 0)
    (hg2 : ∀ r c, g 2 r c = if r.val = c.val + 1 then 1 else 0)
    (j : (x : Fin 3) → Fin d) :
    PlacedTensor.restrict g (PlacedTensor.sharedIndex ({0, 2} : Finset (Fin 3)) (d - 1)) j =
      if (j 1).val = 0 ∧ (j 0).val = (j 2).val ∧ 0 < (j 0).val then 1 else 0 := by
  let n : BondProfile (Fin 3) := fun x => if x ∈ ({0, 2} : Finset (Fin 3)) then d - 1 else 1
  let e : ((x : Fin 3) → Fin (n x)) ≃ Fin (n 0) × Fin (n 1) × Fin (n 2) :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun t x => match x with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
      left_inv := fun f => by ext x; fin_cases x <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  unfold PlacedTensor.restrict
  rw [Fintype.sum_equiv e _ (fun t =>
    (g 0 (j 0) t.1 * g 1 (j 1) t.2.1 * g 2 (j 2) t.2.2) *
      PlacedTensor.sharedIndex ({0, 2} : Finset (Fin 3)) (d - 1) (e.symm t))
    (fun i => by rw [Fin.prod_univ_three, e.symm_apply_apply]; simp [e, mul_assoc])]
  have hn0 : n 0 = d - 1 := by simp [n]
  have hn1 : n 1 = 1 := by simp [n]
  have hn2 : n 2 = d - 1 := by simp [n]
  have hsi : ∀ a b c,
      PlacedTensor.sharedIndex (R := ℂ) ({0, 2} : Finset (Fin 3)) (d - 1) (e.symm (a, b, c)) =
        if a.val = c.val then 1 else 0 := by
    intro a b c
    unfold PlacedTensor.sharedIndex
    by_cases hac : a.val = c.val
    · rw [ite_eq_left hac, Finset.sum_eq_single ⟨a.val, hn0 ▸ a.isLt⟩]
      · rw [ite_eq_left]
        intro x hx
        fin_cases x <;> simp_all [e]
      · intro k _ hk
        rw [ite_eq_right]
        intro hf
        apply hk
        have := hf 0 (by simp)
        exact Fin.ext (by simpa [e] using this.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hac]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right]
      intro hf
      have h0 := hf 0 (by simp)
      have h2 := hf 2 (by simp)
      simp [e] at h0 h2
      omega
  have hsum : ∀ (f : Fin (n 0) × Fin (n 1) × Fin (n 2) → ℂ),
      (∑ t, f t) = ∑ a : Fin (n 0), ∑ b : Fin (n 1), ∑ c : Fin (n 2), f (a, b, c) := by
    intro f
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  rw [hsum]
  simp_rw [hsi, hg0, hg1, hg2]
  have hb_uniq : ∀ b : Fin (n 1), b = ⟨0, by omega⟩ := fun b => Fin.ext (by have := b.isLt; omega)
  by_cases hcond : (j 1).val = 0 ∧ (j 0).val = (j 2).val ∧ 0 < (j 0).val
  · rw [ite_eq_left hcond]
    have ha_lt : (j 0).val - 1 < n 0 := by omega
    have hc_lt : (j 2).val - 1 < n 2 := by omega
    rw [Finset.sum_eq_single ⟨(j 0).val - 1, ha_lt⟩]
    · rw [Finset.sum_eq_single ⟨0, by omega⟩ _ (fun hm => absurd (Finset.mem_univ _) hm)]
      · rw [Finset.sum_eq_single ⟨(j 2).val - 1, hc_lt⟩]
        · have hj0 : (j 0).val - 1 + 1 = (j 0).val := by omega
          have hj2 : (j 2).val - 1 + 1 = (j 2).val := by omega
          simp only [hcond.1, hj2, hcond.2.1, ↓reduceIte, mul_one]
        · intro c _ hc
          have hne : (c : ℕ) ≠ (j 2).val - 1 := fun h => hc (Fin.ext h)
          split_ifs <;> simp <;> omega
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb; exact absurd (hb_uniq b) hb
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      have hne : (a : ℕ) ≠ (j 0).val - 1 := fun h => ha (Fin.ext h)
      split_ifs <;> simp <;> omega
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    split_ifs <;> simp <;> omega

private lemma restrict_pair_sharedIndex_2 (d : ℕ) (hd : 2 ≤ d)
    (g : ∀ x : Fin 3, Matrix (Fin d) (Fin (if x ∈ ({0, 1} : Finset (Fin 3)) then d - 1 else 1)) ℂ)
    (hg0 : ∀ r c, g 0 r c = if r.val = c.val + 1 then 1 else 0)
    (hg1 : ∀ r c, g 1 r c = if r.val = c.val + 1 then 1 else 0)
    (hg2 : ∀ r c, g 2 r c = if r.val = 0 then 1 else 0)
    (j : (x : Fin 3) → Fin d) :
    PlacedTensor.restrict g (PlacedTensor.sharedIndex ({0, 1} : Finset (Fin 3)) (d - 1)) j =
      if (j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val then 1 else 0 := by
  let n : BondProfile (Fin 3) := fun x => if x ∈ ({0, 1} : Finset (Fin 3)) then d - 1 else 1
  let e : ((x : Fin 3) → Fin (n x)) ≃ Fin (n 0) × Fin (n 1) × Fin (n 2) :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun t x => match x with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
      left_inv := fun f => by ext x; fin_cases x <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  unfold PlacedTensor.restrict
  rw [Fintype.sum_equiv e _ (fun t =>
    (g 0 (j 0) t.1 * g 1 (j 1) t.2.1 * g 2 (j 2) t.2.2) *
      PlacedTensor.sharedIndex ({0, 1} : Finset (Fin 3)) (d - 1) (e.symm t))
    (fun i => by rw [Fin.prod_univ_three, e.symm_apply_apply]; simp [e, mul_assoc])]
  have hn0 : n 0 = d - 1 := by simp [n]
  have hn1 : n 1 = d - 1 := by simp [n]
  have hn2 : n 2 = 1 := by simp [n]
  have hsi : ∀ a b c,
      PlacedTensor.sharedIndex (R := ℂ) ({0, 1} : Finset (Fin 3)) (d - 1) (e.symm (a, b, c)) =
        if a.val = b.val then 1 else 0 := by
    intro a b c
    unfold PlacedTensor.sharedIndex
    by_cases hab : a.val = b.val
    · rw [ite_eq_left hab, Finset.sum_eq_single ⟨a.val, hn0 ▸ a.isLt⟩]
      · rw [ite_eq_left]
        intro x hx
        fin_cases x <;> simp_all [e]
      · intro k _ hk
        rw [ite_eq_right]
        intro hf
        apply hk
        have := hf 0 (by simp)
        exact Fin.ext (by simpa [e] using this.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right]
      intro hf
      have h0 := hf 0 (by simp)
      have h1 := hf 1 (by simp)
      simp [e] at h0 h1
      omega
  have hsum : ∀ (f : Fin (n 0) × Fin (n 1) × Fin (n 2) → ℂ),
      (∑ t, f t) = ∑ a : Fin (n 0), ∑ b : Fin (n 1), ∑ c : Fin (n 2), f (a, b, c) := by
    intro f
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  rw [hsum]
  simp_rw [hsi, hg0, hg1, hg2]
  have hc_uniq : ∀ c : Fin (n 2), c = ⟨0, by omega⟩ := fun c => Fin.ext (by have := c.isLt; omega)
  by_cases hcond : (j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val
  · rw [ite_eq_left hcond]
    have ha_lt : (j 0).val - 1 < n 0 := by omega
    have hb_lt : (j 1).val - 1 < n 1 := by omega
    rw [Finset.sum_eq_single ⟨(j 0).val - 1, ha_lt⟩]
    · rw [Finset.sum_eq_single ⟨(j 1).val - 1, hb_lt⟩]
      · rw [Finset.sum_eq_single ⟨0, by omega⟩ _ (fun hm => absurd (Finset.mem_univ _) hm)]
        · have hj0 : (j 0).val - 1 + 1 = (j 0).val := by omega
          have hj1 : (j 1).val - 1 + 1 = (j 1).val := by omega
          simp only [hcond.1, hj1, hcond.2.1, ↓reduceIte, mul_one]
        · intro c _ hc; exact absurd (hc_uniq c) hc
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : (b : ℕ) ≠ (j 1).val - 1 := fun h => hb (Fin.ext h)
        split_ifs <;> simp <;> omega
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      have hne : (a : ℕ) ≠ (j 0).val - 1 := fun h => ha (Fin.ext h)
      split_ifs <;> simp <;> omega
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    split_ifs <;> simp <;> omega

private lemma cw_eq_restrict_dsum (d : ℕ) (hd : 2 ≤ d) :
    let I0 : Finset (Fin 3) := {1, 2}
    let I1 : Finset (Fin 3) := {0, 2}
    let I2 : Finset (Fin 3) := {0, 1}
    let W0 := PlacedTensor.sharedIndex (R := ℂ) I0 (d - 1)
    let W1 := PlacedTensor.sharedIndex (R := ℂ) I1 (d - 1)
    let W2 := PlacedTensor.sharedIndex (R := ℂ) I2 (d - 1)
    ∃ f : ∀ x : Fin 3,
      Matrix (Fin d) (Fin ((if x ∈ I0 then d - 1 else 1) +
        ((if x ∈ I1 then d - 1 else 1) + (if x ∈ I2 then d - 1 else 1)))) ℂ,
      PlacedTensor.restrict f (PlacedTensor.dsum W0 (PlacedTensor.dsum W1 W2)) = littleCW d := by
  intro I0 I1 I2 W0 W1 W2
  let n0 : BondProfile (Fin 3) := fun x => if x ∈ I0 then d - 1 else 1
  let n1 : BondProfile (Fin 3) := fun x => if x ∈ I1 then d - 1 else 1
  let n2 : BondProfile (Fin 3) := fun x => if x ∈ I2 then d - 1 else 1
  let g0 : ∀ x : Fin 3, Matrix (Fin d) (Fin (n0 x)) ℂ := fun x r c =>
    if x = 0 then (if r.val = 0 then 1 else 0) else (if r.val = c.val + 1 then 1 else 0)
  let g1 : ∀ x : Fin 3, Matrix (Fin d) (Fin (n1 x)) ℂ := fun x r c =>
    if x = 1 then (if r.val = 0 then 1 else 0) else (if r.val = c.val + 1 then 1 else 0)
  let g2 : ∀ x : Fin 3, Matrix (Fin d) (Fin (n2 x)) ℂ := fun x r c =>
    if x = 2 then (if r.val = 0 then 1 else 0) else (if r.val = c.val + 1 then 1 else 0)
  let f : ∀ x : Fin 3, Matrix (Fin d) (Fin (n0 x + (n1 x + n2 x))) ℂ := fun x r k =>
    if h0 : (k : ℕ) < n0 x then g0 x r ⟨k.val, h0⟩
    else if h1 : (k : ℕ) - n0 x < n1 x then g1 x r ⟨k.val - n0 x, h1⟩
    else g2 x r ⟨k.val - n0 x - n1 x, by have := k.isLt; omega⟩
  refine ⟨f, ?_⟩
  ext j
  let f_rest : ∀ x : Fin 3, Matrix (Fin d) (Fin (n1 x + n2 x)) ℂ := fun x r c =>
    f x r ⟨n0 x + c.val, Nat.add_lt_add_left c.isLt _⟩
  rw [restrict_dsum f W0 (W1.dsum W2) j]
  change PlacedTensor.restrict (fun x r c => f x r ⟨c.val, Nat.lt_add_right _ c.isLt⟩) W0 j +
      PlacedTensor.restrict f_rest (W1.dsum W2) j = littleCW d j
  rw [restrict_dsum f_rest W1 W2 j]
  have hf0 : (fun x r c => f x r ⟨c.val, Nat.lt_add_right _ c.isLt⟩) = g0 := by
    ext x r c; simp [f, c.isLt]
  have hf1' : (fun x r (c : Fin (n1 x)) =>
      f_rest x r ⟨c.val, Nat.lt_add_right _ c.isLt⟩) = g1 := by
    ext x r c
    have hnot : ¬ n0 x + (c : ℕ) < n0 x := by omega
    simp [f_rest, f, c.isLt]
  have hf2' : (fun x r (c : Fin (n2 x)) =>
      f_rest x r ⟨n1 x + c.val, Nat.add_lt_add_left c.isLt _⟩) = g2 := by
    ext x r c
    have hnot0 : ¬ n0 x + (n1 x + (c : ℕ)) < n0 x := by omega
    have hnot1 : ¬ n0 x + (n1 x + (c : ℕ)) - n0 x < n1 x := by omega
    simp only [f_rest, f, dite_eq_right hnot0, dite_eq_right hnot1]
    congr 1
    ext
    dsimp
    omega
  rw [hf0, hf1', hf2']
  rw [restrict_pair_sharedIndex_0 d hd g0 (fun r c => by simp [g0]) (fun r c => by simp [g0]) (fun r c => by simp [g0])]
  rw [restrict_pair_sharedIndex_1 d hd g1 (fun r c => by simp [g1]) (fun r c => by simp [g1]) (fun r c => by simp [g1])]
  rw [restrict_pair_sharedIndex_2 d hd g2 (fun r c => by simp [g2]) (fun r c => by simp [g2]) (fun r c => by simp [g2])]
  unfold littleCW
  by_cases hp0 : (j 0).val = 0 ∧ (j 1).val = (j 2).val ∧ 0 < (j 1).val
  · have hn1 : ¬ ((j 1).val = 0 ∧ (j 0).val = (j 2).val ∧ 0 < (j 0).val) := by omega
    have hn2 : ¬ ((j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val) := by omega
    rw [ite_eq_left hp0, ite_eq_right hn1, ite_eq_right hn2, ite_eq_left (Or.inl hp0)]
    norm_num
  · by_cases hp1 : (j 1).val = 0 ∧ (j 0).val = (j 2).val ∧ 0 < (j 0).val
    · have hn2 : ¬ ((j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val) := by omega
      rw [ite_eq_right hp0, ite_eq_left hp1, ite_eq_right hn2, ite_eq_left (Or.inr (Or.inl hp1))]
      norm_num
    · by_cases hp2 : (j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val
      · rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_left hp2, ite_eq_left (Or.inr (Or.inr hp2))]
        norm_num
      · have hnone : ¬ (((j 0).val = 0 ∧ (j 1).val = (j 2).val ∧ 0 < (j 1).val) ∨
            ((j 1).val = 0 ∧ (j 0).val = (j 2).val ∧ 0 < (j 0).val) ∨
            ((j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val)) := by
          tauto
        rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_right hp2, ite_eq_right hnone]
        norm_num

/-- **Cut-Rank Blindness + Crofton Holographic Separation:**
On ANY Crofton space `X` (flat `ℝ²` OR hyperbolic `ℍ²`), for 3 sites forming an equilateral
configuration of pairwise Crofton distance `L > 0` and hull width `Δ₃`:
`softRank` bounds `littleCW d` by `L · log₂(d - 1) + Δ₃ · log₂ 3`, while
`softRank` of `D_{0,1,2}(d)` equals `Δ₃ · log₂ d`. -/
theorem cw_holographic_separation {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 3 ↪ X)
    (L : ℝ) (hL : 0 < L)
    (hequil : croftonDist (emb 0) (emb 1) = L ∧
              croftonDist (emb 1) (emb 2) = L ∧
              croftonDist (emb 0) (emb 2) = L)
    (d : ℕ) (hd : 2 ≤ d) :
    let Δ₃ := croftonWidth (Finset.univ.map emb)
    softRank sys emb (littleCW d) ≤ L * Real.logb 2 ((d - 1 : ℕ) : ℝ) + Δ₃ * Real.logb 2 3 ∧
    softRank sys emb (PlacedTensor.sharedIndex Finset.univ d) = Δ₃ * Real.logb 2 (d : ℝ) := by
  intro Δ₃
  have hL_le_Δ₃ : L ≤ Δ₃ := by
    rw [← hequil.1]
    unfold croftonDist
    apply croftonWidth_mono
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  have hΔ₃_pos : 0 < Δ₃ := lt_of_lt_of_le hL hL_le_Δ₃
  have hΔ₃_ne : Δ₃ ≠ 0 := hΔ₃_pos.ne'
  have hsecond : softRank sys emb (PlacedTensor.sharedIndex Finset.univ d) =
      Δ₃ * Real.logb 2 (d : ℝ) := by
    unfold softRank
    rw [sys.calib_shared emb Finset.univ d (by omega) hΔ₃_pos]
    change Δ₃ * Real.logb 2 ((d : ℝ) ^ (Δ₃ / Δ₃)) = _
    rw [div_self hΔ₃_ne, Real.rpow_one]
  refine ⟨?_, hsecond⟩
  obtain ⟨f, hf⟩ := cw_eq_restrict_dsum d hd
  have hphi_le : sys.phi emb _ (littleCW d) ≤ 3 * ((d - 1 : ℕ) : ℝ) ^ (L / Δ₃) := by
    rw [← hf]
    calc
      sys.phi emb _ (PlacedTensor.restrict f _)
          ≤ sys.phi emb _ (PlacedTensor.dsum (PlacedTensor.sharedIndex ({1, 2} : Finset (Fin 3)) (d - 1))
              (PlacedTensor.dsum (PlacedTensor.sharedIndex ({0, 2} : Finset (Fin 3)) (d - 1))
                (PlacedTensor.sharedIndex ({0, 1} : Finset (Fin 3)) (d - 1)))) :=
            sys.mono_restrict emb f _
      _ = sys.phi emb _ (PlacedTensor.sharedIndex ({1, 2} : Finset (Fin 3)) (d - 1)) +
          (sys.phi emb _ (PlacedTensor.sharedIndex ({0, 2} : Finset (Fin 3)) (d - 1)) +
           sys.phi emb _ (PlacedTensor.sharedIndex ({0, 1} : Finset (Fin 3)) (d - 1))) := by
            rw [sys.add_dsum _ _ _ hΔ₃_pos, sys.add_dsum _ _ _ hΔ₃_pos]
      _ = 3 * ((d - 1 : ℕ) : ℝ) ^ (L / Δ₃) := by
            have hd1 : 0 < d - 1 := by omega
            rw [sys.calib_shared emb {1, 2} (d - 1) hd1 hΔ₃_pos,
                sys.calib_shared emb {0, 2} (d - 1) hd1 hΔ₃_pos,
                sys.calib_shared emb {0, 1} (d - 1) hd1 hΔ₃_pos]
            have h12 : croftonWidth (({1, 2} : Finset (Fin 3)).map emb) = L := by
              rw [← hequil.2.1]; unfold croftonDist; congr 1; ext z; simp [eq_comm]
            have h02 : croftonWidth (({0, 2} : Finset (Fin 3)).map emb) = L := by
              rw [← hequil.2.2]; unfold croftonDist; congr 1; ext z; simp [eq_comm]
            have h01 : croftonWidth (({0, 1} : Finset (Fin 3)).map emb) = L := by
              rw [← hequil.1]; unfold croftonDist; congr 1; ext z; simp [eq_comm]
            rw [h12, h02, h01]
            ring
  have hphi_nn : 0 ≤ sys.phi emb _ (littleCW d) := sys.phi_nonneg emb _ (littleCW d)
  rcases eq_or_lt_of_le hphi_nn with hzero | hpos
  · unfold softRank
    rw [← hzero, Real.logb_zero, mul_zero]
    have hd1_ge : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    have hlog_d1 : 0 ≤ Real.logb 2 ((d - 1 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) hd1_ge
    have hlog_3 : 0 ≤ Real.logb 2 (3 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
    positivity
  · have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hphi_le
    rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos hd1_pos _).ne',
        Real.logb_rpow_eq_mul_logb_of_pos hd1_pos] at hlog_le
    unfold softRank
    calc
      Δ₃ * Real.logb 2 (sys.phi emb (fun _ => d) (littleCW d))
          ≤ Δ₃ * (Real.logb 2 3 + L / Δ₃ * Real.logb 2 ((d - 1 : ℕ) : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hlog_le hΔ₃_pos.le
      _ = L * Real.logb 2 ((d - 1 : ℕ) : ℝ) + Δ₃ * Real.logb 2 3 := by
            field_simp [hΔ₃_ne]
            ring

private lemma sharedIndex_cut_rank_card_one (d : ℕ) (_hd : 0 < d) (a : Fin 3) :
    Matrix.rank (PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d) ({a} : Finset (Fin 3))) = d := by
  let A : Finset (Fin 3) := {a}
  let n_si : BondProfile (Fin 3) := fun x => if x ∈ Finset.univ then d else 1
  have hn_si : ∀ x : Fin 3, n_si x = d := fun x => by simp [n_si]
  let rowFin : ((x : {x : Fin 3 // x ∈ A}) → Fin (n_si x.1)) ≃ Fin d :=
    { toFun := fun r => Fin.cast (hn_si a) (r ⟨a, Finset.mem_singleton_self a⟩)
      invFun := fun k x => Fin.cast (hn_si x.1).symm k
      left_inv := fun r => by
        ext x
        have hx : x.1 = a := Finset.mem_singleton.mp x.2
        have hsub : x = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext hx
        rw [hsub]
        simp
      right_inv := fun k => by simp }
  let M := PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d) A
  have hcard : Fintype.card ((x : {x : Fin 3 // x ∈ A}) → Fin (n_si x.1)) = d := by
    rw [Fintype.card_congr rowFin, Fintype.card_fin]
  have hle : M.rank ≤ d := le_trans M.rank_le_card_height (le_of_eq hcard)
  let colOf : Fin d → ((x : {x : Fin 3 // x ∉ A}) → Fin (n_si x.1)) :=
    fun k x => Fin.cast (hn_si x.1).symm k
  let N : Matrix ((x : {x : Fin 3 // x ∉ A}) → Fin (n_si x.1))
                 ((x : {x : Fin 3 // x ∈ A}) → Fin (n_si x.1)) ℂ :=
    fun c r => if c = colOf (rowFin r) then 1 else 0
  have hMN : M * N = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (colOf (rowFin r₂))]
    · simp only [N, ↓reduceIte, mul_one, M, PlacedTensor.flattenCut, PlacedTensor.sharedIndex]
      have hcard_notin : ∃ b : Fin 3, b ∉ A := by
        fin_cases a
        · exact ⟨1, by simp [A]⟩
        · exact ⟨0, by simp [A]⟩
        · exact ⟨0, by simp [A]⟩
      obtain ⟨b, hb⟩ := hcard_notin
      by_cases hr : r₁ = r₂
      · subst hr
        rw [ite_eq_left rfl]
        rw [Finset.sum_eq_single (rowFin r₁)]
        · rw [ite_eq_left]
          intro x _
          by_cases hx : x ∈ A
          · have hxa : x = a := Finset.mem_singleton.mp hx
            subst hxa
            simp [hx, rowFin]
          · simp [hx, colOf]
        · intro k _ hk
          rw [ite_eq_right]
          intro hforall
          apply hk
          have := hforall b (Finset.mem_univ b)
          simp [hb, colOf] at this
          exact Fin.ext this.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hr]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right]
        intro hforall
        apply hr
        apply rowFin.injective
        have ha_eq := hforall a (Finset.mem_univ a)
        have hb_eq := hforall b (Finset.mem_univ b)
        simp [A, rowFin, hb, colOf] at ha_eq hb_eq
        exact Fin.ext (ha_eq.trans hb_eq.symm)
    · intro c _ hc
      simp [N, hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hge : d ≤ M.rank := by
    have h1 : (1 : Matrix ((x : {x : Fin 3 // x ∈ A}) → Fin (n_si x.1))
                          ((x : {x : Fin 3 // x ∈ A}) → Fin (n_si x.1)) ℂ).rank = d := by
      rw [Matrix.rank_one, hcard]
    exact le_trans (le_of_eq h1.symm) (by rw [← hMN]; exact Matrix.rank_mul_le_left M N)
  exact le_antisymm hle hge

private lemma cw_cut_rank_card_one (d : ℕ) (hd : 2 ≤ d) (a : Fin 3) :
    Matrix.rank (PlacedTensor.flattenCut (littleCW d) ({a} : Finset (Fin 3))) = d := by
  let A : Finset (Fin 3) := {a}
  let rowFin : ((x : {x : Fin 3 // x ∈ A}) → Fin d) ≃ Fin d :=
    { toFun := fun r => r ⟨a, Finset.mem_singleton_self a⟩
      invFun := fun k _ => k
      left_inv := fun r => by
        ext x
        have hx : x.1 = a := Finset.mem_singleton.mp x.2
        have hsub : x = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext hx
        rw [hsub]
      right_inv := fun _ => rfl }
  let M := PlacedTensor.flattenCut (littleCW d) A
  have hcard : Fintype.card ((x : {x : Fin 3 // x ∈ A}) → Fin d) = d := by
    rw [Fintype.card_congr rowFin, Fintype.card_fin]
  have hle : M.rank ≤ d := le_trans M.rank_le_card_height (le_of_eq hcard)
  let b : Fin 3 := a + 1
  have hab : b ≠ a := by fin_cases a <;> decide
  let c : Fin 3 := a + 2
  have hac : c ≠ a := by fin_cases a <;> decide
  have hbc : c ≠ b := by fin_cases a <;> decide
  let colOf : Fin d → ((x : {x : Fin 3 // x ∉ A}) → Fin d) := fun k x =>
    if k.val = 0 then ⟨1, hd⟩
    else if x.1 = b then ⟨0, by omega⟩
    else k
  let N : Matrix ((x : {x : Fin 3 // x ∉ A}) → Fin d)
                 ((x : {x : Fin 3 // x ∈ A}) → Fin d) ℂ :=
    fun col r => if col = colOf (rowFin r) then 1 else 0
  have hMN : M * N = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (colOf (rowFin r₂))]
    · simp only [N, ↓reduceIte, mul_one, M, PlacedTensor.flattenCut, littleCW]
      set k1 := rowFin r₁
      set k2 := rowFin r₂
      have hr_eq : (r₁ = r₂) ↔ (k1.val = k2.val) := by
        constructor
        · intro h; subst h; rfl
        · intro h; exact rowFin.injective (Fin.ext h)
      have ha_in : a ∈ A := Finset.mem_singleton_self a
      have hb_notin : b ∉ A := by simp [A, hab]
      have hc_notin : c ∉ A := by simp [A, hac]
      fin_cases a <;> simp_all [A, b, c, rowFin, colOf, k1, k2] <;>
        split_ifs <;> try omega
      all_goals
      · simp_all
    · intro col _ hcol
      simp [N, hcol]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hge : d ≤ M.rank := by
    have h1 : (1 : Matrix ((x : {x : Fin 3 // x ∈ A}) → Fin d)
                          ((x : {x : Fin 3 // x ∈ A}) → Fin d) ℂ).rank = d := by
      rw [Matrix.rank_one, hcard]
    exact le_trans (le_of_eq h1.symm) (by rw [← hMN]; exact Matrix.rank_mul_le_left M N)
  exact le_antisymm hle hge

theorem flattenCut_rank_compl {R : Type*} [Field R] {S : Type*} [Fintype S] [DecidableEq S]
    {n : BondProfile S} (T : PlacedTensor R S n) (A : Finset S) :
    Matrix.rank (PlacedTensor.flattenCut T A) = Matrix.rank (PlacedTensor.flattenCut T Aᶜ) := by
  rw [← Matrix.rank_transpose (PlacedTensor.flattenCut T A)]
  let e1 : ((x : {x : S // x ∈ Aᶜ}) → Fin (n x.1)) ≃ ((x : {x : S // x ∉ A}) → Fin (n x.1)) :=
    { toFun := fun f x => f ⟨x.1, Finset.mem_compl.mpr x.2⟩
      invFun := fun f x => f ⟨x.1, Finset.mem_compl.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : ((x : {x : S // x ∉ Aᶜ}) → Fin (n x.1)) ≃ ((x : {x : S // x ∈ A}) → Fin (n x.1)) :=
    { toFun := fun f x => f ⟨x.1, by simp [x.2]⟩
      invFun := fun f x => f ⟨x.1, by have := x.2; simp at this; exact this⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsub : (Matrix.transpose (PlacedTensor.flattenCut T A)).submatrix e1 e2 =
      PlacedTensor.flattenCut T Aᶜ := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, PlacedTensor.flattenCut]
    congr 1
    ext x
    by_cases hx : x ∈ A
    · have hxc : x ∉ Aᶜ := by simp [hx]
      rw [dite_eq_left hx, dite_eq_right hxc]
      rfl
    · have hxc : x ∈ Aᶜ := by simp [hx]
      rw [dite_eq_right hx, dite_eq_left hxc]
      rfl
  rw [← hsub, Matrix.rank_submatrix]

/-- Every nontrivial bipartite cut of `littleCW d` (`d ≥ 2`) has full matrix rank `d`. -/
theorem cw_cut_rank_eq (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 3))
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) :
    Matrix.rank (PlacedTensor.flattenCut (littleCW d) A) = d := by
  have hcard1 : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hcard3 : A.card < 3 := by
    have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hnu⟩)
    simpa using hlt
  have hcases : A.card = 1 ∨ A.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact cw_cut_rank_card_one d hd a
  · rw [flattenCut_rank_compl]
    have hc1 : Aᶜ.card = 1 := by
      have := Finset.card_compl_add_card A
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    rw [ha]
    exact cw_cut_rank_card_one d hd a

/-- Every nontrivial bipartite cut of `sharedIndex Finset.univ d` (`d ≥ 1`) also has full matrix rank `d`. -/
theorem sharedIndex_cut_rank_eq (d : ℕ) (hd : 0 < d) (A : Finset (Fin 3))
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) :
    Matrix.rank (PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d) A) = d := by
  have hcard1 : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hcard3 : A.card < 3 := by
    have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hnu⟩)
    simpa using hlt
  have hcases : A.card = 1 ∨ A.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact sharedIndex_cut_rank_card_one d hd a
  · rw [flattenCut_rank_compl]
    have hc1 : Aᶜ.card = 1 := by
      have := Finset.card_compl_add_card A
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    rw [ha]
    exact sharedIndex_cut_rank_card_one d hd a

/-- **The `d = 25` Coppersmith–Winograd Crossover:**
On flat `ℝ²` (or any Crofton configuration with equilateral ratio `Δ₃ / L = 3/2`),
strict separation `softRank(littleCW d) < softRank(D_{0,1,2}(d))` holds for every `d ≥ 25`. -/
theorem cw_strict_separation_at_25 {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 3 ↪ X)
    (L : ℝ) (hL : 0 < L)
    (hequil : croftonDist (emb 0) (emb 1) = L ∧
              croftonDist (emb 1) (emb 2) = L ∧
              croftonDist (emb 0) (emb 2) = L)
    (hflat : croftonWidth (Finset.univ.map emb) = (3 / 2 : ℝ) * L)
    (d : ℕ) (hd : 25 ≤ d) :
    softRank sys emb (littleCW d) <
      softRank sys emb (PlacedTensor.sharedIndex Finset.univ d) := by
  obtain ⟨hupper, hshared⟩ := cw_holographic_separation sys emb L hL hequil d (by omega)
  rw [hflat] at hupper hshared
  rw [hshared]
  have hd_real : (25 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpoly : 27 * ((d - 1 : ℕ) : ℝ) ^ 2 < (d : ℝ) ^ 3 := by
    rw [hd1_eq]
    nlinarith [sq_nonneg ((d : ℝ) - 25)]
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    rw [hd1_eq]
    linarith
  have hpos_lhs : 0 < 27 * ((d - 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hlog : Real.logb 2 (27 * ((d - 1 : ℕ) : ℝ) ^ 2) < Real.logb 2 ((d : ℝ) ^ 3) :=
    Real.logb_lt_logb (by norm_num) hpos_lhs hpoly
  have h27 : Real.logb 2 (27 * ((d - 1 : ℕ) : ℝ) ^ 2) =
      3 * Real.logb 2 3 + 2 * Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
    have h27_eq : (27 : ℝ) = 3 ^ 3 := by norm_num
    rw [Real.logb_mul (by norm_num) (sq_pos_of_pos hd1_pos).ne', h27_eq, Real.logb_pow, Real.logb_pow]
    push_cast
    ring
  have hd3 : Real.logb 2 ((d : ℝ) ^ 3) = 3 * Real.logb 2 (d : ℝ) := by
    rw [Real.logb_pow]
    push_cast
    ring
  rw [h27, hd3] at hlog
  have hhalf : (L / 2) * (3 * Real.logb 2 3 + 2 * Real.logb 2 ((d - 1 : ℕ) : ℝ)) <
      (L / 2) * (3 * Real.logb 2 (d : ℝ)) :=
    mul_lt_mul_of_pos_left hlog (by linarith)
  linarith

/-!
## 5. Anti-Vacuity Consistency Witness (`Nonempty (CroftonSpectralSystem TwoPoint)`)

OpenAI Theorem 1.1 defines the exponential potential `φ_S` and its direct-sum additivity only
when `Δ(S) > 0` (`0 < croftonWidth (Finset.univ.map emb)`): on a single-point configuration
`S = {x₀}`, local restriction allows `[1] ∈ ℂ¹` and `[1, 1] ∈ ℂ²` to simulate each other
(`φ([1, 1]) = φ([1]) = 1`), contradicting unguarded `φ([1] ⊕ [1]) = 2`. Guarding `add_dsum`
with `0 < croftonWidth (Finset.univ.map emb)` restores consistency; we prove this unconditionally
inside the Lean kernel by constructing an inhabited `CroftonSpectralSystem` on `TwoPoint := Fin 2`
using bipartite matrix rank.
-/

/-- Canonical two-point metric/Crofton space with a single separating wall of measure `2`. -/
abbrev TwoPoint := Fin 2

instance instCroftonSpaceTwoPoint : CroftonSpace TwoPoint where
  Wall := Unit
  instMeas := inferInstance
  mu := (2 : ℝ≥0∞) • Measure.dirac ()
  side := fun _ x => decide (x = 1)
  cut_finite := fun _ => by
    refine lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_
    simp

theorem twoPoint_croftonWidth_eq (I : Finset TwoPoint) :
    croftonWidth I = if (0 : TwoPoint) ∈ I ∧ (1 : TwoPoint) ∈ I then 1 else 0 := by
  unfold croftonWidth separatingWalls
  change (1 / 2 : ℝ) * (((2 : ℝ≥0∞) • Measure.dirac ())
      {w : Unit | (∃ x ∈ I, decide (x = 1) = false) ∧
        (∃ y ∈ I, decide (y = 1) = true)}).toReal = _
  by_cases h : (0 : TwoPoint) ∈ I ∧ (1 : TwoPoint) ∈ I
  · have hset : {w : Unit | (∃ x ∈ I, decide (x = 1) = false) ∧
        (∃ y ∈ I, decide (y = 1) = true)} = Set.univ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨⟨0, h.1, decide_eq_false (by decide)⟩, ⟨1, h.2, decide_eq_true rfl⟩⟩
    rw [hset]
    simp [h]
  · have hset : {w : Unit | (∃ x ∈ I, decide (x = 1) = false) ∧
        (∃ y ∈ I, decide (y = 1) = true)} = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨x, hxI, hx0⟩, ⟨y, hyI, hy1⟩⟩
      fin_cases x <;> fin_cases y <;> simp_all
    rw [hset]
    simp [h]

lemma twoPoint_emb_pos_iff {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ TwoPoint) :
    0 < croftonWidth (Finset.univ.map emb) ↔
      (∃ x₀ : S, emb x₀ = 0) ∧ (∃ x₁ : S, emb x₁ = 1) := by
  rw [twoPoint_croftonWidth_eq]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by norm_num⟩
  · exact ⟨fun h0 => by linarith, fun h0 => False.elim (h h0)⟩

private lemma exists_full_rank_factorization {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    ∃ (L : Matrix m (Fin A.rank) ℂ) (R : Matrix (Fin A.rank) n ℂ)
      (L' : Matrix (Fin A.rank) m ℂ) (R' : Matrix n (Fin A.rank) ℂ),
      A = L * R ∧ L' * L = 1 ∧ R * R' = 1 := by
  let b : Module.Basis (Fin A.rank) ℂ (LinearMap.range A.mulVecLin) :=
    Module.finBasisOfFinrankEq ℂ (LinearMap.range A.mulVecLin) (Matrix.finrank_range_mulVecLin A)
  let L : Matrix m (Fin A.rank) ℂ := fun i k => (b k).1 i
  let R : Matrix (Fin A.rank) n ℂ := fun k j =>
    b.repr ⟨A.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
  have hAR : A = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum := congrArg (fun v : LinearMap.range A.mulVecLin => v.1 i)
      (b.sum_repr ⟨A.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩)
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul] at hsum
    have hmul : A.mulVecLin (Pi.single j 1) i = A i j := by
      simp [Matrix.mulVec_single]
    rw [← hmul]
    change A.mulVecLin (Pi.single j 1) i = ∑ k, (b k).1 i * R k j
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  let w : Fin A.rank → (n → ℂ) := fun k => Classical.choose (b k).2
  have hw : ∀ k, A.mulVecLin (w k) = (b k).1 := fun k => Classical.choose_spec (b k).2
  let R' : Matrix n (Fin A.rank) ℂ := fun j k => w k j
  have hRR' : R * R' = 1 := by
    have hLRR' : L * (R * R') = L := by
      rw [← Matrix.mul_assoc, ← hAR]
      ext i k
      have hwk := congrFun (hw k) i
      rw [Matrix.mul_apply]
      change (∑ j, A i j * w k j) = (b k).1 i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hwk
    ext k₁ k₂
    have hvec : (∑ k : Fin A.rank, (R * R') k k₂ • b k) = b k₂ := by
      apply Subtype.ext
      ext i
      have hcol := congrFun (congrFun hLRR' i) k₂
      change (L * (R * R')) i k₂ = L i k₂ at hcol
      rw [Matrix.mul_apply] at hcol
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans hcol
    have hrepr := congrArg (fun y => (b.equivFun y) k₁) hvec
    rw [map_sum, Finset.sum_apply] at hrepr
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self,
      mul_ite, mul_one, mul_zero] at hrepr
    have hsum1 : (∑ k : Fin A.rank, if k = k₁ then (R * R') k k₂ else 0) = (R * R') k₁ k₂ :=
      by simp [Finset.sum_ite_eq']
    have hsum2 : (if k₂ = k₁ then (1 : ℂ) else 0) = (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ) k₁ k₂ := by
      rw [Matrix.one_apply]
      simp [eq_comm]
    rw [← hsum1, hrepr, hsum2]
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range A.mulVecLin)
  let ψ : (m → ℂ) →ₗ[ℂ] (Fin A.rank → ℂ) := LinearMap.ofIsCompl hQ b.equivFun.toLinearMap 0
  let L' : Matrix (Fin A.rank) m ℂ := LinearMap.toMatrix' ψ
  have hL'L : L' * L = 1 := by
    ext k₁ k₂
    have hcol : Matrix.mulVec L' (b k₂).1 = ψ (b k₂).1 := by
      simp [L', LinearMap.toMatrix'_mulVec]
    have hψ : ψ (b k₂).1 = Pi.single k₂ 1 := by
      dsimp [ψ]
      rw [LinearMap.ofIsCompl_apply_left hQ (b k₂)]
      ext k
      simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    have hk := congrFun (hcol.trans hψ) k₁
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Matrix.mulVec, dotProduct, L, Pi.single_apply, eq_comm] using hk
  exact ⟨L, R, L', R', hAR, hL'L, hRR'⟩

lemma rank_fromBlocks_diag {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  obtain ⟨LA, RA, LA', RA', hA, hL'A, hR'A⟩ := exists_full_rank_factorization A
  obtain ⟨LB, RB, LB', RB', hB, hL'B, hR'B⟩ := exists_full_rank_factorization B
  have hle : (Matrix.fromBlocks A 0 0 B).rank ≤ A.rank + B.rank := by
    have hfac : Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks LA 0 0 LB * Matrix.fromBlocks RA 0 0 RB := by
      rw [Matrix.fromBlocks_multiply]
      simp [← hA, ← hB]
    rw [hfac]
    calc
      (Matrix.fromBlocks LA 0 0 LB * Matrix.fromBlocks RA 0 0 RB).rank
          ≤ (Matrix.fromBlocks LA 0 0 LB).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin A.rank ⊕ Fin B.rank) := Matrix.rank_le_card_width _
      _ = A.rank + B.rank := by simp
  have hge : A.rank + B.rank ≤ (Matrix.fromBlocks A 0 0 B).rank := by
    have hid : Matrix.fromBlocks LA' 0 0 LB' * Matrix.fromBlocks A 0 0 B *
        Matrix.fromBlocks RA' 0 0 RB' = (1 : Matrix (Fin A.rank ⊕ Fin B.rank) _ ℂ) := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have h1 : LA' * A * RA' = 1 := by
        calc
          LA' * A * RA' = LA' * (LA * RA) * RA' := congrArg (fun M => LA' * M * RA') hA
          _ = (LA' * LA) * (RA * RA') := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hL'A, hR'A, Matrix.mul_one]
      have h2 : LB' * B * RB' = 1 := by
        calc
          LB' * B * RB' = LB' * (LB * RB) * RB' := congrArg (fun M => LB' * M * RB') hB
          _ = (LB' * LB) * (RB * RB') := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hL'B, hR'B, Matrix.mul_one]
      simp [h1, h2, Matrix.fromBlocks_one]
    calc
      A.rank + B.rank = Fintype.card (Fin A.rank ⊕ Fin B.rank) := by simp
      _ = (1 : Matrix (Fin A.rank ⊕ Fin B.rank) _ ℂ).rank := Matrix.rank_one.symm
      _ = (Matrix.fromBlocks LA' 0 0 LB' * Matrix.fromBlocks A 0 0 B *
          Matrix.fromBlocks RA' 0 0 RB').rank := by rw [hid]
      _ ≤ (Matrix.fromBlocks LA' 0 0 LB' * Matrix.fromBlocks A 0 0 B).rank :=
        Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.fromBlocks A 0 0 B).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

lemma rank_kron_mul {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (Matrix.kroneckerMap (· * ·) A B).rank = A.rank * B.rank := by
  open scoped Kronecker in
  obtain ⟨LA, RA, LA', RA', hA, hL'A, hR'A⟩ := exists_full_rank_factorization A
  obtain ⟨LB, RB, LB', RB', hB, hL'B, hR'B⟩ := exists_full_rank_factorization B
  have hle : (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
    have hfac : A ⊗ₖ B = (LA ⊗ₖ LB) * (RA ⊗ₖ RB) := by
      rw [← Matrix.mul_kronecker_mul]
      exact congrArg₂ (· ⊗ₖ ·) hA hB
    rw [hfac]
    calc
      ((LA ⊗ₖ LB) * (RA ⊗ₖ RB)).rank ≤ (LA ⊗ₖ LB).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := Matrix.rank_le_card_width _
      _ = A.rank * B.rank := by simp
  have hge : A.rank * B.rank ≤ (A ⊗ₖ B).rank := by
    have hid : (LA' ⊗ₖ LB') * (A ⊗ₖ B) * (RA' ⊗ₖ RB') =
        (1 : Matrix (Fin A.rank × Fin B.rank) _ ℂ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have h1 : LA' * A * RA' = 1 := by
        calc
          LA' * A * RA' = LA' * (LA * RA) * RA' := congrArg (fun M => LA' * M * RA') hA
          _ = (LA' * LA) * (RA * RA') := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hL'A, hR'A, Matrix.mul_one]
      have h2 : LB' * B * RB' = 1 := by
        calc
          LB' * B * RB' = LB' * (LB * RB) * RB' := congrArg (fun M => LB' * M * RB') hB
          _ = (LB' * LB) * (RB * RB') := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hL'B, hR'B, Matrix.mul_one]
      rw [h1, h2, Matrix.one_kronecker_one]
    calc
      A.rank * B.rank = Fintype.card (Fin A.rank × Fin B.rank) := by simp
      _ = (1 : Matrix (Fin A.rank × Fin B.rank) _ ℂ).rank := Matrix.rank_one.symm
      _ = ((LA' ⊗ₖ LB') * (A ⊗ₖ B) * (RA' ⊗ₖ RB')).rank := by rw [hid]
      _ ≤ ((LA' ⊗ₖ LB') * (A ⊗ₖ B)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (A ⊗ₖ B).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

def twoPointPairIdxEquiv {S : Type*} [DecidableEq S]
    (x₀ x₁ : S) (hne : x₀ ≠ x₁) (hcov : ∀ x : S, x = x₀ ∨ x = x₁)
    (n : BondProfile S) :
    ((x : S) → Fin (n x)) ≃ Fin (n x₀) × Fin (n x₁) where
  toFun idx := (idx x₀, idx x₁)
  invFun p x := if hx : x = x₀ then hx ▸ p.1 else (hcov x |>.resolve_left hx) ▸ p.2
  left_inv idx := by
    ext x
    by_cases hx : x = x₀
    · subst hx; simp
    · have hx1 : x = x₁ := (hcov x).resolve_left hx
      subst hx1; simp [hne.symm]
  right_inv p := by
    ext <;> simp [hne.symm]

private lemma twoPointPairIdxEquiv_symm_x0 {S : Type*} [DecidableEq S]
    (x₀ x₁ : S) (hne : x₀ ≠ x₁) (hcov : ∀ x : S, x = x₀ ∨ x = x₁)
    (n : BondProfile S) (a : Fin (n x₀)) (b : Fin (n x₁)) :
    (twoPointPairIdxEquiv x₀ x₁ hne hcov n).symm (a, b) x₀ = a := by
  simp [twoPointPairIdxEquiv]

private lemma twoPointPairIdxEquiv_symm_x1 {S : Type*} [DecidableEq S]
    (x₀ x₁ : S) (hne : x₀ ≠ x₁) (hcov : ∀ x : S, x = x₀ ∨ x = x₁)
    (n : BondProfile S) (a : Fin (n x₀)) (b : Fin (n x₁)) :
    (twoPointPairIdxEquiv x₀ x₁ hne hcov n).symm (a, b) x₁ = b := by
  simp [twoPointPairIdxEquiv, hne.symm]

def twoPointToMat {S : Type*} [DecidableEq S]
    (x₀ x₁ : S) (hne : x₀ ≠ x₁) (hcov : ∀ x : S, x = x₀ ∨ x = x₁)
    {n : BondProfile S} (T : PlacedTensor ℂ S n) :
    Matrix (Fin (n x₀)) (Fin (n x₁)) ℂ :=
  fun i j => T ((twoPointPairIdxEquiv x₀ x₁ hne hcov n).symm (i, j))

private lemma twoPointToMat_restrict {S : Type*} [Fintype S] [DecidableEq S]
    (x₀ x₁ : S) (hne : x₀ ≠ x₁) (hcov : ∀ x : S, x = x₀ ∨ x = x₁)
    {n m : BondProfile S}
    (f : ∀ x : S, Matrix (Fin (m x)) (Fin (n x)) ℂ) (T : PlacedTensor ℂ S n) :
    twoPointToMat x₀ x₁ hne hcov (PlacedTensor.restrict f T) =
      f x₀ * twoPointToMat x₀ x₁ hne hcov T * (f x₁).transpose := by
  have huniv : (Finset.univ : Finset S) = {x₀, x₁} := by
    ext x
    simp [hcov x]
  ext i₀ i₁
  simp only [twoPointToMat, PlacedTensor.restrict]
  let e := twoPointPairIdxEquiv x₀ x₁ hne hcov n
  let em := twoPointPairIdxEquiv x₀ x₁ hne hcov m
  have hp0 : (em.symm (i₀, i₁)) x₀ = i₀ := by simp [em, twoPointPairIdxEquiv]
  have hp1 : (em.symm (i₀, i₁)) x₁ = i₁ := by simp [em, twoPointPairIdxEquiv, hne.symm]
  have hsum : (∑ i : (x : S) → Fin (n x),
      (∏ x : S, f x ((twoPointPairIdxEquiv x₀ x₁ hne hcov m).symm (i₀, i₁) x) (i x)) * T i) =
      ∑ ab : Fin (n x₀) × Fin (n x₁), (f x₀ i₀ ab.1 * f x₁ i₁ ab.2) * T (e.symm ab) := by
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    have hp0' : (twoPointPairIdxEquiv x₀ x₁ hne hcov m).symm (i₀, i₁) x₀ = i₀ := hp0
    have hp1' : (twoPointPairIdxEquiv x₀ x₁ hne hcov m).symm (i₀, i₁) x₁ = i₁ := hp1
    rw [huniv, Finset.prod_pair hne, hp0', hp1']
    change (f x₀ i₀ (i x₀) * f x₁ i₁ (i x₁)) * T i =
      (f x₀ i₀ (e i).1 * f x₁ i₁ (e i).2) * T (e.symm (e i))
    congr 2
    exact (e.symm_apply_apply i).symm
  rw [hsum, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  dsimp [twoPointToMat, e]
  ring

private lemma rank_const_one_col {a : ℕ} (ha : 0 < a) (c : ℂ) (hc : c ≠ 0) :
    Matrix.rank (fun (_ : Fin a) (_ : Fin 1) => c) = 1 := by
  have : NeZero a := ⟨ha.ne'⟩
  let M : Matrix (Fin a) (Fin 1) ℂ := fun _ _ => c
  have hle : M.rank ≤ 1 := by simpa using Matrix.rank_le_card_width M
  let L' : Matrix (Fin 1) (Fin a) ℂ := fun _ i => if i = 0 then c⁻¹ else 0
  have hid : L' * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
    simp [L', M, hc, Fin.eq_zero]
  have hge : 1 ≤ M.rank := by
    calc
      1 = Fintype.card (Fin 1) := by simp
      _ = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := Matrix.rank_one.symm
      _ = (L' * M).rank := by rw [hid]
      _ ≤ M.rank := Matrix.rank_mul_le_right L' M
  exact le_antisymm hle hge

private lemma rank_const_one_row {a : ℕ} (ha : 0 < a) (c : ℂ) (hc : c ≠ 0) :
    Matrix.rank (fun (_ : Fin 1) (_ : Fin a) => c) = 1 := by
  let M : Matrix (Fin 1) (Fin a) ℂ := fun _ _ => c
  change M.rank = 1
  have hcol : M.transpose.rank = 1 := rank_const_one_col ha c hc
  rw [← Matrix.rank_transpose]
  exact hcol

lemma twoPoint_cov {S : Type*} [DecidableEq S]
    (emb : S ↪ TwoPoint) (x₀ x₁ : S) (hx₀ : emb x₀ = 0) (hx₁ : emb x₁ = 1) (x : S) :
    x = x₀ ∨ x = x₁ := by
  have h : emb x = 0 ∨ emb x = 1 := by generalize emb x = y; fin_cases y <;> simp
  rcases h with h0 | h1
  · exact Or.inl (emb.injective (h0.trans hx₀.symm))
  · exact Or.inr (emb.injective (h1.trans hx₁.symm))

/-- Explicit bipartite matrix-rank inhabitant of `CroftonSpectralSystem TwoPoint`. -/
def twoPointSpectralSystem : CroftonSpectralSystem TwoPoint := by
  classical
  exact {
    phi := fun emb n T =>
      if h : 0 < croftonWidth (Finset.univ.map emb) then
        let ex := (twoPoint_emb_pos_iff emb).mp h
        let x₀ := Classical.choose ex.1
        let x₁ := Classical.choose ex.2
        have hx₀ : emb x₀ = 0 := Classical.choose_spec ex.1
        have hx₁ : emb x₁ = 1 := Classical.choose_spec ex.2
        have hne : x₀ ≠ x₁ := fun h01 => by
          have : (0 : TwoPoint) = 1 := by rw [← hx₀, ← hx₁, h01]
          exact absurd this (by decide)
        have hcov : ∀ x, x = x₀ ∨ x = x₁ := twoPoint_cov emb x₀ x₁ hx₀ hx₁
        ((twoPointToMat x₀ x₁ hne hcov T).rank : ℝ)
      else
        if T = 0 then 0 else 1
    phi_nonneg := by
      intro S _ _ emb n T
      by_cases h : 0 < croftonWidth (Finset.univ.map emb)
      · simp only [dite_eq_left h]; positivity
      · simp only [dite_eq_right h]; split_ifs <;> norm_num
    phi_zero := by
      intro S _ _ emb n
      by_cases h : 0 < croftonWidth (Finset.univ.map emb)
      · simp only [dite_eq_left h]
        have hz : ∀ x₀ x₁ hne hcov,
            twoPointToMat x₀ x₁ hne hcov (0 : PlacedTensor ℂ S n) = 0 :=
          fun _ _ _ _ => by ext i j; rfl
        rw [hz, Matrix.rank_zero, Nat.cast_zero]
      · simp [dite_eq_right h]
    mono_restrict := by
      intro S _ _ emb n m f T
      by_cases h : 0 < croftonWidth (Finset.univ.map emb)
      · simp only [dite_eq_left h]
        norm_cast
        rw [twoPointToMat_restrict]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      · simp only [dite_eq_right h]
        by_cases hT : T = 0
        · subst hT
          have h0 : PlacedTensor.restrict f (0 : PlacedTensor ℂ S n) = 0 := by
            ext j; simp [PlacedTensor.restrict]
          simp [h0]
        · split_ifs <;> norm_num
    mul_tprod := by
      intro S _ _ emb n₁ n₂ T₁ T₂
      by_cases h : 0 < croftonWidth (Finset.univ.map emb)
      · simp only [dite_eq_left h]
        norm_cast
        set ex := (twoPoint_emb_pos_iff emb).mp h
        set x₀ := Classical.choose ex.1
        set x₁ := Classical.choose ex.2
        have hx₀ : emb x₀ = 0 := Classical.choose_spec ex.1
        have hx₁ : emb x₁ = 1 := Classical.choose_spec ex.2
        have hne : x₀ ≠ x₁ := fun h01 => by
          have : (0 : TwoPoint) = 1 := by rw [← hx₀, ← hx₁, h01]
          exact absurd this (by decide)
        have hcov : ∀ x, x = x₀ ∨ x = x₁ := twoPoint_cov emb x₀ x₁ hx₀ hx₁
        have hre : twoPointToMat x₀ x₁ hne hcov (PlacedTensor.tprod T₁ T₂) =
            Matrix.reindex finProdFinEquiv finProdFinEquiv
              (Matrix.kroneckerMap (· * ·)
                (twoPointToMat x₀ x₁ hne hcov T₁) (twoPointToMat x₀ x₁ hne hcov T₂)) := by
          ext i j
          simp only [twoPointToMat, PlacedTensor.tprod, Matrix.reindex_apply,
            Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
          have h0 : (twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x * n₂ x)).symm (i, j) x₀ = i := by
            simp [twoPointPairIdxEquiv]
          have h1 : (twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x * n₂ x)).symm (i, j) x₁ = j := by
            simp [twoPointPairIdxEquiv, hne.symm]
          have he₁ : (twoPointPairIdxEquiv x₀ x₁ hne hcov n₁).symm
              ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm j).1) =
              fun x => (finProdFinEquiv.symm
                ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x * n₂ x)).symm (i, j) x)).1 := by
            ext x
            rcases hcov x with rfl | rfl <;> simp [twoPointPairIdxEquiv, hne.symm]
          have he₂ : (twoPointPairIdxEquiv x₀ x₁ hne hcov n₂).symm
              ((finProdFinEquiv.symm i).2, (finProdFinEquiv.symm j).2) =
              fun x => (finProdFinEquiv.symm
                ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x * n₂ x)).symm (i, j) x)).2 := by
            ext x
            rcases hcov x with rfl | rfl <;> simp [twoPointPairIdxEquiv, hne.symm]
          rw [← he₁, ← he₂]
        rw [hre, Matrix.rank_reindex, rank_kron_mul]
      · simp only [dite_eq_right h]
        have hzero : PlacedTensor.tprod T₁ T₂ = 0 ↔ T₁ = 0 ∨ T₂ = 0 := by
          constructor
          · intro hp
            by_contra hne
            push Not at hne
            have hT₁ : ∃ idx₁, T₁ idx₁ ≠ 0 := by
              by_contra h0; apply hne.1; ext idx₁; by_contra hc; exact h0 ⟨idx₁, hc⟩
            have hT₂ : ∃ idx₂, T₂ idx₂ ≠ 0 := by
              by_contra h0; apply hne.2; ext idx₂; by_contra hc; exact h0 ⟨idx₂, hc⟩
            obtain ⟨idx₁, h1⟩ := hT₁
            obtain ⟨idx₂, h2⟩ := hT₂
            have hp0 := congrFun hp (fun x => finProdFinEquiv (idx₁ x, idx₂ x))
            simp only [PlacedTensor.tprod, Equiv.symm_apply_apply, Pi.zero_apply] at hp0
            exact mul_ne_zero h1 h2 hp0
          · rintro (rfl | rfl) <;> ext idx <;> simp [PlacedTensor.tprod]
        by_cases h1 : T₁ = 0 <;> by_cases h2 : T₂ = 0
        · subst h1; subst h2
          simp [show PlacedTensor.tprod (0 : PlacedTensor ℂ S n₁) (0 : PlacedTensor ℂ S n₂) = 0 by
            ext idx; simp [PlacedTensor.tprod]]
        · subst h1
          simp [h2, show PlacedTensor.tprod (0 : PlacedTensor ℂ S n₁) T₂ = 0 by
            ext idx; simp [PlacedTensor.tprod]]
        · subst h2
          simp [h1, show PlacedTensor.tprod T₁ (0 : PlacedTensor ℂ S n₂) = 0 by
            ext idx; simp [PlacedTensor.tprod]]
        · have hnz : PlacedTensor.tprod T₁ T₂ ≠ 0 := by
            intro hc
            rcases hzero.mp hc with h' | h'
            · exact h1 h'
            · exact h2 h'
          simp [h1, h2, hnz]
    add_dsum := by
      intro S _ _ emb n₁ n₂ T₁ T₂ h
      simp only [dite_eq_left h]
      norm_cast
      set ex := (twoPoint_emb_pos_iff emb).mp h
      set x₀ := Classical.choose ex.1
      set x₁ := Classical.choose ex.2
      have hx₀ : emb x₀ = 0 := Classical.choose_spec ex.1
      have hx₁ : emb x₁ = 1 := Classical.choose_spec ex.2
      have hne : x₀ ≠ x₁ := fun h01 => by
        have : (0 : TwoPoint) = 1 := by rw [← hx₀, ← hx₁, h01]
        exact absurd this (by decide)
      have hcov : ∀ x, x = x₀ ∨ x = x₁ := twoPoint_cov emb x₀ x₁ hx₀ hx₁
      have hre : twoPointToMat x₀ x₁ hne hcov (PlacedTensor.dsum T₁ T₂) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (twoPointToMat x₀ x₁ hne hcov T₁) 0 0
              (twoPointToMat x₀ x₁ hne hcov T₂)) := by
        ext i j
        simp only [twoPointToMat, PlacedTensor.dsum, Matrix.reindex_apply, Matrix.submatrix_apply]
        obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
        obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
        simp only [Equiv.symm_apply_apply]
        rcases si with a | a <;> rcases sj with b | b
        · have hall : ∀ x, ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x + n₂ x)).symm
              (finSumFinEquiv (Sum.inl a), finSumFinEquiv (Sum.inl b)) x : ℕ) < n₁ x := fun x => by
            rcases hcov x with rfl | rfl <;> simp [twoPointPairIdxEquiv, hne.symm, a.isLt, b.isLt]
          rw [dite_eq_left hall]
          simp only [Matrix.fromBlocks_apply₁₁]
          congr 1
          ext x
          rcases hcov x with rfl | rfl <;> simp [twoPointPairIdxEquiv, hne.symm]
        · have hn1 : ¬ ∀ x, ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x + n₂ x)).symm
              (finSumFinEquiv (Sum.inl a), finSumFinEquiv (Sum.inr b)) x : ℕ) < n₁ x := fun hc => by
            have := hc x₁
            simp [twoPointPairIdxEquiv, hne.symm] at this
          have hn2 : ¬ ∀ x, n₁ x ≤ ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x + n₂ x)).symm
              (finSumFinEquiv (Sum.inl a), finSumFinEquiv (Sum.inr b)) x : ℕ) := fun hc => by
            have := hc x₀
            simp [twoPointPairIdxEquiv] at this
            omega
          rw [dite_eq_right hn1, dite_eq_right hn2]
          simp
        · have hn1 : ¬ ∀ x, ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x + n₂ x)).symm
              (finSumFinEquiv (Sum.inr a), finSumFinEquiv (Sum.inl b)) x : ℕ) < n₁ x := fun hc => by
            have := hc x₀
            simp [twoPointPairIdxEquiv] at this
          have hn2 : ¬ ∀ x, n₁ x ≤ ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x + n₂ x)).symm
              (finSumFinEquiv (Sum.inr a), finSumFinEquiv (Sum.inl b)) x : ℕ) := fun hc => by
            have := hc x₁
            simp [twoPointPairIdxEquiv, hne.symm] at this
            omega
          rw [dite_eq_right hn1, dite_eq_right hn2]
          simp
        · have hn1 : ¬ ∀ x, ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x + n₂ x)).symm
              (finSumFinEquiv (Sum.inr a), finSumFinEquiv (Sum.inr b)) x : ℕ) < n₁ x := fun hc => by
            have := hc x₀
            simp [twoPointPairIdxEquiv] at this
          have hall : ∀ x, n₁ x ≤ ((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => n₁ x + n₂ x)).symm
              (finSumFinEquiv (Sum.inr a), finSumFinEquiv (Sum.inr b)) x : ℕ) := fun x => by
            rcases hcov x with rfl | rfl <;> simp [twoPointPairIdxEquiv, hne.symm]
          rw [dite_eq_right hn1, dite_eq_left hall]
          simp only [Matrix.fromBlocks_apply₂₂]
          congr 1
          ext x
          rcases hcov x with rfl | rfl <;> simp [twoPointPairIdxEquiv, hne.symm]
      rw [hre, Matrix.rank_reindex, rank_fromBlocks_diag]
    calib_shared := by
      intro S _ _ emb I d hd h
      simp only [dite_eq_left h]
      set ex := (twoPoint_emb_pos_iff emb).mp h
      set x₀ := Classical.choose ex.1
      set x₁ := Classical.choose ex.2
      have hx₀ : emb x₀ = 0 := Classical.choose_spec ex.1
      have hx₁ : emb x₁ = 1 := Classical.choose_spec ex.2
      have hne : x₀ ≠ x₁ := fun h01 => by
        have : (0 : TwoPoint) = 1 := by rw [← hx₀, ← hx₁, h01]
        exact absurd this (by decide)
      have hcov : ∀ x, x = x₀ ∨ x = x₁ := twoPoint_cov emb x₀ x₁ hx₀ hx₁
      have hΔuniv : croftonWidth (Finset.univ.map emb) = 1 := by
        rw [twoPoint_croftonWidth_eq, ite_eq_left]
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
      have hΔI : croftonWidth (I.map emb) =
          if x₀ ∈ I ∧ x₁ ∈ I then 1 else 0 := by
        rw [twoPoint_croftonWidth_eq]
        have h0 : (0 : TwoPoint) ∈ I.map emb ↔ x₀ ∈ I := by
          simp only [Finset.mem_map]
          exact ⟨fun ⟨x, hx, hfx⟩ => emb.injective (hfx.trans hx₀.symm) ▸ hx,
            fun hx => ⟨x₀, hx, hx₀⟩⟩
        have h1 : (1 : TwoPoint) ∈ I.map emb ↔ x₁ ∈ I := by
          simp only [Finset.mem_map]
          exact ⟨fun ⟨x, hx, hfx⟩ => emb.injective (hfx.trans hx₁.symm) ▸ hx,
            fun hx => ⟨x₁, hx, hx₁⟩⟩
        simp [h0, h1]
      conv_rhs => rw [hΔuniv, hΔI]
      by_cases hx0 : x₀ ∈ I <;> by_cases hx1 : x₁ ∈ I
      · have hpos : croftonWidth (I.map emb) = 1 := by simp [hΔI, hx0, hx1]
        have heq_w : (if x₀ ∈ I ∧ x₁ ∈ I then (1 : ℝ) else 0) / 1 = 1 := by simp [hx0, hx1]
        rw [heq_w, Real.rpow_one]
        let e₀ : Fin (if x₀ ∈ I then d else 1) ≃ Fin d := finCongr (ite_eq_left hx0)
        let e₁ : Fin (if x₁ ∈ I then d else 1) ≃ Fin d := finCongr (ite_eq_left hx1)
        have hmat : Matrix.reindex e₀ e₁
            (twoPointToMat x₀ x₁ hne hcov (PlacedTensor.sharedIndex (R := ℂ) I d)) =
            (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, twoPointToMat,
            PlacedTensor.sharedIndex, Matrix.one_apply]
          have hcond : ∀ k : Fin d,
              (∀ x, x ∈ I →
                (((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => if x ∈ I then d else 1)).symm (e₀.symm i, e₁.symm j) x).val) =
                  k.val) ↔ (k = i ∧ k = j) := by
            intro k
            constructor
            · intro hf
              have h0 := hf x₀ hx0
              have h1 := hf x₁ hx1
              rw [twoPointPairIdxEquiv_symm_x0] at h0
              rw [twoPointPairIdxEquiv_symm_x1] at h1
              simp only [e₀, e₁, finCongr_symm_apply, Fin.val_cast] at h0 h1
              exact ⟨Fin.ext h0.symm, Fin.ext h1.symm⟩
            · rintro ⟨rfl, hij⟩ x hxI
              rcases hcov x with rfl | rfl
              · simp [twoPointPairIdxEquiv, e₀]
              · simp [twoPointPairIdxEquiv, hne.symm, e₁, hij]
          simp_rw [hcond]
          by_cases hij : i = j
          · subst hij; simp
          · have hnone : ∀ k : Fin d, ¬ (k = i ∧ k = j) := by rintro k ⟨rfl, h⟩; exact hij h
            simp [hij, hnone]
        have hrank : (twoPointToMat x₀ x₁ hne hcov
            (PlacedTensor.sharedIndex (R := ℂ) I d)).rank = d := by
          rw [← Matrix.rank_reindex e₀ e₁, hmat, Matrix.rank_one, Fintype.card_fin]
        rw [hrank]
      · have heq_w : (if x₀ ∈ I ∧ x₁ ∈ I then (1 : ℝ) else 0) / 1 = 0 := by simp [hx0, hx1]
        rw [heq_w, Real.rpow_zero]
        let e₀ : Fin (if x₀ ∈ I then d else 1) ≃ Fin d := finCongr (ite_eq_left hx0)
        let e₁ : Fin (if x₁ ∈ I then d else 1) ≃ Fin 1 := finCongr (ite_eq_right hx1)
        have hmat : Matrix.reindex e₀ e₁
            (twoPointToMat x₀ x₁ hne hcov (PlacedTensor.sharedIndex (R := ℂ) I d)) =
            fun (_ : Fin d) (_ : Fin 1) => (1 : ℂ) := by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, twoPointToMat,
            PlacedTensor.sharedIndex]
          have hcond : ∀ k : Fin d,
              (∀ x, x ∈ I →
                (((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => if x ∈ I then d else 1)).symm (e₀.symm i, e₁.symm j) x).val) =
                  k.val) ↔ k = i := by
            intro k
            constructor
            · intro hf
              have h0 := hf x₀ hx0
              rw [twoPointPairIdxEquiv_symm_x0] at h0
              simp only [e₀, finCongr_symm_apply, Fin.val_cast] at h0
              exact Fin.ext h0.symm
            · rintro rfl x hxI
              rcases hcov x with rfl | rfl
              · simp [twoPointPairIdxEquiv, e₀]
              · exact absurd hxI hx1
          simp_rw [hcond]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hrank : (twoPointToMat x₀ x₁ hne hcov
            (PlacedTensor.sharedIndex (R := ℂ) I d)).rank = 1 := by
          rw [← Matrix.rank_reindex e₀ e₁, hmat]
          exact rank_const_one_col hd 1 one_ne_zero
        rw [hrank, Nat.cast_one]
      · have heq_w : (if x₀ ∈ I ∧ x₁ ∈ I then (1 : ℝ) else 0) / 1 = 0 := by simp [hx0, hx1]
        rw [heq_w, Real.rpow_zero]
        let e₀ : Fin (if x₀ ∈ I then d else 1) ≃ Fin 1 := finCongr (ite_eq_right hx0)
        let e₁ : Fin (if x₁ ∈ I then d else 1) ≃ Fin d := finCongr (ite_eq_left hx1)
        have hmat : Matrix.reindex e₀ e₁
            (twoPointToMat x₀ x₁ hne hcov (PlacedTensor.sharedIndex (R := ℂ) I d)) =
            fun (_ : Fin 1) (_ : Fin d) => (1 : ℂ) := by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, twoPointToMat,
            PlacedTensor.sharedIndex]
          have hcond : ∀ k : Fin d,
              (∀ x, x ∈ I →
                (((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => if x ∈ I then d else 1)).symm (e₀.symm i, e₁.symm j) x).val) =
                  k.val) ↔ k = j := by
            intro k
            constructor
            · intro hf
              have h1 := hf x₁ hx1
              rw [twoPointPairIdxEquiv_symm_x1] at h1
              simp only [e₁, finCongr_symm_apply, Fin.val_cast] at h1
              exact Fin.ext h1.symm
            · rintro rfl x hxI
              rcases hcov x with rfl | rfl
              · exact absurd hxI hx0
              · simp [twoPointPairIdxEquiv, hne.symm, e₁]
          simp_rw [hcond]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hrank : (twoPointToMat x₀ x₁ hne hcov
            (PlacedTensor.sharedIndex (R := ℂ) I d)).rank = 1 := by
          rw [← Matrix.rank_reindex e₀ e₁, hmat]
          exact rank_const_one_row hd 1 one_ne_zero
        rw [hrank, Nat.cast_one]
      · have heq_w : (if x₀ ∈ I ∧ x₁ ∈ I then (1 : ℝ) else 0) / 1 = 0 := by simp [hx0, hx1]
        rw [heq_w, Real.rpow_zero]
        let e₀ : Fin (if x₀ ∈ I then d else 1) ≃ Fin 1 := finCongr (ite_eq_right hx0)
        let e₁ : Fin (if x₁ ∈ I then d else 1) ≃ Fin 1 := finCongr (ite_eq_right hx1)
        have hmat : Matrix.reindex e₀ e₁
            (twoPointToMat x₀ x₁ hne hcov (PlacedTensor.sharedIndex (R := ℂ) I d)) =
            fun (_ : Fin 1) (_ : Fin 1) => (d : ℂ) := by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, twoPointToMat,
            PlacedTensor.sharedIndex]
          have hcond : ∀ k : Fin d,
              (∀ x, x ∈ I →
                (((twoPointPairIdxEquiv x₀ x₁ hne hcov (fun x => if x ∈ I then d else 1)).symm (e₀.symm i, e₁.symm j) x).val) =
                  k.val) ↔ True := fun k => iff_true_intro fun x hxI => by
            rcases hcov x with rfl | rfl
            · exact absurd hxI hx0
            · exact absurd hxI hx1
          simp only [hcond, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
        have hrank : (twoPointToMat x₀ x₁ hne hcov
            (PlacedTensor.sharedIndex (R := ℂ) I d)).rank = 1 := by
          rw [← Matrix.rank_reindex e₀ e₁, hmat]
          exact rank_const_one_col Nat.one_pos (d : ℂ) (Nat.cast_ne_zero.mpr hd.ne')
        rw [hrank, Nat.cast_one]
  }

/-- **Anti-Vacuity Consistency Witness:**
`CroftonSpectralSystem TwoPoint` is constructively inhabited in the Lean kernel (modulo zero
custom rules), proving that the gated `CroftonSpectralSystem` laws are mutually consistent. -/
theorem nonempty_twoPoint_croftonSpectralSystem :
    Nonempty (CroftonSpectralSystem TwoPoint) :=
  ⟨twoPointSpectralSystem⟩

private lemma twoPointToMat_rank_eq_flattenCut (n : BondProfile TwoPoint)
    (T : PlacedTensor ℂ TwoPoint n) (x₀ x₁ : TwoPoint)
    (hx₀ : x₀ = 0) (hx₁ : x₁ = 1) (hne : x₀ ≠ x₁)
    (hcov : ∀ x : TwoPoint, x = x₀ ∨ x = x₁) :
    (twoPointToMat x₀ x₁ hne hcov T).rank =
      (PlacedTensor.flattenCut T ({0} : Finset TwoPoint)).rank := by
  subst hx₀ hx₁
  let rEq : Fin (n 0) ≃ ((x : {x : TwoPoint // x ∈ ({0} : Finset TwoPoint)}) → Fin (n x.1)) :=
    { toFun := fun i x => Fin.cast (by rw [Finset.mem_singleton.mp x.2]) i
      invFun := fun f => f ⟨0, Finset.mem_singleton_self 0⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by
        ext ⟨xv, hxv⟩
        have h0 : xv = 0 := Finset.mem_singleton.mp hxv
        subst h0
        rfl }
  let cEq : Fin (n 1) ≃ ((x : {x : TwoPoint // x ∉ ({0} : Finset TwoPoint)}) → Fin (n x.1)) :=
    { toFun := fun j x =>
        have h1 : x.1 = 1 := by
          rcases x with ⟨xv, hxv⟩
          have hne0 : xv ≠ 0 := Finset.mem_singleton.not.mp hxv
          fin_cases xv <;> simp_all
        Fin.cast (by rw [h1]) j
      invFun := fun f => f ⟨1, by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by
        ext ⟨xv, hxv⟩
        have hne0 : xv ≠ 0 := Finset.mem_singleton.not.mp hxv
        have h1 : xv = 1 := by fin_cases xv <;> simp_all
        subst h1
        rfl }
  have hmat : twoPointToMat 0 1 hne hcov T =
      Matrix.reindex rEq.symm cEq.symm (PlacedTensor.flattenCut T ({0} : Finset TwoPoint)) := by
    ext i j
    simp only [twoPointToMat, Matrix.reindex_apply, Matrix.submatrix_apply, PlacedTensor.flattenCut,
      Equiv.symm_symm]
    congr 1
    ext x
    fin_cases x
    · simp [twoPointPairIdxEquiv, rEq]
    · simp [twoPointPairIdxEquiv, cEq]
  rw [hmat, Matrix.rank_reindex]

/-- On the identity embedding `Function.Embedding.refl TwoPoint`, `twoPointSpectralSystem.phi`
equals the exact bipartite matrix rank of `flattenCut T {0}`. -/
theorem twoPointSpectralSystem_phi_refl (n : BondProfile TwoPoint)
    (T : PlacedTensor ℂ TwoPoint n) :
    twoPointSpectralSystem.phi (Function.Embedding.refl TwoPoint) n T =
      ((PlacedTensor.flattenCut T ({0} : Finset TwoPoint)).rank : ℝ) := by
  classical
  have hpos : 0 < croftonWidth (Finset.univ.map (Function.Embedding.refl TwoPoint)) := by
    have huniv : Finset.univ.map (Function.Embedding.refl TwoPoint) = Finset.univ := by
      ext x; simp
    rw [huniv, twoPoint_croftonWidth_eq]
    simp
  dsimp [twoPointSpectralSystem]
  rw [dite_eq_left hpos]
  let ex := (twoPoint_emb_pos_iff (Function.Embedding.refl TwoPoint)).mp hpos
  let x₀ := Classical.choose ex.1
  let x₁ := Classical.choose ex.2
  have hx₀ : x₀ = 0 := Classical.choose_spec ex.1
  have hx₁ : x₁ = 1 := Classical.choose_spec ex.2
  have hne : x₀ ≠ x₁ := fun h01 => by
    have : (0 : TwoPoint) = 1 := by rw [← hx₀, ← hx₁, h01]
    exact absurd this (by decide)
  have hcov : ∀ x, x = x₀ ∨ x = x₁ := twoPoint_cov (Function.Embedding.refl TwoPoint) x₀ x₁ hx₀ hx₁
  exact_mod_cast twoPointToMat_rank_eq_flattenCut n T x₀ x₁ hx₀ hx₁ hne hcov

/-!
## 7. Complete Bipartite Cut-Rank Equivalence & Impossibility on `Fin 3`
Across *every* bipartite cut `A : Finset (Fin 3)` (including `∅` and `Finset.univ`),
`littleCW d` (`d ≥ 2`) has the exact same matrix flattening rank as `sharedIndex Finset.univ d`.
Hence `softRank` on an equilateral triangle cannot factor through bipartite cut-ranks alone.
-/

private lemma flattenCut_rank_empty {S : Type*} [Fintype S] [DecidableEq S]
    {n : BondProfile S} (T : PlacedTensor ℂ S n) (hT : ∃ idx, T idx ≠ 0) :
    (PlacedTensor.flattenCut T ∅).rank = 1 := by
  classical
  let M := PlacedTensor.flattenCut T ∅
  let r₀ : (x : {x : S // x ∈ (∅ : Finset S)}) → Fin (n x.1) :=
    fun x => absurd x.2 (Finset.notMem_empty x.1)
  have huniq : ∀ r : (x : {x : S // x ∈ (∅ : Finset S)}) → Fin (n x.1), r = r₀ :=
    fun r => funext fun x => absurd x.2 (Finset.notMem_empty x.1)
  have hcard : Fintype.card ((x : {x : S // x ∈ (∅ : Finset S)}) → Fin (n x.1)) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨r₀, huniq⟩
  have hle : M.rank ≤ 1 := by
    calc M.rank ≤ Fintype.card ((x : {x : S // x ∈ (∅ : Finset S)}) → Fin (n x.1)) :=
          Matrix.rank_le_card_height M
      _ = 1 := hcard
  obtain ⟨idx, hidx⟩ := hT
  let c₀ : (x : {x : S // x ∉ (∅ : Finset S)}) → Fin (n x.1) := fun x => idx x.1
  have hMne : M r₀ c₀ ≠ 0 := by
    have heq : M r₀ c₀ = T idx := by
      dsimp [M, PlacedTensor.flattenCut]
    rw [heq]
    exact hidx
  let L' : Matrix (Fin 1) ((x : {x : S // x ∈ (∅ : Finset S)}) → Fin (n x.1)) ℂ :=
    fun _ r => if r = r₀ then 1 else 0
  let R' : Matrix ((x : {x : S // x ∉ (∅ : Finset S)}) → Fin (n x.1)) (Fin 1) ℂ :=
    fun c _ => if c = c₀ then (M r₀ c₀)⁻¹ else 0
  have hprod : L' * M * R' = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single r₀]
    · have hMR : (M * R') r₀ ⟨0, by simp⟩ = M r₀ c₀ * (M r₀ c₀)⁻¹ := by
        rw [Matrix.mul_apply, Finset.sum_eq_single c₀]
        · simp [R']
        · intro c _ hc; simp [R', hc]
        · intro hc; exact absurd (Finset.mem_univ c₀) hc
      simp only [L', ↓reduceIte, one_mul, hMR, mul_inv_cancel₀ hMne]
    · intro r _ hr
      simp [L', hr]
    · intro hr
      exact absurd (Finset.mem_univ r₀) hr
  have hge : 1 ≤ M.rank := by
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (L' * M * R').rank := by rw [hprod]
      _ ≤ (L' * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

private lemma littleCW_ne_zero (d : ℕ) (hd : 2 ≤ d) :
    ∃ idx, littleCW d idx ≠ 0 := by
  refine ⟨fun x => if x = 0 then ⟨0, lt_of_lt_of_le (by norm_num) hd⟩
    else ⟨1, lt_of_lt_of_le (by norm_num) hd⟩, ?_⟩
  simp [littleCW]

private lemma sharedIndex_fin3_ne_zero (d : ℕ) (hd : 2 ≤ d) :
    ∃ idx, PlacedTensor.sharedIndex (R := ℂ) (Finset.univ : Finset (Fin 3)) d idx ≠ 0 := by
  refine ⟨fun x => Fin.cast (by simp) ⟨0, lt_of_lt_of_le (by norm_num) hd⟩, ?_⟩
  dsimp [PlacedTensor.sharedIndex]
  rw [Finset.sum_eq_single ⟨0, lt_of_lt_of_le (by norm_num) hd⟩]
  · simp
  · intro k _ hk
    rw [ite_eq_right]
    intro h
    have h0 := h 0 (Finset.mem_univ _)
    apply hk
    exact Fin.ext (by simpa using h0.symm)
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Across **every** cut `A : Finset (Fin 3)` (trivial or nontrivial), `littleCW d` (`d ≥ 2`)
has the exact same flattening matrix rank as the 3-party GHZ state `sharedIndex Finset.univ d`. -/
theorem cw_cut_rank_all (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 3)) :
    Matrix.rank (PlacedTensor.flattenCut (littleCW d) A) =
      Matrix.rank (PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d) A) := by
  by_cases hne : A = ∅
  · subst hne
    rw [flattenCut_rank_empty (littleCW d) (littleCW_ne_zero d hd),
      flattenCut_rank_empty (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d)
        (sharedIndex_fin3_ne_zero d hd)]
  · by_cases hnu : A = Finset.univ
    · subst hnu
      rw [flattenCut_rank_compl (littleCW d) Finset.univ,
        flattenCut_rank_compl (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d) Finset.univ,
        Finset.compl_univ]
      rw [flattenCut_rank_empty (littleCW d) (littleCW_ne_zero d hd),
        flattenCut_rank_empty (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d)
          (sharedIndex_fin3_ne_zero d hd)]
    · rw [cw_cut_rank_eq d hd A (Finset.ne_empty_iff_nonempty.mp hne) hnu,
        sharedIndex_cut_rank_eq d (by omega) A (Finset.ne_empty_iff_nonempty.mp hne) hnu]

/-- **Bipartite Cut-Rank Impossibility on `Fin 3`:**
On any equilateral triangle of positive side `L` and width `(3/2) * L`, `softRank sys emb`
cannot factor through the vector of all bipartite cut matrix ranks `A ↦ rank (flattenCut T A)`. -/
theorem no_bipartite_cut_rank_spectral_system_fin3 {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 3 ↪ X)
    (L : ℝ) (hL : 0 < L)
    (hequil : croftonDist (emb 0) (emb 1) = L ∧
              croftonDist (emb 1) (emb 2) = L ∧
              croftonDist (emb 0) (emb 2) = L)
    (hflat : croftonWidth (Finset.univ.map emb) = (3 / 2 : ℝ) * L) :
    ¬ ∃ F : (Finset (Fin 3) → ℕ) → ℝ,
      ∀ (n : BondProfile (Fin 3)) (T : PlacedTensor ℂ (Fin 3) n),
        softRank sys emb T = F (fun A => Matrix.rank (PlacedTensor.flattenCut T A)) := by
  rintro ⟨F, hF⟩
  have hlt := cw_strict_separation_at_25 sys emb L hL hequil hflat 25 le_rfl
  rw [hF _ (littleCW 25), hF _ (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25)] at hlt
  have heq : (fun A => Matrix.rank (PlacedTensor.flattenCut (littleCW 25) A)) =
      (fun A => Matrix.rank (PlacedTensor.flattenCut
        (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25) A)) := by
    funext A
    exact cw_cut_rank_all 25 (by norm_num) A
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- **Fixed-Bond-Profile Bipartite Cut-Rank Impossibility on `Fin 3`:**
No function `F : (Finset (Fin 3) → ℕ) → ℝ` of bipartite cut matrix ranks alone can compute
`softRank sys emb T` even when restricted strictly to tensors of fixed bond profile `fun _ => 25`. -/
theorem no_cutRank_only_croftonSpectralSystem_fin3 {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 3 ↪ X)
    (L : ℝ) (hL : 0 < L)
    (hequil : croftonDist (emb 0) (emb 1) = L ∧
              croftonDist (emb 1) (emb 2) = L ∧
              croftonDist (emb 0) (emb 2) = L)
    (hflat : croftonWidth (Finset.univ.map emb) = (3 / 2 : ℝ) * L) :
    ¬ ∃ F : (Finset (Fin 3) → ℕ) → ℝ,
      ∀ T : PlacedTensor ℂ (Fin 3) (fun _ => 25),
        softRank sys emb T = F (fun A => (PlacedTensor.flattenCut T A).rank) := by
  classical
  rintro ⟨F, hF⟩
  let ghz25 : PlacedTensor ℂ (Fin 3) (fun _ => 25) :=
    fun idx => if idx 0 = idx 1 ∧ idx 1 = idx 2 then 1 else 0
  let n_si : BondProfile (Fin 3) :=
    fun x => if x ∈ (Finset.univ : Finset (Fin 3)) then 25 else 1
  have hn_si : ∀ x : Fin 3, n_si x = 25 := fun _ => ite_eq_left (Finset.mem_univ _)
  let fFwd : ∀ x : Fin 3, Matrix (Fin 25) (Fin (n_si x)) ℂ :=
    fun _ r c => if r.val = c.val then 1 else 0
  let fBwd : ∀ x : Fin 3, Matrix (Fin (n_si x)) (Fin 25) ℂ :=
    fun _ r c => if r.val = c.val then 1 else 0
  have hsi_eval : ∀ i : ((x : Fin 3) → Fin (n_si x)),
      PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25 i =
        if (i 0).val = (i 1).val ∧ (i 1).val = (i 2).val then 1 else 0 := by
    intro i
    dsimp [PlacedTensor.sharedIndex]
    by_cases h01 : (i 0).val = (i 1).val
    · by_cases h12 : (i 1).val = (i 2).val
      · have h0lt : (i 0).val < 25 := by simpa [hn_si 0] using (i 0).isLt
        let k₀ : Fin 25 := ⟨(i 0).val, h0lt⟩
        rw [ite_eq_left ⟨h01, h12⟩, Finset.sum_eq_single k₀]
        · have hall : ∀ x : Fin 3, x ∈ (Finset.univ : Finset (Fin 3)) → (i x).val = k₀.val := by
            intro x _; fin_cases x <;> [rfl; exact h01.symm; exact h12.symm.trans h01.symm]
          simp [hall]
        · intro k _ hk
          have hfalse : ¬ (∀ x : Fin 3, x ∈ (Finset.univ : Finset (Fin 3)) → (i x).val = k.val) := by
            intro h
            exact hk (Fin.ext (by simpa [k₀] using (h 0 (Finset.mem_univ _)).symm))
          rw [ite_eq_right hfalse]
        · intro hm; exact absurd (Finset.mem_univ k₀) hm
      · rw [ite_eq_right (by tauto)]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hfalse : ¬ (∀ x : Fin 3, x ∈ (Finset.univ : Finset (Fin 3)) → (i x).val = k.val) := by
          intro h
          have h1 := h 1 (Finset.mem_univ _)
          have h2 := h 2 (Finset.mem_univ _)
          exact h12 (h1.trans h2.symm)
        rw [ite_eq_right hfalse]
    · rw [ite_eq_right (by tauto)]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hfalse : ¬ (∀ x : Fin 3, x ∈ (Finset.univ : Finset (Fin 3)) → (i x).val = k.val) := by
        intro h
        have h0 := h 0 (Finset.mem_univ _)
        have h1 := h 1 (Finset.mem_univ _)
        exact h01 (h0.trans h1.symm)
      rw [ite_eq_right hfalse]
  have hfwd : PlacedTensor.restrict fFwd (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25) = ghz25 := by
    ext idx
    simp only [PlacedTensor.restrict, fFwd]
    let i₀ : (x : Fin 3) → Fin (n_si x) := fun x => Fin.cast (hn_si x).symm (idx x)
    rw [Finset.sum_eq_single i₀]
    · have hp : (∏ x : Fin 3, (if (idx x).val = (i₀ x).val then (1 : ℂ) else 0)) = 1 :=
        Finset.prod_eq_one fun x _ => by simp [i₀]
      rw [hp, one_mul, hsi_eval i₀]
      dsimp [ghz25]
      have h0 : (i₀ 0).val = (idx 0).val := by simp [i₀]
      have h1 : (i₀ 1).val = (idx 1).val := by simp [i₀]
      have h2 : (i₀ 2).val = (idx 2).val := by simp [i₀]
      have hiff : ((i₀ 0).val = (i₀ 1).val ∧ (i₀ 1).val = (i₀ 2).val) ↔
          (idx 0 = idx 1 ∧ idx 1 = idx 2) := by
        rw [h0, h1, h2, Fin.ext_iff, Fin.ext_iff]
      simp [hiff]
    · intro i _ hi
      have hex : ∃ x : Fin 3, i x ≠ i₀ x := by
        by_contra h; push Not at h; exact hi (funext h)
      obtain ⟨x₀, hx₀⟩ := hex
      have hx_val : (idx x₀).val ≠ (i x₀).val := by
        intro heq; apply hx₀; apply Fin.ext; simpa [i₀] using heq.symm
      have hp0 : (∏ x : Fin 3, (if (idx x).val = (i x).val then (1 : ℂ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right hx_val)
      rw [hp0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  have hbwd : PlacedTensor.restrict fBwd ghz25 = PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25 := by
    ext idx
    simp only [PlacedTensor.restrict, fBwd]
    let i₀ : Fin 3 → Fin 25 := fun x => Fin.cast (hn_si x) (idx x)
    rw [Finset.sum_eq_single i₀]
    · have hp : (∏ x : Fin 3, (if (idx x).val = (i₀ x).val then (1 : ℂ) else 0)) = 1 :=
        Finset.prod_eq_one fun x _ => by simp [i₀]
      rw [hp, one_mul, hsi_eval idx]
      dsimp [ghz25]
      have h0 : (i₀ 0).val = (idx 0).val := by simp [i₀]
      have h1 : (i₀ 1).val = (idx 1).val := by simp [i₀]
      have h2 : (i₀ 2).val = (idx 2).val := by simp [i₀]
      have hiff : (i₀ 0 = i₀ 1 ∧ i₀ 1 = i₀ 2) ↔
          ((idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val) := by
        rw [Fin.ext_iff, Fin.ext_iff, h0, h1, h2]
      simp [hiff]
    · intro i _ hi
      have hex : ∃ x : Fin 3, i x ≠ i₀ x := by
        by_contra h; push Not at h; exact hi (funext h)
      obtain ⟨x₀, hx₀⟩ := hex
      have hx_val : (idx x₀).val ≠ (i x₀).val := by
        intro heq; apply hx₀; apply Fin.ext; simpa [i₀] using heq.symm
      have hp0 : (∏ x : Fin 3, (if (idx x).val = (i x).val then (1 : ℂ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right hx_val)
      rw [hp0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  have hphi_eq : sys.phi emb (fun _ => 25) ghz25 =
      sys.phi emb n_si (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25) := by
    have h1 : sys.phi emb (fun _ => 25) ghz25 ≤
        sys.phi emb n_si (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25) := by
      rw [← hfwd]; exact sys.mono_restrict emb fFwd _
    have h2 : sys.phi emb n_si (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25) ≤
        sys.phi emb (fun _ => 25) ghz25 := by
      rw [← hbwd]; exact sys.mono_restrict emb fBwd _
    exact le_antisymm h1 h2
  have hsoft_eq : softRank sys emb ghz25 =
      softRank sys emb (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25) := by
    dsimp [softRank]
    change croftonWidth (Finset.univ.map emb) * Real.logb 2 (sys.phi emb (fun _ => 25) ghz25) =
      croftonWidth (Finset.univ.map emb) *
        Real.logb 2 (sys.phi emb n_si (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25))
    rw [hphi_eq]
  have hcut_eq : ∀ A : Finset (Fin 3),
      (PlacedTensor.flattenCut ghz25 A).rank =
        (PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25) A).rank := by
    intro A
    let eRow : ((x : {x : Fin 3 // x ∈ A}) → Fin 25) ≃
        ((x : {x : Fin 3 // x ∈ A}) → Fin (n_si x.1)) :=
      Equiv.piCongrRight fun x => finCongr (hn_si x.1).symm
    let eCol : ((x : {x : Fin 3 // x ∉ A}) → Fin 25) ≃
        ((x : {x : Fin 3 // x ∉ A}) → Fin (n_si x.1)) :=
      Equiv.piCongrRight fun x => finCongr (hn_si x.1).symm
    have hmat : Matrix.reindex eRow eCol (PlacedTensor.flattenCut ghz25 A) =
        PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ 25) A := by
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, PlacedTensor.flattenCut]
      rw [hsi_eval]
      dsimp [ghz25]
      let fL : Fin 3 → Fin 25 := fun y =>
        if h : y ∈ A then (eRow.symm r) ⟨y, h⟩ else (eCol.symm c) ⟨y, h⟩
      let fR : (y : Fin 3) → Fin (n_si y) := fun y =>
        if h : y ∈ A then r ⟨y, h⟩ else c ⟨y, h⟩
      have hval : ∀ x : Fin 3, (fL x).val = (fR x).val := fun x => by
        dsimp [fL, fR]
        by_cases hx : x ∈ A <;> simp [hx, eRow, eCol]
      have hiff : (fL 0 = fL 1 ∧ fL 1 = fL 2) ↔ ((fR 0).val = (fR 1).val ∧ (fR 1).val = (fR 2).val) := by
        rw [Fin.ext_iff, Fin.ext_iff, hval 0, hval 1, hval 2]
      change (if fL 0 = fL 1 ∧ fL 1 = fL 2 then (1 : ℂ) else 0) =
        if (fR 0).val = (fR 1).val ∧ (fR 1).val = (fR 2).val then (1 : ℂ) else 0
      simp [hiff]
    rw [← Matrix.rank_reindex eRow eCol, hmat]
  have hlt := cw_strict_separation_at_25 sys emb L hL hequil hflat 25 le_rfl
  rw [← hsoft_eq, hF (littleCW 25), hF ghz25] at hlt
  have hall : (fun A => (PlacedTensor.flattenCut (littleCW 25) A).rank) =
      (fun A => (PlacedTensor.flattenCut ghz25 A).rank) := by
    funext A
    rw [hcut_eq A]
    exact cw_cut_rank_all 25 (by norm_num) A
  rw [hall] at hlt
  exact lt_irrefl _ hlt

end ATG.Tier2
