import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank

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
  phi : ∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ X) (n : BondProfile S),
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

private lemma restrict_dsum {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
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
      simp only [PlacedTensor.dsum, dif_pos h1]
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
      simp only [PlacedTensor.dsum, dif_neg hnot1, dif_pos h2]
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
    · rw [if_pos hbc, Finset.sum_eq_single ⟨b.val, hn1 ▸ b.isLt⟩]
      · rw [if_pos]
        intro x hx
        fin_cases x <;> simp_all [e]
      · intro k _ hk
        rw [if_neg]
        intro hf
        apply hk
        have := hf 1 (by simp)
        exact Fin.ext (by simpa [e] using this.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hbc]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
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
    · rw [if_pos hcond]
      have hb_lt : (j 1).val - 1 < n 1 := by omega
      have hc_lt : (j 2).val - 1 < n 2 := by omega
      rw [Finset.sum_eq_single ⟨(j 1).val - 1, hb_lt⟩]
      · rw [Finset.sum_eq_single ⟨(j 2).val - 1, hc_lt⟩]
        · have hj1 : (j 1).val - 1 + 1 = (j 1).val := by omega
          have hj2 : (j 2).val - 1 + 1 = (j 2).val := by omega
          simp only [hcond.1, hj1, hj2, hcond.2.1, ↓reduceIte, mul_one]
        · intro c _ hc
          have hne : (c : ℕ) ≠ (j 2).val - 1 := fun h => hc (Fin.ext h)
          split_ifs <;> simp <;> omega
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : (b : ℕ) ≠ (j 1).val - 1 := fun h => hb (Fin.ext h)
        split_ifs <;> simp <;> omega
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hcond]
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
    · rw [if_pos hac, Finset.sum_eq_single ⟨a.val, hn0 ▸ a.isLt⟩]
      · rw [if_pos]
        intro x hx
        fin_cases x <;> simp_all [e]
      · intro k _ hk
        rw [if_neg]
        intro hf
        apply hk
        have := hf 0 (by simp)
        exact Fin.ext (by simpa [e] using this.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hac]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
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
  · rw [if_pos hcond]
    have ha_lt : (j 0).val - 1 < n 0 := by omega
    have hc_lt : (j 2).val - 1 < n 2 := by omega
    rw [Finset.sum_eq_single ⟨(j 0).val - 1, ha_lt⟩]
    · rw [Finset.sum_eq_single ⟨0, by omega⟩ _ (fun hm => absurd (Finset.mem_univ _) hm)]
      · rw [Finset.sum_eq_single ⟨(j 2).val - 1, hc_lt⟩]
        · have hj0 : (j 0).val - 1 + 1 = (j 0).val := by omega
          have hj2 : (j 2).val - 1 + 1 = (j 2).val := by omega
          simp only [hcond.1, hj0, hj2, hcond.2.1, ↓reduceIte, mul_one]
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
  · rw [if_neg hcond]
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
    · rw [if_pos hab, Finset.sum_eq_single ⟨a.val, hn0 ▸ a.isLt⟩]
      · rw [if_pos]
        intro x hx
        fin_cases x <;> simp_all [e]
      · intro k _ hk
        rw [if_neg]
        intro hf
        apply hk
        have := hf 0 (by simp)
        exact Fin.ext (by simpa [e] using this.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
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
  · rw [if_pos hcond]
    have ha_lt : (j 0).val - 1 < n 0 := by omega
    have hb_lt : (j 1).val - 1 < n 1 := by omega
    rw [Finset.sum_eq_single ⟨(j 0).val - 1, ha_lt⟩]
    · rw [Finset.sum_eq_single ⟨(j 1).val - 1, hb_lt⟩]
      · rw [Finset.sum_eq_single ⟨0, by omega⟩ _ (fun hm => absurd (Finset.mem_univ _) hm)]
        · have hj0 : (j 0).val - 1 + 1 = (j 0).val := by omega
          have hj1 : (j 1).val - 1 + 1 = (j 1).val := by omega
          simp only [hcond.1, hj0, hj1, hcond.2.1, ↓reduceIte, mul_one]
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
  · rw [if_neg hcond]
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
    simp [f_rest, f, hnot, c.isLt]
  have hf2' : (fun x r (c : Fin (n2 x)) =>
      f_rest x r ⟨n1 x + c.val, Nat.add_lt_add_left c.isLt _⟩) = g2 := by
    ext x r c
    have hnot0 : ¬ n0 x + (n1 x + (c : ℕ)) < n0 x := by omega
    have hnot1 : ¬ n0 x + (n1 x + (c : ℕ)) - n0 x < n1 x := by omega
    simp only [f_rest, f, dif_neg hnot0, dif_neg hnot1]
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
    rw [if_pos hp0, if_neg hn1, if_neg hn2, if_pos (Or.inl hp0)]
    norm_num
  · by_cases hp1 : (j 1).val = 0 ∧ (j 0).val = (j 2).val ∧ 0 < (j 0).val
    · have hn2 : ¬ ((j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val) := by omega
      rw [if_neg hp0, if_pos hp1, if_neg hn2, if_pos (Or.inr (Or.inl hp1))]
      norm_num
    · by_cases hp2 : (j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val
      · rw [if_neg hp0, if_neg hp1, if_pos hp2, if_pos (Or.inr (Or.inr hp2))]
        norm_num
      · have hnone : ¬ (((j 0).val = 0 ∧ (j 1).val = (j 2).val ∧ 0 < (j 1).val) ∨
            ((j 1).val = 0 ∧ (j 0).val = (j 2).val ∧ 0 < (j 0).val) ∨
            ((j 2).val = 0 ∧ (j 0).val = (j 1).val ∧ 0 < (j 0).val)) := by
          tauto
        rw [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hnone]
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
            rw [sys.add_dsum, sys.add_dsum]
      _ = 3 * ((d - 1 : ℕ) : ℝ) ^ (L / Δ₃) := by
            have hd1 : 0 < d - 1 := by omega
            rw [sys.calib_shared emb {1, 2} (d - 1) hd1 hΔ₃_pos,
                sys.calib_shared emb {0, 2} (d - 1) hd1 hΔ₃_pos,
                sys.calib_shared emb {0, 1} (d - 1) hd1 hΔ₃_pos]
            have h12 : croftonWidth (({1, 2} : Finset (Fin 3)).map emb) = L := by
              rw [← hequil.2.1]; unfold croftonDist; congr 1; ext z; simp [or_comm, eq_comm]
            have h02 : croftonWidth (({0, 2} : Finset (Fin 3)).map emb) = L := by
              rw [← hequil.2.2]; unfold croftonDist; congr 1; ext z; simp [or_comm, eq_comm]
            have h01 : croftonWidth (({0, 1} : Finset (Fin 3)).map emb) = L := by
              rw [← hequil.1]; unfold croftonDist; congr 1; ext z; simp [or_comm, eq_comm]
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

private lemma sharedIndex_cut_rank_card_one (d : ℕ) (hd : 0 < d) (a : Fin 3) :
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
        rw [if_pos rfl]
        rw [Finset.sum_eq_single (rowFin r₁)]
        · rw [if_pos]
          intro x _
          by_cases hx : x ∈ A
          · have hxa : x = a := Finset.mem_singleton.mp hx
            subst hxa
            simp [hx, rowFin]
          · simp [hx, colOf]
        · intro k _ hk
          rw [if_neg]
          intro hforall
          apply hk
          have := hforall b (Finset.mem_univ b)
          simp [hb, colOf] at this
          exact Fin.ext this.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hr]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg]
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
        try omega
    · intro col _ hcol
      simp [N, hcol]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hge : d ≤ M.rank := by
    have h1 : (1 : Matrix ((x : {x : Fin 3 // x ∈ A}) → Fin d)
                          ((x : {x : Fin 3 // x ∈ A}) → Fin d) ℂ).rank = d := by
      rw [Matrix.rank_one, hcard]
    exact le_trans (le_of_eq h1.symm) (by rw [← hMN]; exact Matrix.rank_mul_le_left M N)
  exact le_antisymm hle hge

private lemma flattenCut_rank_compl {R : Type*} [Field R] {S : Type*} [Fintype S] [DecidableEq S]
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
      rw [dif_pos hx, dif_neg hxc]
      rfl
    · have hxc : x ∈ Aᶜ := by simp [hx]
      rw [dif_neg hx, dif_pos hxc]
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

end ATG.Tier2
