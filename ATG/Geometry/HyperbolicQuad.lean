module

public import ATG.Geometry.HyperbolicCrofton
public import ATG.Geometry.EuclideanCrofton
public import ATG.Tier2.CroftonPlacedTensors
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hyperbolic Convex Quads (`k = 4`) & Curvature-Shifted Holographic Phase Transition

This module proves:
1. `croftonWidth_convex_quad`: On any `CroftonSpace X`, whenever the opposite-diagonal crossing
   wall set `crossingWalls x₀ x₁ x₂ x₃` has `mu`-measure zero,
   `Δ({x₀, x₁, x₂, x₃}) = ½ (d_C(x₀, x₁) + d_C(x₁, x₂) + d_C(x₂, x₃) + d_C(x₃, x₀))`.
2. `hyp_horocycle_crossingWalls_empty`: On `UpperHalfPlane` (`ℍ`), any 4 horocyclic points ordered
   along `z₀.re < z₁.re < z₂.re < z₃.re` at equal height have `crossingWalls z₀ z₁ z₂ z₃ = ∅`.
3. `cw4_curvature_phase_shift`: The 4-party little Coppersmith–Winograd tensor `littleCW4 d`
   satisfies `softRank ≤ (L + D_diag / 2) log₂(d - 1) + (2L) log₂ 4`, shifting the critical
   bond dimension from `d* = 3369` (flat `ℝ²`, `D_diag = √2 L`) down to `d* = 254` in the
   hyperbolic `ℍ²` ideal limit (`D_diag / L → 1`), proved concretely at `d = 254`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Classical MeasureTheory ATG.Tier2 UpperHalfPlane

namespace ATG.Geometry

/-!
## 1. Universal 4-Point Convex-Cycle Crofton Identity
-/

/-- Walls that put opposite vertices `{x₀, x₂}` on one side and `{x₁, x₃}` on the other. -/
def crossingWalls {X : Type*} [CroftonSpace X] (x₀ x₁ x₂ x₃ : X) :
    Set (CroftonSpace.Wall X) :=
  {w | CroftonSpace.side w x₀ = CroftonSpace.side w x₂ ∧
       CroftonSpace.side w x₁ = CroftonSpace.side w x₃ ∧
       CroftonSpace.side w x₀ ≠ CroftonSpace.side w x₁}

private lemma measurableSet_separatingWalls_finset {X : Type*} [CroftonSpace X]
    (J : Finset X) (hmeas : ∀ x ∈ J, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false}) :
    MeasurableSet (separatingWalls J) := by
  have hm_true : ∀ x ∈ J, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = true} := by
    intro x hx
    have hcomp : {w : CroftonSpace.Wall X | CroftonSpace.side w x = true} =
        ({w : CroftonSpace.Wall X | CroftonSpace.side w x = false})ᶜ := by
      ext w
      cases h : CroftonSpace.side w x <;> simp [h]
    rw [hcomp]
    exact (hmeas x hx).compl
  have h1 : MeasurableSet {w : CroftonSpace.Wall X | ∃ x ∈ J, CroftonSpace.side w x = false} := by
    have heq : {w : CroftonSpace.Wall X | ∃ x ∈ J, CroftonSpace.side w x = false} =
        ⋃ x ∈ J, {w : CroftonSpace.Wall X | CroftonSpace.side w x = false} := by ext w; simp
    rw [heq]
    exact Finset.measurableSet_biUnion J (fun x hx => hmeas x hx)
  have h2 : MeasurableSet {w : CroftonSpace.Wall X | ∃ y ∈ J, CroftonSpace.side w y = true} := by
    have heq : {w : CroftonSpace.Wall X | ∃ y ∈ J, CroftonSpace.side w y = true} =
        ⋃ y ∈ J, {w : CroftonSpace.Wall X | CroftonSpace.side w y = true} := by ext w; simp
    rw [heq]
    exact Finset.measurableSet_biUnion J (fun y hy => hm_true y hy)
  exact h1.inter h2

/-- **Universal Convex-Quad Perimeter Theorem:**
Whenever `mu (crossingWalls x₀ x₁ x₂ x₃) = 0`, the 4-point Crofton width equals half the
sum of the four cyclic boundary distances (holding simultaneously on `ℝ²` and `ℍ²`). -/
theorem croftonWidth_convex_quad {X : Type*} [CroftonSpace X]
    (x₀ x₁ x₂ x₃ : X)
    (hmeas : ∀ x ∈ ({x₀, x₁, x₂, x₃} : Finset X),
      MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false})
    (hcross : CroftonSpace.mu (crossingWalls x₀ x₁ x₂ x₃) = 0) :
    croftonWidth ({x₀, x₁, x₂, x₃} : Finset X) =
      (1 / 2 : ℝ) * (croftonDist x₀ x₁ + croftonDist x₁ x₂ +
                     croftonDist x₂ x₃ + croftonDist x₃ x₀) := by
  let μ : Measure (CroftonSpace.Wall X) := CroftonSpace.mu
  let S : Set (CroftonSpace.Wall X) := separatingWalls ({x₀, x₁, x₂, x₃} : Finset X)
  let S₀₁ : Set (CroftonSpace.Wall X) := separatingWalls ({x₀, x₁} : Finset X)
  let S₁₂ : Set (CroftonSpace.Wall X) := separatingWalls ({x₁, x₂} : Finset X)
  let S₂₃ : Set (CroftonSpace.Wall X) := separatingWalls ({x₂, x₃} : Finset X)
  let S₃₀ : Set (CroftonSpace.Wall X) := separatingWalls ({x₃, x₀} : Finset X)
  have hmS : MeasurableSet S := measurableSet_separatingWalls_finset _ hmeas
  have hm₀₁ : MeasurableSet S₀₁ := measurableSet_separatingWalls_finset _ fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact hmeas _ (by simp)
  have hm₁₂ : MeasurableSet S₁₂ := measurableSet_separatingWalls_finset _ fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact hmeas _ (by simp)
  have hm₂₃ : MeasurableSet S₂₃ := measurableSet_separatingWalls_finset _ fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact hmeas _ (by simp)
  have hm₃₀ : MeasurableSet S₃₀ := measurableSet_separatingWalls_finset _ fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact hmeas _ (by simp)
  have hpt : ∀ w ∉ crossingWalls x₀ x₁ x₂ x₃,
      (2 : ℝ≥0∞) * S.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w =
        S₀₁.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
        S₁₂.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
        S₂₃.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
        S₃₀.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w := by
    intro w hw
    cases h0 : CroftonSpace.side w x₀ <;> cases h1 : CroftonSpace.side w x₁ <;>
      cases h2 : CroftonSpace.side w x₂ <;> cases h3 : CroftonSpace.side w x₃
    all_goals
      simp only [S, S₀₁, S₁₂, S₂₃, S₃₀, separatingWalls, Set.indicator_apply, Pi.one_apply,
        Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
      first
      | (exfalso; apply hw; simp [crossingWalls, h0, h1, h2, h3]; done)
      | (simp [h0, h1, h2, h3]; done)
      | (simp [h0, h1, h2, h3]; norm_num)
  have hae : (fun w => (2 : ℝ≥0∞) * S.indicator 1 w) =ᵐ[μ]
      (fun w => S₀₁.indicator 1 w + S₁₂.indicator 1 w + S₂₃.indicator 1 w + S₃₀.indicator 1 w) := by
    change ∀ᵐ w ∂μ, (2 : ℝ≥0∞) * S.indicator 1 w =
      S₀₁.indicator 1 w + S₁₂.indicator 1 w + S₂₃.indicator 1 w + S₃₀.indicator 1 w
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) hcross
    by_contra hc
    exact hw (hpt w hc)
  have hint := lintegral_congr_ae hae
  have hL : ∫⁻ w, (2 : ℝ≥0∞) * S.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w ∂μ = (2 : ℝ≥0∞) * μ S := by
    rw [lintegral_const_mul _ (measurable_one.indicator hmS), lintegral_indicator_one hmS]
  have hR : ∫⁻ w, (S₀₁.indicator 1 w + S₁₂.indicator 1 w + S₂₃.indicator 1 w + S₃₀.indicator 1 w) ∂μ =
      μ S₀₁ + μ S₁₂ + μ S₂₃ + μ S₃₀ := by
    have hm1 : Measurable (S₀₁.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞)) := measurable_one.indicator hm₀₁
    have hm2 : Measurable (S₁₂.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞)) := measurable_one.indicator hm₁₂
    have hm3 : Measurable (S₂₃.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞)) := measurable_one.indicator hm₂₃
    have hm123 : Measurable (fun w => S₀₁.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
        S₁₂.indicator 1 w + S₂₃.indicator 1 w) := (hm1.add hm2).add hm3
    have hm12 : Measurable (fun w => S₀₁.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
        S₁₂.indicator 1 w) := hm1.add hm2
    rw [lintegral_add_left hm123,
      lintegral_add_left hm12,
      lintegral_add_left hm1,
      lintegral_indicator_one hm₀₁, lintegral_indicator_one hm₁₂,
      lintegral_indicator_one hm₂₃, lintegral_indicator_one hm₃₀]
  rw [hL, hR] at hint
  have hfinS : μ S ≠ ⊤ := (CroftonSpace.cut_finite ({x₀, x₁, x₂, x₃} : Finset X)).ne
  have hfin₀₁ : μ S₀₁ ≠ ⊤ := (CroftonSpace.cut_finite ({x₀, x₁} : Finset X)).ne
  have hfin₁₂ : μ S₁₂ ≠ ⊤ := (CroftonSpace.cut_finite ({x₁, x₂} : Finset X)).ne
  have hfin₂₃ : μ S₂₃ ≠ ⊤ := (CroftonSpace.cut_finite ({x₂, x₃} : Finset X)).ne
  have hfin₃₀ : μ S₃₀ ≠ ⊤ := (CroftonSpace.cut_finite ({x₃, x₀} : Finset X)).ne
  have hreal := congrArg ENNReal.toReal hint
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin₀₁, hfin₁₂⟩, hfin₂₃⟩) hfin₃₀,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin₀₁, hfin₁₂⟩) hfin₂₃,
    ENNReal.toReal_add hfin₀₁ hfin₁₂] at hreal
  norm_num at hreal
  unfold croftonDist croftonWidth
  change (1 / 2 : ℝ) * (μ S).toReal =
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (μ S₀₁).toReal + (1 / 2 : ℝ) * (μ S₁₂).toReal +
      (1 / 2 : ℝ) * (μ S₂₃).toReal + (1 / 2 : ℝ) * (μ S₃₀).toReal)
  linarith

/-!
## 2. Hyperbolic Horocycle Non-Crossing Witness on `UpperHalfPlane`
-/

/-- On `UpperHalfPlane` (`ℍ`), no hyperbolic semicircle geodesic can separate alternating pairs
`{z₀, z₂}` from `{z₁, z₃}` along a horocycle `z₀.re < z₁.re < z₂.re < z₃.re` at equal height. -/
theorem hyp_horocycle_crossingWalls_empty
    (z₀ z₁ z₂ z₃ : UpperHalfPlane)
    (him : z₀.im = z₁.im ∧ z₁.im = z₂.im ∧ z₂.im = z₃.im)
    (hre : z₀.re < z₁.re ∧ z₁.re < z₂.re ∧ z₂.re < z₃.re) :
    crossingWalls z₀ z₁ z₂ z₃ = ∅ := by
  ext ⟨u, v⟩
  simp only [crossingWalls, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h02, h13, h01⟩
  have hne01 : hypSide (u, v) z₀ ≠ hypSide (u, v) z₁ := h01
  have heq02 : hypSide (u, v) z₀ = hypSide (u, v) z₂ := h02
  have heq13 : hypSide (u, v) z₁ = hypSide (u, v) z₃ := h13
  let f : ℝ → ℝ := fun x => (x - u) * (x - v) + z₀.im ^ 2
  have him01 : z₀.im = z₁.im := him.1
  have him02 : z₀.im = z₂.im := him.1.trans him.2.1
  have him03 : z₀.im = z₃.im := him02.trans him.2.2
  cases h0 : hypSide (u, v) z₀
  · have h1 : hypSide (u, v) z₁ = true := by
      cases h1' : hypSide (u, v) z₁
      · exact absurd (h0.trans h1'.symm) hne01
      · rfl
    have h2 : hypSide (u, v) z₂ = false := by rw [← heq02, h0]
    have h3 : hypSide (u, v) z₃ = true := by rw [← heq13, h1]
    have in1 : inSemicircle (u, v) z₁ := (hypSide_eq_true _ _).mp h1
    have in3 : inSemicircle (u, v) z₃ := (hypSide_eq_true _ _).mp h3
    have out2 : ¬inSemicircle (u, v) z₂ := (hypSide_eq_false _ _).mp h2
    have f1 : f z₁.re < 0 := by dsimp [f]; rw [him01]; exact in1.2
    have f3 : f z₃.re < 0 := by dsimp [f]; rw [him03]; exact in3.2
    have f2 : 0 ≤ f z₂.re := by
      dsimp [f]; rw [him02]
      exact not_lt.mp fun hc => out2 ⟨in1.1, hc⟩
    have hid :
        (z₃.re - z₂.re) * f z₁.re + (z₂.re - z₁.re) * f z₃.re - (z₃.re - z₁.re) * f z₂.re =
          (z₃.re - z₂.re) * (z₂.re - z₁.re) * (z₃.re - z₁.re) := by
      dsimp [f]; ring
    have hpos : 0 < (z₃.re - z₂.re) * (z₂.re - z₁.re) * (z₃.re - z₁.re) :=
      mul_pos (mul_pos (sub_pos.mpr hre.2.2) (sub_pos.mpr hre.2.1)) (sub_pos.mpr (hre.2.1.trans hre.2.2))
    nlinarith [hre.2.1, hre.2.2]
  · have h1 : hypSide (u, v) z₁ = false := by
      cases h1' : hypSide (u, v) z₁
      · rfl
      · exact absurd (h0.trans h1'.symm) hne01
    have h2 : hypSide (u, v) z₂ = true := by rw [← heq02, h0]
    have in0 : inSemicircle (u, v) z₀ := (hypSide_eq_true _ _).mp h0
    have in2 : inSemicircle (u, v) z₂ := (hypSide_eq_true _ _).mp h2
    have out1 : ¬inSemicircle (u, v) z₁ := (hypSide_eq_false _ _).mp h1
    have f0 : f z₀.re < 0 := in0.2
    have f2 : f z₂.re < 0 := by dsimp [f]; rw [him02]; exact in2.2
    have f1 : 0 ≤ f z₁.re := by
      dsimp [f]; rw [him01]
      exact not_lt.mp fun hc => out1 ⟨in0.1, hc⟩
    have hid :
        (z₂.re - z₁.re) * f z₀.re + (z₁.re - z₀.re) * f z₂.re - (z₂.re - z₀.re) * f z₁.re =
          (z₂.re - z₁.re) * (z₁.re - z₀.re) * (z₂.re - z₀.re) := by
      dsimp [f]; ring
    have hpos : 0 < (z₂.re - z₁.re) * (z₁.re - z₀.re) * (z₂.re - z₀.re) :=
      mul_pos (mul_pos (sub_pos.mpr hre.2.1) (sub_pos.mpr hre.1)) (sub_pos.mpr (hre.1.trans hre.2.1))
    nlinarith [hre.1, hre.2.1]

/-- Exact Crofton width for any 4 horocyclically ordered points in `ℍ`. -/
theorem hyp_horocycle_quad_croftonWidth
    (z₀ z₁ z₂ z₃ : UpperHalfPlane)
    (him : z₀.im = z₁.im ∧ z₁.im = z₂.im ∧ z₂.im = z₃.im)
    (hre : z₀.re < z₁.re ∧ z₁.re < z₂.re ∧ z₂.re < z₃.re) :
    croftonWidth ({z₀, z₁, z₂, z₃} : Finset UpperHalfPlane) =
      (1 / 2 : ℝ) * (croftonDist z₀ z₁ + croftonDist z₁ z₂ +
                     croftonDist z₂ z₃ + croftonDist z₃ z₀) := by
  refine croftonWidth_convex_quad z₀ z₁ z₂ z₃ ?_ ?_
  · intro z _
    change MeasurableSet {w : ℝ × ℝ | hypSide w z = false}
    exact measurableSet_hypSide_false z
  · rw [hyp_horocycle_crossingWalls_empty z₀ z₁ z₂ z₃ him hre, measure_empty]

/-!
## 3. The 4-Party Little Coppersmith–Winograd Tensor & Curvature-Shifted Phase Transition
-/

/-- The 4-party little Coppersmith–Winograd tensor `U_{4,d}` on `Fin 4`:
sum of 4 three-way shared indices of dimension `d - 1`, each pinned to `0` at the omitted site. -/
def littleCW4 (d : ℕ) : PlacedTensor ℂ (Fin 4) (fun _ => d) :=
  fun idx =>
    let i0 := (idx 0).val; let i1 := (idx 1).val
    let i2 := (idx 2).val; let i3 := (idx 3).val
    if (i0 = 0 ∧ 0 < i1 ∧ i1 = i2 ∧ i2 = i3) ∨
       (i1 = 0 ∧ 0 < i0 ∧ i0 = i2 ∧ i2 = i3) ∨
       (i2 = 0 ∧ 0 < i0 ∧ i0 = i1 ∧ i1 = i3) ∨
       (i3 = 0 ∧ 0 < i0 ∧ i0 = i1 ∧ i1 = i2) then 1 else 0

private lemma restrict_dsum4 {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {n₁ n₂ m : BondProfile S}
    (f : ∀ x : S, Matrix (Fin (m x)) (Fin (n₁ x + n₂ x)) ℂ)
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂)
    (j : (x : S) → Fin (m x)) :
    PlacedTensor.restrict f (PlacedTensor.dsum T₁ T₂) j =
      PlacedTensor.restrict (fun x => Matrix.of fun r c => f x r ⟨c.val, Nat.lt_add_right _ c.isLt⟩) T₁ j +
      PlacedTensor.restrict (fun x => Matrix.of fun r c => f x r ⟨n₁ x + c.val, Nat.add_lt_add_left c.isLt _⟩) T₂ j := by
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
      simp only [PlacedTensor.dsum, dite_eq_left h1, Matrix.of_apply]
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
      simp only [PlacedTensor.dsum, dite_eq_right hnot1, dite_eq_left h2, Matrix.of_apply]
      congr 1
      refine Finset.prod_congr rfl fun x _ => ?_
      congr 1
      ext
      exact (Nat.add_sub_cancel' (h2 x)).symm

private def cw4Gate (k : Fin 4) (d : ℕ) :
    ∀ x : Fin 4, Matrix (Fin d) (Fin (if x ∈ (Finset.univ.erase k : Finset (Fin 4)) then d - 1 else 1)) ℂ :=
  fun x => Matrix.of fun r c =>
    if x = k then (if r.val = 0 then 1 else 0)
    else (if r.val = c.val + 1 then 1 else 0)

private lemma restrict_sharedIndex_erase (k : Fin 4) (d : ℕ) (_hd : 2 ≤ d)
    (j : (x : Fin 4) → Fin d) :
    PlacedTensor.restrict (cw4Gate k d)
      (PlacedTensor.sharedIndex (R := ℂ) (Finset.univ.erase k) (d - 1)) j =
    if (j k).val = 0 ∧ (∃ m : Fin (d - 1), ∀ x : Fin 4, x ≠ k → (j x).val = m.val + 1) then 1 else 0 := by
  unfold PlacedTensor.restrict PlacedTensor.sharedIndex
  let cond : Prop := (j k).val = 0 ∧ ∃ m : Fin (d - 1), ∀ x : Fin 4, x ≠ k → (j x).val = m.val + 1
  by_cases hcond : cond
  · rw [ite_eq_left hcond]
    obtain ⟨hjk, ⟨m₀, hm₀⟩⟩ := hcond
    let i₀ : (x : Fin 4) → Fin (if x ∈ (Finset.univ.erase k : Finset (Fin 4)) then d - 1 else 1) :=
      fun x => if hx : x = k then ⟨0, by simp [hx]⟩ else ⟨m₀.val, by simp [hx, m₀.isLt]⟩
    rw [Finset.sum_eq_single i₀]
    · have hprod : (∏ x : Fin 4, cw4Gate k d x (j x) (i₀ x)) = 1 := by
        refine Finset.prod_eq_one fun x _ => ?_
        by_cases hxk : x = k
        · subst hxk; simp [cw4Gate, i₀, hjk]
        · have hm := hm₀ x hxk
          simp [cw4Gate, i₀, hxk, hm]
      rw [hprod, one_mul, Finset.sum_eq_single m₀]
      · have hi0 : ∀ x : Fin 4, x ∈ (Finset.univ.erase k : Finset (Fin 4)) → (i₀ x).val = m₀.val := by
          intro x hx
          have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
          simp [i₀, hxk]
        rw [ite_eq_left hi0]
      · intro m _ hmm
        let x₁ : Fin 4 := if k = 0 then 1 else 0
        have hx₁ : x₁ ≠ k := by fin_cases k <;> simp [x₁]
        have hnot : ¬ ∀ x : Fin 4, x ∈ (Finset.univ.erase k : Finset (Fin 4)) → (i₀ x).val = m.val := by
          intro h
          apply hmm
          ext
          have h1 := h x₁ (Finset.mem_erase.mpr ⟨hx₁, Finset.mem_univ _⟩)
          simp [i₀, hx₁] at h1
          exact h1.symm
        rw [ite_eq_right hnot]
      · intro hm; exact absurd (Finset.mem_univ m₀) hm
    · intro i _ hii₀
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hm_prop
      · rw [mul_one]
        have hne_i : ∃ x : Fin 4, x ≠ k ∧ i x ≠ i₀ x := by
          by_contra h
          push Not at h
          apply hii₀
          ext x
          by_cases hxk : x = k
          · have hi_lt := (i x).isLt
            have hi0_lt := (i₀ x).isLt
            simp only [hxk, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hi_lt hi0_lt
            omega
          · exact congrArg Fin.val (h x hxk)
        obtain ⟨x, hxk, hxne⟩ := hne_i
        have hix_eq : (i x).val = m.val := hm_prop x (Finset.mem_erase.mpr ⟨hxk, Finset.mem_univ _⟩)
        have hval_ne : (i x).val ≠ m₀.val := by
          intro hval
          apply hxne
          ext
          simp [i₀, hxk, hval]
        have hgate0 : cw4Gate k d x (j x) (i x) = 0 := by
          have hm_x := hm₀ x hxk
          simp [cw4Gate, hxk, hm_x, hix_eq]
          omega
        exact Finset.prod_eq_zero (Finset.mem_univ x) hgate0
      · rw [mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm_prop
    · rw [mul_one]
      have hbad : ∃ x : Fin 4, cw4Gate k d x (j x) (i x) = 0 := by
        by_cases hjk : (j k).val = 0
        · have hnot : ¬ ∀ x : Fin 4, x ≠ k → (j x).val = m.val + 1 := fun h => hcond ⟨hjk, m, h⟩
          push Not at hnot
          obtain ⟨x, hxk, hxne⟩ := hnot
          refine ⟨x, ?_⟩
          have hix := hm_prop x (Finset.mem_erase.mpr ⟨hxk, Finset.mem_univ _⟩)
          simp [cw4Gate, hxk, hix, hxne]
        · exact ⟨k, by simp [cw4Gate, hjk]⟩
      obtain ⟨x, hx0⟩ := hbad
      exact Finset.prod_eq_zero (Finset.mem_univ x) hx0
    · rw [mul_zero]

private lemma cw4_eq_restrict_dsum (d : ℕ) (hd : 2 ≤ d) :
    ∃ (f : ∀ x : Fin 4, Matrix (Fin d)
      (Fin ((if x ∈ (Finset.univ.erase 0 : Finset (Fin 4)) then d - 1 else 1) +
            ((if x ∈ (Finset.univ.erase 1 : Finset (Fin 4)) then d - 1 else 1) +
             ((if x ∈ (Finset.univ.erase 2 : Finset (Fin 4)) then d - 1 else 1) +
              (if x ∈ (Finset.univ.erase 3 : Finset (Fin 4)) then d - 1 else 1))))) ℂ),
      PlacedTensor.restrict f
        (PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase (0 : Fin 4)) (d - 1))
          (PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase (1 : Fin 4)) (d - 1))
            (PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase (2 : Fin 4)) (d - 1))
              (PlacedTensor.sharedIndex (Finset.univ.erase (3 : Fin 4)) (d - 1))))) = littleCW4 d := by
  let n₀ : BondProfile (Fin 4) := fun x => if x ∈ (Finset.univ.erase (0 : Fin 4)) then d - 1 else 1
  let n₁ : BondProfile (Fin 4) := fun x => if x ∈ (Finset.univ.erase (1 : Fin 4)) then d - 1 else 1
  let n₂ : BondProfile (Fin 4) := fun x => if x ∈ (Finset.univ.erase (2 : Fin 4)) then d - 1 else 1
  let n₃ : BondProfile (Fin 4) := fun x => if x ∈ (Finset.univ.erase (3 : Fin 4)) then d - 1 else 1
  let f : ∀ x : Fin 4, Matrix (Fin d) (Fin (n₀ x + (n₁ x + (n₂ x + n₃ x)))) ℂ :=
    fun x => Matrix.of fun r c =>
      if h0 : c.val < n₀ x then cw4Gate 0 d x r ⟨c.val, h0⟩
      else if h1 : c.val - n₀ x < n₁ x then cw4Gate 1 d x r ⟨c.val - n₀ x, h1⟩
      else if h2 : c.val - n₀ x - n₁ x < n₂ x then cw4Gate 2 d x r ⟨c.val - n₀ x - n₁ x, h2⟩
      else cw4Gate 3 d x r ⟨c.val - n₀ x - n₁ x - n₂ x,
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
          (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1)
            (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h0) c.isLt))⟩
  refine ⟨f, ?_⟩
  ext j
  rw [restrict_dsum4, restrict_dsum4, restrict_dsum4]
  simp only [Matrix.of_apply]
  have hf0 : ∀ (hpf : ∀ x (c : Fin (n₀ x)), c.val < n₀ x + (n₁ x + (n₂ x + n₃ x))),
      PlacedTensor.restrict (fun x => Matrix.of fun r c => f x r ⟨c.val, hpf x c⟩)
      (PlacedTensor.sharedIndex (Finset.univ.erase (0 : Fin 4)) (d - 1)) j =
      PlacedTensor.restrict (cw4Gate 0 d)
        (PlacedTensor.sharedIndex (Finset.univ.erase (0 : Fin 4)) (d - 1)) j := by
    intro hpf; congr 1; ext x r c; simp [f]
  have hf1 : ∀ (hpf : ∀ x (c : Fin (n₁ x)), n₀ x + c.val < n₀ x + (n₁ x + (n₂ x + n₃ x))),
      PlacedTensor.restrict (fun x => Matrix.of fun r c => f x r ⟨n₀ x + c.val, hpf x c⟩)
      (PlacedTensor.sharedIndex (Finset.univ.erase (1 : Fin 4)) (d - 1)) j =
      PlacedTensor.restrict (cw4Gate 1 d)
        (PlacedTensor.sharedIndex (Finset.univ.erase (1 : Fin 4)) (d - 1)) j := by
    intro hpf; congr 1; ext x r c
    have hnot : ¬ n₀ x + c.val < n₀ x := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hlt : n₀ x + c.val - n₀ x < n₁ x := by rw [Nat.add_sub_cancel_left]; exact c.isLt
    simp only [f, Matrix.of_apply, dite_eq_right hnot, dite_eq_left hlt]
    congr 1; ext; exact Nat.add_sub_cancel_left _ _
  have hf2 : ∀ (hpf : ∀ x (c : Fin (n₂ x)), n₀ x + (n₁ x + c.val) < n₀ x + (n₁ x + (n₂ x + n₃ x))),
      PlacedTensor.restrict (fun x => Matrix.of fun r c => f x r ⟨n₀ x + (n₁ x + c.val), hpf x c⟩)
      (PlacedTensor.sharedIndex (Finset.univ.erase (2 : Fin 4)) (d - 1)) j =
      PlacedTensor.restrict (cw4Gate 2 d)
        (PlacedTensor.sharedIndex (Finset.univ.erase (2 : Fin 4)) (d - 1)) j := by
    intro hpf; congr 1; ext x r c
    have hnot0 : ¬ n₀ x + (n₁ x + c.val) < n₀ x := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hnot1 : ¬ n₀ x + (n₁ x + c.val) - n₀ x < n₁ x := by
      rw [Nat.add_sub_cancel_left]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hlt2 : n₀ x + (n₁ x + c.val) - n₀ x - n₁ x < n₂ x := by
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; exact c.isLt
    simp only [f, Matrix.of_apply, dite_eq_right hnot0, dite_eq_right hnot1, dite_eq_left hlt2]
    congr 1; apply Fin.ext; dsimp only; simp only [Nat.add_sub_cancel_left]
  have hf3 : ∀ (hpf : ∀ x (c : Fin (n₃ x)), n₀ x + (n₁ x + (n₂ x + c.val)) < n₀ x + (n₁ x + (n₂ x + n₃ x))),
      PlacedTensor.restrict (fun x => Matrix.of fun r c => f x r ⟨n₀ x + (n₁ x + (n₂ x + c.val)), hpf x c⟩)
      (PlacedTensor.sharedIndex (Finset.univ.erase (3 : Fin 4)) (d - 1)) j =
      PlacedTensor.restrict (cw4Gate 3 d)
        (PlacedTensor.sharedIndex (Finset.univ.erase (3 : Fin 4)) (d - 1)) j := by
    intro hpf; congr 1; ext x r c
    have hnot0 : ¬ n₀ x + (n₁ x + (n₂ x + c.val)) < n₀ x := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hnot1 : ¬ n₀ x + (n₁ x + (n₂ x + c.val)) - n₀ x < n₁ x := by
      rw [Nat.add_sub_cancel_left]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hnot2 : ¬ n₀ x + (n₁ x + (n₂ x + c.val)) - n₀ x - n₁ x < n₂ x := by
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [f, Matrix.of_apply, dite_eq_right hnot0, dite_eq_right hnot1, dite_eq_right hnot2]
    congr 1; apply Fin.ext; dsimp only; simp only [Nat.add_sub_cancel_left]
  rw [hf0 _, hf1 _, hf2 _, hf3 _]
  rw [restrict_sharedIndex_erase 0 d hd j, restrict_sharedIndex_erase 1 d hd j,
    restrict_sharedIndex_erase 2 d hd j, restrict_sharedIndex_erase 3 d hd j]
  unfold littleCW4
  clear hf0 hf1 hf2 hf3 f n₀ n₁ n₂ n₃
  have hc_iff : ∀ k : Fin 4,
      ((j k).val = 0 ∧ ∃ m : Fin (d - 1), ∀ x : Fin 4, x ≠ k → (j x).val = m.val + 1) ↔
      ((j k).val = 0 ∧ ∃ v : ℕ, 0 < v ∧ v < d ∧ ∀ x : Fin 4, x ≠ k → (j x).val = v) := by
    intro k
    constructor
    · rintro ⟨hk, m, hm⟩
      exact ⟨hk, m.val + 1, Nat.succ_pos _, by omega, hm⟩
    · rintro ⟨hk, v, hv0, hvd, hv⟩
      exact ⟨hk, ⟨v - 1, by omega⟩, fun x hx => by dsimp only; have := hv x hx; omega⟩
  have h0_iff : ((j 0).val = 0 ∧ ∃ m : Fin (d - 1), ∀ x : Fin 4, x ≠ 0 → (j x).val = m.val + 1) ↔
      ((j 0).val = 0 ∧ 0 < (j 1).val ∧ (j 1).val = (j 2).val ∧ (j 2).val = (j 3).val) := by
    rw [hc_iff 0]
    constructor
    · rintro ⟨hj0, v, hv0, _, hv⟩
      exact ⟨hj0, by rw [hv 1 (by decide)]; exact hv0,
        (hv 1 (by decide)).trans (hv 2 (by decide)).symm,
        (hv 2 (by decide)).trans (hv 3 (by decide)).symm⟩
    · rintro ⟨hj0, h1pos, h12, h23⟩
      refine ⟨hj0, (j 1).val, h1pos, (j 1).isLt, fun x hx => ?_⟩
      fin_cases x
      · exact absurd rfl hx
      · rfl
      · exact h12.symm
      · exact (h12.trans h23).symm
  have h1_iff : ((j 1).val = 0 ∧ ∃ m : Fin (d - 1), ∀ x : Fin 4, x ≠ 1 → (j x).val = m.val + 1) ↔
      ((j 1).val = 0 ∧ 0 < (j 0).val ∧ (j 0).val = (j 2).val ∧ (j 2).val = (j 3).val) := by
    rw [hc_iff 1]
    constructor
    · rintro ⟨hj1, v, hv0, _, hv⟩
      exact ⟨hj1, by rw [hv 0 (by decide)]; exact hv0,
        (hv 0 (by decide)).trans (hv 2 (by decide)).symm,
        (hv 2 (by decide)).trans (hv 3 (by decide)).symm⟩
    · rintro ⟨hj1, h0pos, h02, h23⟩
      refine ⟨hj1, (j 0).val, h0pos, (j 0).isLt, fun x hx => ?_⟩
      fin_cases x
      · rfl
      · exact absurd rfl hx
      · exact h02.symm
      · exact (h02.trans h23).symm
  have h2_iff : ((j 2).val = 0 ∧ ∃ m : Fin (d - 1), ∀ x : Fin 4, x ≠ 2 → (j x).val = m.val + 1) ↔
      ((j 2).val = 0 ∧ 0 < (j 0).val ∧ (j 0).val = (j 1).val ∧ (j 1).val = (j 3).val) := by
    rw [hc_iff 2]
    constructor
    · rintro ⟨hj2, v, hv0, _, hv⟩
      exact ⟨hj2, by rw [hv 0 (by decide)]; exact hv0,
        (hv 0 (by decide)).trans (hv 1 (by decide)).symm,
        (hv 1 (by decide)).trans (hv 3 (by decide)).symm⟩
    · rintro ⟨hj2, h0pos, h01, h13⟩
      refine ⟨hj2, (j 0).val, h0pos, (j 0).isLt, fun x hx => ?_⟩
      fin_cases x
      · rfl
      · exact h01.symm
      · exact absurd rfl hx
      · exact (h01.trans h13).symm
  have h3_iff : ((j 3).val = 0 ∧ ∃ m : Fin (d - 1), ∀ x : Fin 4, x ≠ 3 → (j x).val = m.val + 1) ↔
      ((j 3).val = 0 ∧ 0 < (j 0).val ∧ (j 0).val = (j 1).val ∧ (j 1).val = (j 2).val) := by
    rw [hc_iff 3]
    constructor
    · rintro ⟨hj3, v, hv0, _, hv⟩
      exact ⟨hj3, by rw [hv 0 (by decide)]; exact hv0,
        (hv 0 (by decide)).trans (hv 1 (by decide)).symm,
        (hv 1 (by decide)).trans (hv 2 (by decide)).symm⟩
    · rintro ⟨hj3, h0pos, h01, h12⟩
      refine ⟨hj3, (j 0).val, h0pos, (j 0).isLt, fun x hx => ?_⟩
      fin_cases x
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact absurd rfl hx
  rw [if_congr h0_iff rfl rfl, if_congr h1_iff rfl rfl,
    if_congr h2_iff rfl rfl, if_congr h3_iff rfl rfl]
  dsimp only
  have hdisj : ∀ (P0 P1 P2 P3 : Prop) [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3]
      [Decidable (P0 ∨ P1 ∨ P2 ∨ P3)],
      (P0 → ¬P1) → (P0 → ¬P2) → (P0 → ¬P3) → (P1 → ¬P2) → (P1 → ¬P3) → (P2 → ¬P3) →
      (if P0 then (1 : ℂ) else 0) +
        ((if P1 then 1 else 0) + ((if P2 then 1 else 0) + (if P3 then 1 else 0))) =
      if P0 ∨ P1 ∨ P2 ∨ P3 then 1 else 0 := by
    intro P0 P1 P2 P3 _ _ _ _ _ h01 h02 h03 h12 h13 h23
    by_cases p0 : P0
    · simp [p0, h01 p0, h02 p0, h03 p0]
    · by_cases p1 : P1
      · simp [p0, p1, h12 p1, h13 p1]
      · by_cases p2 : P2
        · simp [p0, p1, p2, h23 p2]
        · by_cases p3 : P3 <;> simp [p0, p1, p2, p3]
  refine hdisj _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩; omega
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩; omega
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩; omega
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩; omega
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩; omega
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩; omega

/-- **Curvature-Sensitive 4-Party Holographic Separation:**
On any `CroftonSpace X`, for a convex cyclic square `(emb 0, emb 1, emb 2, emb 3)` of side `L`
and diagonals `D_diag`:
1. `littleCW4 d` has `softRank ≤ (L + D_diag / 2) · log₂(d - 1) + (2L) · log₂ 4`.
2. True 4-way synchronization `D_{0,1,2,3}(d)` has `softRank = (2L) · log₂ d`. -/
theorem cw4_curvature_phase_shift {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 4 ↪ X)
    (L D_diag : ℝ) (hL : 0 < L) (_hD : 0 < D_diag)
    (hmeas : ∀ i : Fin 4, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb i) = false})
    (hcross : CroftonSpace.mu (crossingWalls (emb 0) (emb 1) (emb 2) (emb 3)) = 0)
    (hsides : croftonDist (emb 0) (emb 1) = L ∧ croftonDist (emb 1) (emb 2) = L ∧
              croftonDist (emb 2) (emb 3) = L ∧ croftonDist (emb 3) (emb 0) = L)
    (hdiags : croftonDist (emb 0) (emb 2) = D_diag ∧ croftonDist (emb 1) (emb 3) = D_diag)
    (d : ℕ) (hd : 2 ≤ d) :
    softRank sys emb (littleCW4 d) ≤
      (L + D_diag / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + (2 * L) * Real.logb 2 4 ∧
    softRank sys emb (PlacedTensor.sharedIndex Finset.univ d) =
      (2 * L) * Real.logb 2 (d : ℝ) := by
  have huniv_eq : Finset.univ.map emb = ({emb 0, emb 1, emb 2, emb 3} : Finset X) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hΔ₄ : croftonWidth (Finset.univ.map emb) = 2 * L := by
    rw [huniv_eq]
    rw [croftonWidth_convex_quad (emb 0) (emb 1) (emb 2) (emb 3)]
    · rw [hsides.1, hsides.2.1, hsides.2.2.1, hsides.2.2.2]; ring
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hmeas _
    · exact hcross
  have hΔ₄_pos : 0 < 2 * L := by positivity
  have hsecond : softRank sys emb (PlacedTensor.sharedIndex Finset.univ d) =
      (2 * L) * Real.logb 2 (d : ℝ) := by
    unfold softRank
    rw [sys.calib_shared emb Finset.univ d (by omega) (by simpa [hΔ₄] using hΔ₄_pos)]
    rw [hΔ₄, div_self hΔ₄_pos.ne', Real.rpow_one]
  refine ⟨?_, hsecond⟩
  have hface_w : ∀ k : Fin 4,
      croftonWidth ((Finset.univ.erase k).map emb) = L + D_diag / 2 := by
    intro k
    have htri : ∀ a b c : Fin 4,
        (Finset.univ.erase k).map emb = {emb a, emb b, emb c} →
        croftonDist (emb a) (emb b) + croftonDist (emb b) (emb c) + croftonDist (emb a) (emb c) = 2 * L + D_diag →
        croftonWidth ((Finset.univ.erase k).map emb) = L + D_diag / 2 := by
      intro a b c hmap hsum
      rw [hmap, croftonWidth_triple (emb a) (emb b) (emb c)]
      · rw [hsum]; ring
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact hmeas _
    fin_cases k <;> dsimp only
    · apply htri 1 2 3 (by
        change (Finset.univ.erase (0 : Fin 4)).map emb = {emb 1, emb 2, emb 3}
        rw [show (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} by decide]
        simp [Finset.map_insert])
      rw [hsides.2.1, hsides.2.2.1, hdiags.2]; ring
    · apply htri 0 2 3 (by
        change (Finset.univ.erase (1 : Fin 4)).map emb = {emb 0, emb 2, emb 3}
        rw [show (Finset.univ.erase (1 : Fin 4) : Finset (Fin 4)) = {0, 2, 3} by decide]
        simp [Finset.map_insert])
      rw [hdiags.1, hsides.2.2.1, croftonDist_symm (emb 0) (emb 3), hsides.2.2.2]; ring
    · apply htri 0 1 3 (by
        change (Finset.univ.erase (2 : Fin 4)).map emb = {emb 0, emb 1, emb 3}
        rw [show (Finset.univ.erase (2 : Fin 4) : Finset (Fin 4)) = {0, 1, 3} by decide]
        simp [Finset.map_insert])
      rw [hsides.1, hdiags.2, croftonDist_symm (emb 0) (emb 3), hsides.2.2.2]; ring
    · apply htri 0 1 2 (by
        change (Finset.univ.erase (3 : Fin 4)).map emb = {emb 0, emb 1, emb 2}
        rw [show (Finset.univ.erase (3 : Fin 4) : Finset (Fin 4)) = {0, 1, 2} by decide]
        simp [Finset.map_insert])
      rw [hsides.1, hsides.2.1, hdiags.1]; ring
  obtain ⟨f, hf⟩ := cw4_eq_restrict_dsum d hd
  have hphi_le : sys.phi emb _ (littleCW4 d) ≤
      4 * ((d - 1 : ℕ) : ℝ) ^ ((L + D_diag / 2) / (2 * L)) := by
    rw [← hf]
    have hΔpos' : 0 < croftonWidth (Finset.univ.map emb) := by simpa [hΔ₄] using hΔ₄_pos
    calc
      sys.phi emb _ (PlacedTensor.restrict f _)
          ≤ sys.phi emb _ (PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase (0 : Fin 4)) (d - 1))
              (PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase (1 : Fin 4)) (d - 1))
                (PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase (2 : Fin 4)) (d - 1))
                  (PlacedTensor.sharedIndex (Finset.univ.erase (3 : Fin 4)) (d - 1))))) :=
            sys.mono_restrict emb f _
      _ = sys.phi emb _ (PlacedTensor.sharedIndex (Finset.univ.erase (0 : Fin 4)) (d - 1)) +
          (sys.phi emb _ (PlacedTensor.sharedIndex (Finset.univ.erase (1 : Fin 4)) (d - 1)) +
           (sys.phi emb _ (PlacedTensor.sharedIndex (Finset.univ.erase (2 : Fin 4)) (d - 1)) +
            sys.phi emb _ (PlacedTensor.sharedIndex (Finset.univ.erase (3 : Fin 4)) (d - 1)))) := by
            rw [sys.add_dsum _ _ _ hΔpos', sys.add_dsum _ _ _ hΔpos',
                sys.add_dsum _ _ _ hΔpos']
      _ = 4 * ((d - 1 : ℕ) : ℝ) ^ ((L + D_diag / 2) / (2 * L)) := by
            have hd1 : 0 < d - 1 := by omega
            rw [sys.calib_shared emb (Finset.univ.erase 0) (d - 1) hd1 hΔpos',
                sys.calib_shared emb (Finset.univ.erase 1) (d - 1) hd1 hΔpos',
                sys.calib_shared emb (Finset.univ.erase 2) (d - 1) hd1 hΔpos',
                sys.calib_shared emb (Finset.univ.erase 3) (d - 1) hd1 hΔpos',
                hface_w 0, hface_w 1, hface_w 2, hface_w 3, hΔ₄]
            ring
  have hphi_nn : 0 ≤ sys.phi emb _ (littleCW4 d) := sys.phi_nonneg emb _ (littleCW4 d)
  rcases eq_or_lt_of_le hphi_nn with hzero | hpos
  · unfold softRank
    rw [← hzero, Real.logb_zero, mul_zero]
    have hd1_ge : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    have hlog_d1 : 0 ≤ Real.logb 2 ((d - 1 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) hd1_ge
    have hlog_4 : 0 ≤ Real.logb 2 (4 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
    positivity
  · have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hphi_le
    rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos hd1_pos _).ne',
        Real.logb_rpow_eq_mul_logb_of_pos hd1_pos] at hlog_le
    unfold softRank
    rw [hΔ₄]
    calc
      (2 * L) * Real.logb 2 (sys.phi emb (fun _ => d) (littleCW4 d))
          ≤ (2 * L) * (Real.logb 2 4 + (L + D_diag / 2) / (2 * L) * Real.logb 2 ((d - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le hΔ₄_pos.le
      _ = (L + D_diag / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + (2 * L) * Real.logb 2 4 := by
            field_simp [hΔ₄_pos.ne']
            ring

/-- **Hyperbolic Ideal Limit Separation at `d = 254`:**
When bulk-diving diagonals satisfy `D_diag = L` (`Δ₃ = 3/2 L`, `Δ₄ = 2L`), strict 4-party
holographic separation already occurs at bond dimension `d = 254` (since `254⁴ > 256 · 253³`). -/
theorem cw4_strict_separation_hyperbolic_ideal_at_254 {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 4 ↪ X)
    (L : ℝ) (hL : 0 < L)
    (hmeas : ∀ i : Fin 4, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb i) = false})
    (hcross : CroftonSpace.mu (crossingWalls (emb 0) (emb 1) (emb 2) (emb 3)) = 0)
    (hsides : croftonDist (emb 0) (emb 1) = L ∧ croftonDist (emb 1) (emb 2) = L ∧
              croftonDist (emb 2) (emb 3) = L ∧ croftonDist (emb 3) (emb 0) = L)
    (hdiags : croftonDist (emb 0) (emb 2) = L ∧ croftonDist (emb 1) (emb 3) = L) :
    softRank sys emb (littleCW4 254) <
      softRank sys emb (PlacedTensor.sharedIndex Finset.univ 254) := by
  have hsep := cw4_curvature_phase_shift sys emb L L hL hL hmeas hcross hsides hdiags 254 (by decide)
  norm_num at hsep
  have hnum : (4 : ℝ) ^ 4 * (253 : ℝ) ^ 3 < (254 : ℝ) ^ 4 := by norm_num
  have hlog : Real.logb 2 ((4 : ℝ) ^ 4 * (253 : ℝ) ^ 3) < Real.logb 2 ((254 : ℝ) ^ 4) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hnum
  rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog
  have hineq : (L + L / 2) * Real.logb 2 (253 : ℝ) + (2 * L) * Real.logb 2 4 <
      (2 * L) * Real.logb 2 (254 : ℝ) := by
    have hscaled := mul_lt_mul_of_pos_left hlog (by positivity : 0 < L / 2)
    linarith
  linarith [hsep.1, hsep.2, hineq]

/-- **Flat Euclidean `ℝ²` Upper Bound Has NOT Crossed Over at `d = 254`:**
With Euclidean diagonal `D_diag = √2 L`, the 3-way sub-triangle upper bound at `d = 254`
strictly exceeds the 4-way GHZ cost `2L log₂ 254` (flat crossover happens only at `d* = 12911`). -/
theorem cw4_flat_upper_exceeds_ghz_at_254 (L : ℝ) (hL : 0 < L) :
    (2 * L) * Real.logb 2 (254 : ℝ) <
      (L + Real.sqrt 2 * L / 2) * Real.logb 2 (253 : ℝ) + (2 * L) * Real.logb 2 4 := by
  have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hcoeff : (17 / 10 : ℝ) * L < L + Real.sqrt 2 * L / 2 := by nlinarith
  have hlog253 : 0 < Real.logb 2 (253 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hpow : (254 : ℝ) ^ 20 < (4 : ℝ) ^ 20 * (253 : ℝ) ^ 17 := by norm_num
  have hlog : Real.logb 2 ((254 : ℝ) ^ 20) < Real.logb 2 ((4 : ℝ) ^ 20 * (253 : ℝ) ^ 17) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog
  have hscaled := mul_lt_mul_of_pos_left hlog (by positivity : 0 < L / 10)
  have hmid : (2 * L) * Real.logb 2 254 < (17 / 10 * L) * Real.logb 2 253 + (2 * L) * Real.logb 2 4 := by
    linarith
  nlinarith

/-!
## 5. Concrete Finite-`ℍ` Regular Square Witness & Flat Comparison at `d = 360`
-/

/-- Explicit four-point regular hyperbolic square in `UpperHalfPlane` parametrized by `s > 1`:
`z₀ = (0, 1/s)`, `z₁ = ((s²-1)/(s²+1), 2s/(s²+1))`, `z₂ = (0, s)`, `z₃ = (-(s²-1)/(s²+1), 2s/(s²+1))`.
Every boundary geodesic side has hyperbolic length `L = arccosh((s²+1)² / (4s²))` and both
diagonals have hyperbolic length `D_diag = 2 ln s < L + ln 2`. -/
def hypRegularSquare (s : ℝ) (hs : 1 < s) : Fin 4 ↪ UpperHalfPlane where
  toFun
    | 0 => ⟨⟨0, 1 / s⟩, by change 0 < 1 / s; positivity⟩
    | 1 => ⟨⟨(s ^ 2 - 1) / (s ^ 2 + 1), 2 * s / (s ^ 2 + 1)⟩, by
        change 0 < 2 * s / (s ^ 2 + 1); positivity⟩
    | 2 => ⟨⟨0, s⟩, by change 0 < s; linarith⟩
    | 3 => ⟨⟨-(s ^ 2 - 1) / (s ^ 2 + 1), 2 * s / (s ^ 2 + 1)⟩, by
        change 0 < 2 * s / (s ^ 2 + 1); positivity⟩
  inj' := by
    have hs1 : s ^ 2 - 1 ≠ 0 := by nlinarith
    have hs2 : 0 < s ^ 2 + 1 := by positivity
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · have hre := congrArg UpperHalfPlane.re h
      change (0 : ℝ) = (s ^ 2 - 1) / (s ^ 2 + 1) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · have him := congrArg UpperHalfPlane.im h
      change 1 / s = s at him
      have : s ^ 2 = 1 := by field_simp at him; linarith
      nlinarith
    · have hre := congrArg UpperHalfPlane.re h
      change (0 : ℝ) = -(s ^ 2 - 1) / (s ^ 2 + 1) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · have hre := congrArg UpperHalfPlane.re h
      change (s ^ 2 - 1) / (s ^ 2 + 1) = (0 : ℝ) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · rfl
    · have hre := congrArg UpperHalfPlane.re h
      change (s ^ 2 - 1) / (s ^ 2 + 1) = (0 : ℝ) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · have hre := congrArg UpperHalfPlane.re h
      change (s ^ 2 - 1) / (s ^ 2 + 1) = -(s ^ 2 - 1) / (s ^ 2 + 1) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · have him := congrArg UpperHalfPlane.im h
      change s = 1 / s at him
      have : s ^ 2 = 1 := by field_simp at him; linarith
      nlinarith
    · have hre := congrArg UpperHalfPlane.re h
      change (0 : ℝ) = (s ^ 2 - 1) / (s ^ 2 + 1) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · rfl
    · have hre := congrArg UpperHalfPlane.re h
      change (0 : ℝ) = -(s ^ 2 - 1) / (s ^ 2 + 1) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · have hre := congrArg UpperHalfPlane.re h
      change -(s ^ 2 - 1) / (s ^ 2 + 1) = (0 : ℝ) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · have hre := congrArg UpperHalfPlane.re h
      change -(s ^ 2 - 1) / (s ^ 2 + 1) = (s ^ 2 - 1) / (s ^ 2 + 1) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · have hre := congrArg UpperHalfPlane.re h
      change -(s ^ 2 - 1) / (s ^ 2 + 1) = (0 : ℝ) at hre
      have : s ^ 2 - 1 = 0 := by field_simp [hs2.ne'] at hre; linarith
      exact absurd this hs1
    · rfl

/-- No hyperbolic semicircle geodesic puts `{emb 0, emb 2}` on one side and `{emb 1, emb 3}` on
the other (`crossingWalls = ∅`), proved by an exact convex quadratic combination identity. -/
theorem hypRegularSquare_crossingWalls_empty (s : ℝ) (hs : 1 < s) :
    let emb := hypRegularSquare s hs
    crossingWalls (emb 0) (emb 1) (emb 2) (emb 3) = ∅ := by
  intro emb
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨u, v⟩ ⟨h02, h13, h01⟩
  let Q : UpperHalfPlane → ℝ := fun z => (z.re - u) * (z.re - v) + z.im ^ 2
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 + 1 := by positivity
  have hpoly1 : (1 / 2 : ℝ) * (Q (emb 1) + Q (emb 3)) = 1 + u * v := by
    simp only [Q, emb, hypRegularSquare]
    change (1 / 2 : ℝ) * ((((s ^ 2 - 1) / (s ^ 2 + 1) - u) * ((s ^ 2 - 1) / (s ^ 2 + 1) - v) +
      (2 * s / (s ^ 2 + 1)) ^ 2) + ((-(s ^ 2 - 1) / (s ^ 2 + 1) - u) *
      (-(s ^ 2 - 1) / (s ^ 2 + 1) - v) + (2 * s / (s ^ 2 + 1)) ^ 2)) = 1 + u * v
    field_simp [hs2.ne']
    ring
  have hpoly2 : (s ^ 2 / (s ^ 2 + 1)) * Q (emb 0) + (1 / (s ^ 2 + 1)) * Q (emb 2) = 1 + u * v := by
    simp only [Q, emb, hypRegularSquare]
    change (s ^ 2 / (s ^ 2 + 1)) * ((0 - u) * (0 - v) + (1 / s) ^ 2) +
      (1 / (s ^ 2 + 1)) * ((0 - u) * (0 - v) + s ^ 2) = 1 + u * v
    field_simp [hs0.ne', hs2.ne']
    ring
  have h0_eq : (CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 0) = true) ↔
      u < v ∧ Q (emb 0) < 0 := by
    change (hypSide (u, v) (emb 0) = true) ↔ _
    rw [hypSide_eq_true]; rfl
  have h1_eq : (CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 1) = true) ↔
      u < v ∧ Q (emb 1) < 0 := by
    change (hypSide (u, v) (emb 1) = true) ↔ _
    rw [hypSide_eq_true]; rfl
  have h2_eq : (CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 2) = true) ↔
      u < v ∧ Q (emb 2) < 0 := by
    change (hypSide (u, v) (emb 2) = true) ↔ _
    rw [hypSide_eq_true]; rfl
  have h3_eq : (CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 3) = true) ↔
      u < v ∧ Q (emb 3) < 0 := by
    change (hypSide (u, v) (emb 3) = true) ↔ _
    rw [hypSide_eq_true]; rfl
  cases hs0b : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 0)
  · have hs1b : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 1) = true := by
      cases hc : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 1)
      · exact absurd (hs0b.trans hc.symm) h01
      · rfl
    have hs2b : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 2) = false := h02.symm.trans hs0b
    have hs3b : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 3) = true := h13.symm.trans hs1b
    obtain ⟨huv, hq1⟩ := h1_eq.mp hs1b
    obtain ⟨_, hq3⟩ := h3_eq.mp hs3b
    have hq0 : 0 ≤ Q (emb 0) := by
      by_contra hlt
      exact absurd (h0_eq.mpr ⟨huv, not_le.mp hlt⟩) (by simp [hs0b])
    have hq2 : 0 ≤ Q (emb 2) := by
      by_contra hlt
      exact absurd (h2_eq.mpr ⟨huv, not_le.mp hlt⟩) (by simp [hs2b])
    have hneg : (1 / 2 : ℝ) * (Q (emb 1) + Q (emb 3)) < 0 := by linarith
    have hnonneg : 0 ≤ (s ^ 2 / (s ^ 2 + 1)) * Q (emb 0) + (1 / (s ^ 2 + 1)) * Q (emb 2) :=
      add_nonneg (mul_nonneg (by positivity) hq0) (mul_nonneg (by positivity) hq2)
    linarith
  · have hs1b : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 1) = false := by
      cases hc : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 1)
      · rfl
      · exact absurd (hs0b.trans hc.symm) h01
    have hs2b : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 2) = true := h02.symm.trans hs0b
    have hs3b : CroftonSpace.side (X := UpperHalfPlane) (u, v) (emb 3) = false := h13.symm.trans hs1b
    obtain ⟨huv, hq0⟩ := h0_eq.mp hs0b
    obtain ⟨_, hq2⟩ := h2_eq.mp hs2b
    have hq1 : 0 ≤ Q (emb 1) := by
      by_contra hlt
      exact absurd (h1_eq.mpr ⟨huv, not_le.mp hlt⟩) (by simp [hs1b])
    have hq3 : 0 ≤ Q (emb 3) := by
      by_contra hlt
      exact absurd (h3_eq.mpr ⟨huv, not_le.mp hlt⟩) (by simp [hs3b])
    have hneg : (s ^ 2 / (s ^ 2 + 1)) * Q (emb 0) + (1 / (s ^ 2 + 1)) * Q (emb 2) < 0 :=
      add_neg (mul_neg_of_pos_of_neg (by positivity) hq0)
        (mul_neg_of_pos_of_neg (by positivity) hq2)
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (Q (emb 1) + Q (emb 3)) := by linarith
    linarith

/-- Exact calibrated hyperbolic Crofton geometry of `hypRegularSquare s hs`:
all four sides equal `L = arccosh((s²+1)²/(4s²)) > 0`, both diagonals equal
`D_diag = 2 ln s > 0`, and `D_diag < L + ln 2`. -/
theorem hypRegularSquare_crofton_geometry (s : ℝ) (hs : 1 < s) :
    let emb := hypRegularSquare s hs
    let L := Real.arcosh (((s ^ 2 + 1) ^ 2) / (4 * s ^ 2))
    let D_diag := 2 * Real.log s
    0 < L ∧ 0 < D_diag ∧ D_diag < L + Real.log 2 ∧
      (croftonDist (emb 0) (emb 1) = L ∧ croftonDist (emb 1) (emb 2) = L ∧
       croftonDist (emb 2) (emb 3) = L ∧ croftonDist (emb 3) (emb 0) = L) ∧
      (croftonDist (emb 0) (emb 2) = D_diag ∧ croftonDist (emb 1) (emb 3) = D_diag) := by
  intro emb L D_diag
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 + 1 := by positivity
  have hratio_gt1 : 1 < ((s ^ 2 + 1) ^ 2) / (4 * s ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]
  have hL : 0 < L := Real.arcosh_pos hratio_gt1
  have hD : 0 < D_diag := by
    change 0 < 2 * Real.log s
    exact mul_pos (by norm_num) (Real.log_pos hs)
  have hcoshL : Real.cosh L = ((s ^ 2 + 1) ^ 2) / (4 * s ^ 2) :=
    Real.cosh_arcosh hratio_gt1.le
  have hcoshD : Real.cosh D_diag = (s ^ 4 + 1) / (2 * s ^ 2) := by
    change Real.cosh (2 * Real.log s) = _
    rw [Real.cosh_eq, show (2 : ℝ) * Real.log s = ((2 : ℕ) : ℝ) * Real.log s by norm_num,
      Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hs0]
    field_simp [hs0.ne']
  have hD_lt : D_diag < L + Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine (Real.cosh_strictMonoOn.lt_iff_lt (le_of_lt hD) (add_nonneg hL.le hlog2.le)).mp ?_
    have hexp_neg_lt1 : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsinh_gt : Real.cosh L - 1 < Real.sinh L := by
      have hsub : Real.cosh L - Real.sinh L = Real.exp (-L) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      linarith
    have hcosh_log2 : Real.cosh (Real.log 2) = 5 / 4 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hsinh_log2 : Real.sinh (Real.log 2) = 3 / 4 := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hadd : 2 * Real.cosh L - 3 / 4 < Real.cosh (L + Real.log 2) := by
      rw [Real.cosh_add, hcosh_log2, hsinh_log2]
      linarith
    have hdiff : Real.cosh D_diag = 2 * Real.cosh L - 1 := by
      rw [hcoshD, hcoshL]
      field_simp [hs0.ne']
      ring
    linarith
  have hc_sq : ∀ u v : ℂ, dist u v ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
    intro u v
    rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    ring
  have h01 : croftonDist (emb 0) (emb 1) = L := by
    rw [hyp_croftonDist_eq_dist]
    apply Real.cosh_injOn dist_nonneg hL.le
    rw [UpperHalfPlane.cosh_dist, hc_sq, hcoshL]
    change 1 + ((0 - (s ^ 2 - 1) / (s ^ 2 + 1)) ^ 2 + (1 / s - 2 * s / (s ^ 2 + 1)) ^ 2) /
      (2 * (1 / s) * (2 * s / (s ^ 2 + 1))) = (s ^ 2 + 1) ^ 2 / (4 * s ^ 2)
    field_simp [hs0.ne', hs2.ne']
    ring
  have h12 : croftonDist (emb 1) (emb 2) = L := by
    rw [hyp_croftonDist_eq_dist]
    apply Real.cosh_injOn dist_nonneg hL.le
    rw [UpperHalfPlane.cosh_dist, hc_sq, hcoshL]
    change 1 + (((s ^ 2 - 1) / (s ^ 2 + 1) - 0) ^ 2 + (2 * s / (s ^ 2 + 1) - s) ^ 2) /
      (2 * (2 * s / (s ^ 2 + 1)) * s) = (s ^ 2 + 1) ^ 2 / (4 * s ^ 2)
    field_simp [hs0.ne', hs2.ne']
    ring
  have h23 : croftonDist (emb 2) (emb 3) = L := by
    rw [hyp_croftonDist_eq_dist]
    apply Real.cosh_injOn dist_nonneg hL.le
    rw [UpperHalfPlane.cosh_dist, hc_sq, hcoshL]
    change 1 + ((0 - -(s ^ 2 - 1) / (s ^ 2 + 1)) ^ 2 + (s - 2 * s / (s ^ 2 + 1)) ^ 2) /
      (2 * s * (2 * s / (s ^ 2 + 1))) = (s ^ 2 + 1) ^ 2 / (4 * s ^ 2)
    field_simp [hs0.ne', hs2.ne']
    ring
  have h30 : croftonDist (emb 3) (emb 0) = L := by
    rw [hyp_croftonDist_eq_dist]
    apply Real.cosh_injOn dist_nonneg hL.le
    rw [UpperHalfPlane.cosh_dist, hc_sq, hcoshL]
    change 1 + ((-(s ^ 2 - 1) / (s ^ 2 + 1) - 0) ^ 2 + (2 * s / (s ^ 2 + 1) - 1 / s) ^ 2) /
      (2 * (2 * s / (s ^ 2 + 1)) * (1 / s)) = (s ^ 2 + 1) ^ 2 / (4 * s ^ 2)
    field_simp [hs0.ne', hs2.ne']
    ring
  have h02 : croftonDist (emb 0) (emb 2) = D_diag := by
    rw [hyp_croftonDist_eq_dist]
    apply Real.cosh_injOn dist_nonneg hD.le
    rw [UpperHalfPlane.cosh_dist, hc_sq, hcoshD]
    change 1 + (((0 : ℝ) - 0) ^ 2 + (1 / s - s) ^ 2) / (2 * (1 / s) * s) = (s ^ 4 + 1) / (2 * s ^ 2)
    field_simp [hs0.ne']
    ring
  have h13 : croftonDist (emb 1) (emb 3) = D_diag := by
    rw [hyp_croftonDist_eq_dist]
    apply Real.cosh_injOn dist_nonneg hD.le
    rw [UpperHalfPlane.cosh_dist, hc_sq, hcoshD]
    change 1 + (((s ^ 2 - 1) / (s ^ 2 + 1) - -(s ^ 2 - 1) / (s ^ 2 + 1)) ^ 2 +
      (2 * s / (s ^ 2 + 1) - 2 * s / (s ^ 2 + 1)) ^ 2) /
      (2 * (2 * s / (s ^ 2 + 1)) * (2 * s / (s ^ 2 + 1))) = (s ^ 4 + 1) / (2 * s ^ 2)
    field_simp [hs0.ne', hs2.ne']
    ring
  exact ⟨hL, hD, hD_lt, ⟨h01, h12, h23, h30⟩, ⟨h02, h13⟩⟩

/-- **Concrete Finite-`ℍ` Separation Witness at `d = 360`:**
On the explicit rational-coordinate regular square `hypRegularSquare 600` (`L ≈ 12.1007`,
`D_diag ≈ 12.7939`, critical `d* = 356`), `littleCW4 360` has strictly smaller `softRank` than
the 4-party GHZ tensor—whereas in flat `ℝ²` separation does not occur until `d* = 12,911`. -/
theorem hypRegularSquare_600_strict_separation_at_360
    (sys : CroftonSpectralSystem UpperHalfPlane) :
    let emb := hypRegularSquare 600 (by norm_num)
    softRank sys emb (littleCW4 360) <
      softRank sys emb (PlacedTensor.sharedIndex Finset.univ 360) := by
  intro emb
  let L : ℝ := Real.arcosh ((((600 : ℝ) ^ 2 + 1) ^ 2) / (4 * (600 : ℝ) ^ 2))
  let D_diag : ℝ := 2 * Real.log 600
  obtain ⟨hL, hD, hD_lt, hsides, hdiags⟩ := hypRegularSquare_crofton_geometry 600 (by norm_num)
  have hcross : CroftonSpace.mu (crossingWalls (emb 0) (emb 1) (emb 2) (emb 3)) = 0 := by
    rw [hypRegularSquare_crossingWalls_empty 600 (by norm_num), measure_empty]
  obtain ⟨hupper, hshared⟩ :=
    cw4_curvature_phase_shift sys emb L D_diag hL hD
      (fun i => measurableSet_hypSide_false (emb i)) hcross hsides hdiags 360 (by norm_num)
  rw [hshared]
  have h17log2 : 17 * Real.log 2 < L := by
    have hlog2_nn : 0 ≤ 17 * Real.log (2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
    refine (Real.cosh_strictMonoOn.lt_iff_lt hlog2_nn hL.le).mp ?_
    have hcosh17 : Real.cosh (17 * Real.log 2) =
        ((2 : ℝ) ^ 17 + ((2 : ℝ) ^ 17)⁻¹) / 2 := by
      rw [Real.cosh_eq, show (17 : ℝ) * Real.log 2 = ((17 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have hcoshL : Real.cosh L = (((600 : ℝ) ^ 2 + 1) ^ 2) / (4 * (600 : ℝ) ^ 2) := by
      apply Real.cosh_arcosh
      norm_num
    rw [hcosh17, hcoshL]
    norm_num
  have hcoef : L + D_diag / 2 < (26 / 17 : ℝ) * L := by
    have hD_lt' : D_diag < L + Real.log 2 := hD_lt
    linarith
  have hlog359_pos : 0 < Real.logb 2 ((360 - 1 : ℕ) : ℝ) := by
    have : ((360 - 1 : ℕ) : ℝ) = 359 := by norm_num
    rw [this]
    exact Real.logb_pos (by norm_num) (by norm_num)
  have hbound : (L + D_diag / 2) * Real.logb 2 ((360 - 1 : ℕ) : ℝ) + (2 * L) * Real.logb 2 4 <
      ((26 / 17 : ℝ) * L) * Real.logb 2 359 + (2 * L) * Real.logb 2 4 := by
    have hcast : ((360 - 1 : ℕ) : ℝ) = 359 := by norm_num
    rw [hcast] at hlog359_pos ⊢
    nlinarith
  have hpoly : (359 : ℝ) ^ 13 < (90 : ℝ) ^ 17 := by
    exact_mod_cast (by norm_num : 359 ^ 13 < 90 ^ 17)
  have hlog : Real.logb 2 ((359 : ℝ) ^ 13) < Real.logb 2 ((90 : ℝ) ^ 17) :=
    Real.logb_lt_logb (by norm_num) (pow_pos (by norm_num) 13) hpoly
  rw [Real.logb_pow, Real.logb_pow] at hlog
  push_cast at hlog
  have h360 : Real.logb 2 (360 : ℝ) = Real.logb 2 4 + Real.logb 2 90 := by
    rw [show (360 : ℝ) = 4 * 90 by norm_num, Real.logb_mul (by norm_num) (by norm_num)]
  push_cast
  rw [h360]
  have hscaled : (2 * L / 17) * (13 * Real.logb 2 359) <
      (2 * L / 17) * (17 * Real.logb 2 90) :=
    mul_lt_mul_of_pos_left hlog (by positivity)
  linarith

/-- **Flat Euclidean Counterpoint at `d = 360`:**
On a flat `ℝ²` square (`D_diag = √2 L`), the `littleCW4 360` upper bound strictly exceeds the
4-party GHZ cost `2L · log₂ 360` (flat separation fails until `d* = 12,911`). -/
theorem cw4_flat_upper_exceeds_ghz_at_360 (L : ℝ) (hL : 0 < L) :
    (2 * L) * Real.logb 2 360 <
      (L + Real.sqrt 2 * L / 2) * Real.logb 2 359 + (2 * L) * Real.logb 2 4 := by
  have hsqrt : (14 / 10 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlog359 : 0 < Real.logb 2 359 := Real.logb_pos (by norm_num) (by norm_num)
  have hcoef : (17 / 10 : ℝ) * L < L + Real.sqrt 2 * L / 2 := by nlinarith
  have hpoly : (360 : ℝ) ^ 20 < (359 : ℝ) ^ 17 * 4 ^ 20 := by norm_num
  have hlog : Real.logb 2 ((360 : ℝ) ^ 20) < Real.logb 2 ((359 : ℝ) ^ 17 * 4 ^ 20) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpoly
  have hlhs : Real.logb 2 ((360 : ℝ) ^ 20) = 20 * Real.logb 2 360 := by
    rw [Real.logb_pow]; push_cast; ring
  have hrhs : Real.logb 2 ((359 : ℝ) ^ 17 * 4 ^ 20) =
      17 * Real.logb 2 359 + 20 * Real.logb 2 4 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
    push_cast; ring
  rw [hlhs, hrhs] at hlog
  have hmul : (L / 10) * (20 * Real.logb 2 360) <
      (L / 10) * (17 * Real.logb 2 359 + 20 * Real.logb 2 4) :=
    mul_lt_mul_of_pos_left hlog (by linarith)
  nlinarith

/-!
## 6. Bipartite Cut-Rank Mimicry of `littleCW4` (`1|3` and `2|2` Cuts)
Every `1|3` cut of `littleCW4 d` (`d ≥ 2`) has exact flattening rank `d`, and every `2|2` cut
has exact flattening rank `2 * (d - 1) ≥ d`. Hence `littleCW4 d` matches or strictly exceeds
the 4-party GHZ state `D_{0,1,2,3}(d)` across **every** nontrivial bipartite cut.
-/

private lemma cw4_eq_one_iff (d : ℕ) (idx : Fin 4 → Fin d) :
    littleCW4 d idx = 1 ↔
      ∃ z : Fin 4, (idx z).val = 0 ∧ ∃ v : ℕ, 0 < v ∧ ∀ y : Fin 4, y ≠ z → (idx y).val = v := by
  dsimp [littleCW4]
  constructor
  · intro h
    have hp : (idx 0).val = 0 ∧ 0 < (idx 1).val ∧ (idx 1).val = (idx 2).val ∧ (idx 2).val = (idx 3).val ∨
        (idx 1).val = 0 ∧ 0 < (idx 0).val ∧ (idx 0).val = (idx 2).val ∧ (idx 2).val = (idx 3).val ∨
        (idx 2).val = 0 ∧ 0 < (idx 0).val ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 3).val ∨
        (idx 3).val = 0 ∧ 0 < (idx 0).val ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val := by
      by_contra hc
      rw [ite_eq_right hc] at h
      exact zero_ne_one h
    rcases hp with ⟨h0, h1, h12, h23⟩ | ⟨h1, h0, h02, h23⟩ | ⟨h2, h0, h01, h13⟩ | ⟨h3, h0, h01, h12⟩
    · refine ⟨0, h0, (idx 1).val, h1, fun y hy => ?_⟩
      fin_cases y <;> simp_all
    · refine ⟨1, h1, (idx 0).val, h0, fun y hy => ?_⟩
      fin_cases y <;> simp_all
    · refine ⟨2, h2, (idx 0).val, h0, fun y hy => ?_⟩
      fin_cases y <;> simp_all
    · refine ⟨3, h3, (idx 0).val, h0, fun y hy => ?_⟩
      fin_cases y <;> simp_all
  · rintro ⟨z, hz, v, hv, hall⟩
    rw [ite_eq_left]
    fin_cases z
    · left; exact ⟨hz, by rw [hall 1 (by decide)]; exact hv,
        by rw [hall 1 (by decide), hall 2 (by decide)],
        by rw [hall 2 (by decide), hall 3 (by decide)]⟩
    · right; left; exact ⟨hz, by rw [hall 0 (by decide)]; exact hv,
        by rw [hall 0 (by decide), hall 2 (by decide)],
        by rw [hall 2 (by decide), hall 3 (by decide)]⟩
    · right; right; left; exact ⟨hz, by rw [hall 0 (by decide)]; exact hv,
        by rw [hall 0 (by decide), hall 1 (by decide)],
        by rw [hall 1 (by decide), hall 3 (by decide)]⟩
    · right; right; right; exact ⟨hz, by rw [hall 0 (by decide)]; exact hv,
        by rw [hall 0 (by decide), hall 1 (by decide)],
        by rw [hall 1 (by decide), hall 2 (by decide)]⟩

private lemma cw4_cut_rank_card_one (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 4)) (hA : A.card = 1) :
    Matrix.rank (PlacedTensor.flattenCut (littleCW4 d) A) = d := by
  classical
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hA
  subst ha_eq
  let Aset : Finset (Fin 4) := {a}
  let rowFin : ((x : {x : Fin 4 // x ∈ Aset}) → Fin d) ≃ Fin d :=
    { toFun := fun r => r ⟨a, Finset.mem_singleton_self a⟩
      invFun := fun k _ => k
      left_inv := fun r => by
        ext x
        have hx : x.1 = a := Finset.mem_singleton.mp x.2
        have hsub : x = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext hx
        rw [hsub]
      right_inv := fun _ => rfl }
  let M := PlacedTensor.flattenCut (littleCW4 d) Aset
  have hcard : Fintype.card ((x : {x : Fin 4 // x ∈ Aset}) → Fin d) = d := by
    rw [Fintype.card_congr rowFin, Fintype.card_fin]
  have hle : M.rank ≤ d := le_trans M.rank_le_card_height (le_of_eq hcard)
  have hAc : (Finset.univ \ Aset).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ Aset),
      Finset.card_univ, Fintype.card_fin]
    have hc1 : Aset.card = 1 := Finset.card_singleton a
    omega
  obtain ⟨b, hb_mem⟩ := hAc
  have hb_notin : b ∉ Aset := (Finset.mem_sdiff.mp hb_mem).2
  have hab : b ≠ a := by simpa [Aset] using hb_notin
  have hc_ex : ∃ c : Fin 4, c ∉ Aset ∧ c ≠ b := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.univ ⊆ ({a, b} : Finset (Fin 4)) := by
      intro x _
      by_cases hxa : x ∈ Aset
      · simp only [Aset, Finset.mem_singleton] at hxa
        simp [hxa]
      · simp [hnone x hxa]
    have hle4 := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    simp at hle4
    omega
  obtain ⟨c₀, hc₀_notin, hc₀_ne_b⟩ := hc_ex
  let colOf : Fin d → ((x : {x : Fin 4 // x ∉ Aset}) → Fin d) := fun k x =>
    if k.val = 0 then ⟨1, hd⟩
    else if x.1 = b then ⟨0, by omega⟩
    else k
  let N : Matrix ((x : {x : Fin 4 // x ∉ Aset}) → Fin d)
                 ((x : {x : Fin 4 // x ∈ Aset}) → Fin d) ℂ :=
    fun col r => if col = colOf (rowFin r) then 1 else 0
  have hMN : M * N = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (colOf (rowFin r₂))]
    · simp only [N, ↓reduceIte, mul_one, M, PlacedTensor.flattenCut]
      set k1 := rowFin r₁
      set k2 := rowFin r₂
      let idx : Fin 4 → Fin d := fun x =>
        if h : x ∈ Aset then r₁ ⟨x, h⟩ else colOf k2 ⟨x, h⟩
      have ha_in : a ∈ Aset := Finset.mem_singleton_self a
      have hidx_a : idx a = k1 := by
        simp [idx, ha_in, k1, rowFin]
      have hidx_b : (idx b).val = if k2.val = 0 then 1 else 0 := by
        simp [idx, hb_notin, colOf]
        split_ifs <;> rfl
      have hidx_c : (idx c₀).val = if k2.val = 0 then 1 else k2.val := by
        simp [idx, hc₀_notin, colOf, hc₀_ne_b]
        split_ifs <;> rfl
      by_cases hr : r₁ = r₂
      · subst hr
        rw [ite_eq_left rfl]
        change littleCW4 d idx = 1
        rw [cw4_eq_one_iff]
        by_cases hk1 : k1.val = 0
        · refine ⟨a, by rw [hidx_a, hk1], 1, Nat.one_pos, fun y hy => ?_⟩
          have hy_notin : y ∉ Aset := by simpa [Aset] using hy
          have hk2 : k2.val = 0 := hk1
          simp [idx, hy_notin, colOf, hk2]
        · refine ⟨b, ?_, k1.val, Nat.pos_of_ne_zero hk1, fun y hy => ?_⟩
          · have hk2 : k2.val = k1.val := rfl
            simp [hidx_b, hk2, hk1]
          · by_cases hyA : y ∈ Aset
            · have hya : y = a := Finset.mem_singleton.mp hyA
              subst hya
              simp [hidx_a]
            · have hk2 : k2.val = k1.val := rfl
              simp [idx, hyA, colOf, hk2, hk1, hy]
      · rw [ite_eq_right hr]
        have hk_ne : k1.val ≠ k2.val := fun heq => hr (rowFin.injective (Fin.ext heq))
        change littleCW4 d idx = 0
        by_contra hnz
        have hone : littleCW4 d idx = 1 := by
          dsimp [littleCW4] at hnz ⊢
          split_ifs at hnz ⊢ with hcond
          · rfl
          · exact absurd rfl hnz
        rw [cw4_eq_one_iff] at hone
        rcases hone with ⟨z, hz0, v, hvpos, hall⟩
        by_cases hk1 : k1.val = 0
        · have hk2_ne0 : k2.val ≠ 0 := by omega
          have hidx_b0 : (idx b).val = 0 := by simp [hidx_b, hk2_ne0]
          have hidx_a0 : (idx a).val = 0 := by rw [hidx_a, hk1]
          by_cases hza : z = a
          · subst hza; have := hall b hab; omega
          · have := hall a (Ne.symm hza); omega
        · by_cases hk2 : k2.val = 0
          · have hidx_b1 : (idx b).val = 1 := by simp [hidx_b, hk2]
            have hidx_c1 : (idx c₀).val = 1 := by simp [hidx_c, hk2]
            have hidx_a_ne0 : (idx a).val ≠ 0 := by rw [hidx_a]; exact hk1
            by_cases hzb : z = b
            · subst hzb; exact absurd (hz0.symm.trans hidx_b1) (by decide)
            · by_cases hzc : z = c₀
              · subst hzc; exact absurd (hz0.symm.trans hidx_c1) (by decide)
              · by_cases hza : z = a
                · subst hza; exact hidx_a_ne0 hz0
                · have hsub : z ∈ Aset := by
                    by_contra hzA
                    have hzv : (idx z).val = 1 := by simp [idx, hzA, colOf, hk2]
                    omega
                  exact hza (Finset.mem_singleton.mp hsub)
          · have hidx_b0 : (idx b).val = 0 := by simp [hidx_b, hk2]
            have hidx_c_eq : (idx c₀).val = k2.val := by simp [hidx_c, hk2]
            have hidx_a_eq : (idx a).val = k1.val := by rw [hidx_a]
            by_cases hzb : z = b
            · have hc0_v : k2.val = v := hidx_c_eq.symm.trans (hall c₀ (hzb ▸ hc₀_ne_b))
              have ha_v : k1.val = v := hidx_a_eq.symm.trans (hall a (hzb ▸ hab.symm))
              exact hk_ne (ha_v.trans hc0_v.symm)
            · have := hall b (Ne.symm hzb); omega
    · intro col _ hcol
      simp [N, hcol]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hge : d ≤ M.rank := by
    have h1 : (1 : Matrix ((x : {x : Fin 4 // x ∈ Aset}) → Fin d)
                          ((x : {x : Fin 4 // x ∈ Aset}) → Fin d) ℂ).rank = d := by
      rw [Matrix.rank_one, hcard]
    exact le_trans (le_of_eq h1.symm) (by rw [← hMN]; exact Matrix.rank_mul_le_left M N)
  exact le_antisymm hle hge

/-- Every `1|3` or `3|1` bipartite cut of `littleCW4 d` (`d ≥ 2`) has exact flattening rank `d`. -/
theorem cw4_cut_rank_1_3 (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 4))
    (hA : A.card = 1 ∨ A.card = 3) :
    Matrix.rank (PlacedTensor.flattenCut (littleCW4 d) A) = d := by
  rcases hA with h1 | h3
  · exact cw4_cut_rank_card_one d hd A h1
  · rw [flattenCut_rank_compl]
    have hc1 : Aᶜ.card = 1 := by
      have := Finset.card_compl_add_card A
      simp only [Fintype.card_fin] at this
      omega
    exact cw4_cut_rank_card_one d hd Aᶜ hc1

/-- Every `2|2` bipartite cut of `littleCW4 d` (`d ≥ 2`) has exact flattening rank `2 * (d - 1)`. -/
theorem cw4_cut_rank_2_2 (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 4)) (hA : A.card = 2) :
    Matrix.rank (PlacedTensor.flattenCut (littleCW4 d) A) = 2 * (d - 1) := by
  classical
  have hAc_card : Aᶜ.card = 2 := by
    have := Finset.card_compl_add_card A
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a₀, a₁, ha_ne, ha_eq⟩ := Finset.card_eq_two.mp hA
  obtain ⟨b₀, b₁, hb_ne, hb_eq⟩ := Finset.card_eq_two.mp hAc_card
  have ha0A : a₀ ∈ A := by rw [ha_eq]; simp
  have ha1A : a₁ ∈ A := by rw [ha_eq]; simp
  have hb0Ac : b₀ ∉ A := by
    rw [← Finset.mem_compl, hb_eq]; simp
  have hb1Ac : b₁ ∉ A := by
    rw [← Finset.mem_compl, hb_eq]; simp
  have hcovA : ∀ x : {x : Fin 4 // x ∈ A}, x.1 = a₀ ∨ x.1 = a₁ := by
    intro x
    have hx : x.1 ∈ ({a₀, a₁} : Finset (Fin 4)) := ha_eq ▸ x.2
    simpa using hx
  have hcovAc : ∀ x : {x : Fin 4 // x ∉ A}, x.1 = b₀ ∨ x.1 = b₁ := by
    intro x
    have hx : x.1 ∈ ({b₀, b₁} : Finset (Fin 4)) := hb_eq ▸ Finset.mem_compl.mpr x.2
    simpa using hx
  let M := PlacedTensor.flattenCut (littleCW4 d) A
  let L : Matrix ((x : {x : Fin 4 // x ∈ A}) → Fin d) (Fin (d - 1) ⊕ Fin (d - 1)) ℂ :=
    fun r s => match s with
    | Sum.inl k =>
      if ((r ⟨a₀, ha0A⟩).val = 0 ∧ (r ⟨a₁, ha1A⟩).val = k.val + 1) ∨
         ((r ⟨a₁, ha1A⟩).val = 0 ∧ (r ⟨a₀, ha0A⟩).val = k.val + 1) then 1 else 0
    | Sum.inr k =>
      if (r ⟨a₀, ha0A⟩).val = k.val + 1 ∧ (r ⟨a₁, ha1A⟩).val = k.val + 1 then 1 else 0
  let R : Matrix (Fin (d - 1) ⊕ Fin (d - 1)) ((x : {x : Fin 4 // x ∉ A}) → Fin d) ℂ :=
    fun s c => match s with
    | Sum.inl k =>
      if (c ⟨b₀, hb0Ac⟩).val = k.val + 1 ∧ (c ⟨b₁, hb1Ac⟩).val = k.val + 1 then 1 else 0
    | Sum.inr k =>
      if ((c ⟨b₀, hb0Ac⟩).val = 0 ∧ (c ⟨b₁, hb1Ac⟩).val = k.val + 1) ∨
         ((c ⟨b₁, hb1Ac⟩).val = 0 ∧ (c ⟨b₀, hb0Ac⟩).val = k.val + 1) then 1 else 0
  have hcw : ∀ idx : Fin 4 → Fin d, littleCW4 d idx = 1 ↔
      ∃ z : Fin 4, (idx z).val = 0 ∧ ∃ v : ℕ, 0 < v ∧ ∀ y : Fin 4, y ≠ z → (idx y).val = v :=
    cw4_eq_one_iff d
  have hMR : M = L * R := by
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    let idx : Fin 4 → Fin d := fun x => if h : x ∈ A then r ⟨x, h⟩ else c ⟨x, h⟩
    have ha0_idx : idx a₀ = r ⟨a₀, ha0A⟩ := by simp [idx, ha0A]
    have ha1_idx : idx a₁ = r ⟨a₁, ha1A⟩ := by simp [idx, ha1A]
    have hb0_idx : idx b₀ = c ⟨b₀, hb0Ac⟩ := by simp [idx, hb0Ac]
    have hb1_idx : idx b₁ = c ⟨b₁, hb1Ac⟩ := by simp [idx, hb1Ac]
    have ha0_ne_b0 : a₀ ≠ b₀ := fun h => hb0Ac (h ▸ ha0A)
    have ha0_ne_b1 : a₀ ≠ b₁ := fun h => hb1Ac (h ▸ ha0A)
    have ha1_ne_b0 : a₁ ≠ b₀ := fun h => hb0Ac (h ▸ ha1A)
    have ha1_ne_b1 : a₁ ≠ b₁ := fun h => hb1Ac (h ▸ ha1A)
    have hall4 : ∀ x : Fin 4, x = a₀ ∨ x = a₁ ∨ x = b₀ ∨ x = b₁ := by
      intro x
      by_cases hxA : x ∈ A
      · rcases hcovA ⟨x, hxA⟩ with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hcovAc ⟨x, hxA⟩ with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    by_cases hM : M r c = 1
    · have hcw_idx : littleCW4 d idx = 1 := hM
      rw [cw4_eq_one_iff] at hcw_idx
      rcases hcw_idx with ⟨z, hz, v, hv, hall⟩
      have hv_lt : v - 1 < d - 1 := by
        have hvd : v < d := by
          by_cases h : z = a₀
          · have hne : a₁ ≠ z := by rw [h]; exact ha_ne.symm
            rw [← hall a₁ hne]; exact (idx a₁).isLt
          · rw [← hall a₀ (Ne.symm h)]; exact (idx a₀).isLt
        omega
      let k₀ : Fin (d - 1) := ⟨v - 1, hv_lt⟩
      have hk0_eq : k₀.val + 1 = v := by dsimp [k₀]; omega
      rcases hall4 z with hz0_eq | hz1_eq | hz2_eq | hz3_eq
      · have hz_b0 : b₀ ≠ z := hz0_eq ▸ ha0_ne_b0.symm
        have hz_b1 : b₁ ≠ z := hz0_eq ▸ ha0_ne_b1.symm
        have hz_a1 : a₁ ≠ z := hz0_eq ▸ ha_ne.symm
        have sum_inr : ∑ k : Fin (d - 1), L r (Sum.inr k) * R (Sum.inr k) c = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hrz0 : (r ⟨a₀, ha0A⟩).val = 0 := by rw [← ha0_idx, ← hz0_eq]; exact hz
          dsimp only [L]
          rw [ite_eq_right (by omega), zero_mul]
        have sum_inl : ∑ k : Fin (d - 1), L r (Sum.inl k) * R (Sum.inl k) c = 1 := by
          rw [Finset.sum_eq_single k₀]
          · simp only [L, R, ← ha1_idx, ← hb0_idx, ← hb1_idx, ← hz0_eq,
              hall a₁ hz_a1, hall b₀ hz_b0, hall b₁ hz_b1, hk0_eq]
            split_ifs <;> simp_all
          · intro k _ hkne
            have hv_ne : k.val + 1 ≠ v := fun h => hkne (Fin.ext (by omega))
            dsimp only [R]
            rw [← hb0_idx, hall b₀ hz_b0, ite_eq_right (by omega), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ k₀) hm
        rw [hM, sum_inl, sum_inr, add_zero]
      · have hz_b0 : b₀ ≠ z := hz1_eq ▸ ha1_ne_b0.symm
        have hz_b1 : b₁ ≠ z := hz1_eq ▸ ha1_ne_b1.symm
        have hz_a0 : a₀ ≠ z := hz1_eq ▸ ha_ne
        have sum_inr : ∑ k : Fin (d - 1), L r (Sum.inr k) * R (Sum.inr k) c = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hrz0 : (r ⟨a₁, ha1A⟩).val = 0 := by rw [← ha1_idx, ← hz1_eq]; exact hz
          dsimp only [L]
          rw [ite_eq_right (by omega), zero_mul]
        have sum_inl : ∑ k : Fin (d - 1), L r (Sum.inl k) * R (Sum.inl k) c = 1 := by
          rw [Finset.sum_eq_single k₀]
          · simp only [L, R, ← ha0_idx, ← hb0_idx, ← hb1_idx, ← hz1_eq,
              hall a₀ hz_a0, hall b₀ hz_b0, hall b₁ hz_b1, hk0_eq]
            split_ifs <;> simp_all
          · intro k _ hkne
            have hv_ne : k.val + 1 ≠ v := fun h => hkne (Fin.ext (by omega))
            dsimp only [R]
            rw [← hb0_idx, hall b₀ hz_b0, ite_eq_right (by omega), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ k₀) hm
        rw [hM, sum_inl, sum_inr, add_zero]
      · have hz_a0 : a₀ ≠ z := hz2_eq ▸ ha0_ne_b0
        have hz_a1 : a₁ ≠ z := hz2_eq ▸ ha1_ne_b0
        have hz_b1 : b₁ ≠ z := hz2_eq ▸ hb_ne.symm
        have sum_inl : ∑ k : Fin (d - 1), L r (Sum.inl k) * R (Sum.inl k) c = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hrz0 : (c ⟨b₀, hb0Ac⟩).val = 0 := by rw [← hb0_idx, ← hz2_eq]; exact hz
          dsimp only [R]
          rw [ite_eq_right (by omega), mul_zero]
        have sum_inr : ∑ k : Fin (d - 1), L r (Sum.inr k) * R (Sum.inr k) c = 1 := by
          rw [Finset.sum_eq_single k₀]
          · simp only [L, R, ← ha0_idx, ← ha1_idx, ← hb1_idx, ← hz2_eq,
              hall a₀ hz_a0, hall a₁ hz_a1, hall b₁ hz_b1, hk0_eq]
            split_ifs <;> simp_all
          · intro k _ hkne
            have hv_ne : k.val + 1 ≠ v := fun h => hkne (Fin.ext (by omega))
            dsimp only [L]
            rw [← ha0_idx, hall a₀ hz_a0, ite_eq_right (by omega), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ k₀) hm
        rw [hM, sum_inl, sum_inr, zero_add]
      · have hz_a0 : a₀ ≠ z := hz3_eq ▸ ha0_ne_b1
        have hz_a1 : a₁ ≠ z := hz3_eq ▸ ha1_ne_b1
        have hz_b0 : b₀ ≠ z := hz3_eq ▸ hb_ne
        have sum_inl : ∑ k : Fin (d - 1), L r (Sum.inl k) * R (Sum.inl k) c = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hrz0 : (c ⟨b₁, hb1Ac⟩).val = 0 := by rw [← hb1_idx, ← hz3_eq]; exact hz
          dsimp only [R]
          rw [ite_eq_right (by omega), mul_zero]
        have sum_inr : ∑ k : Fin (d - 1), L r (Sum.inr k) * R (Sum.inr k) c = 1 := by
          rw [Finset.sum_eq_single k₀]
          · simp only [L, R, ← ha0_idx, ← ha1_idx, ← hb0_idx, ← hz3_eq,
              hall a₀ hz_a0, hall a₁ hz_a1, hall b₀ hz_b0, hk0_eq]
            split_ifs <;> simp_all
          · intro k _ hkne
            have hv_ne : k.val + 1 ≠ v := fun h => hkne (Fin.ext (by omega))
            dsimp only [L]
            rw [← ha0_idx, hall a₀ hz_a0, ite_eq_right (by omega), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ k₀) hm
        rw [hM, sum_inl, sum_inr, zero_add]
    · have hM0 : M r c = 0 := by
        by_contra hnz
        apply hM
        dsimp [M, PlacedTensor.flattenCut, littleCW4] at hnz ⊢
        split_ifs at hnz ⊢ <;> first | rfl | exact absurd rfl hnz
      rw [hM0]
      have hnot_cw : ¬ (littleCW4 d idx = 1) := by
        change ¬ (M r c = 1); rw [hM0]; exact zero_ne_one
      rw [cw4_eq_one_iff] at hnot_cw
      have hterm1 : ∀ k : Fin (d - 1), L r (Sum.inl k) * R (Sum.inl k) c = 0 := by
        intro k
        by_contra hnz
        dsimp only [L, R] at hnz
        split_ifs at hnz with hL1 hR1
        · apply hnot_cw
          rcases hL1 with ⟨h0, h1⟩ | ⟨h1, h0⟩
          · refine ⟨a₀, by rw [ha0_idx]; exact h0, k.val + 1, by omega, fun y hy => ?_⟩
            rcases hall4 y with hy0 | hy1 | hy2 | hy3
            · exact absurd hy0 hy
            · rw [hy1, ha1_idx]; exact h1
            · rw [hy2, hb0_idx]; exact hR1.1
            · rw [hy3, hb1_idx]; exact hR1.2
          · refine ⟨a₁, by rw [ha1_idx]; exact h1, k.val + 1, by omega, fun y hy => ?_⟩
            rcases hall4 y with hy0 | hy1 | hy2 | hy3
            · rw [hy0, ha0_idx]; exact h0
            · exact absurd hy1 hy
            · rw [hy2, hb0_idx]; exact hR1.1
            · rw [hy3, hb1_idx]; exact hR1.2
        all_goals simp at hnz
      have hterm2 : ∀ k : Fin (d - 1), L r (Sum.inr k) * R (Sum.inr k) c = 0 := by
        intro k
        by_contra hnz
        dsimp only [L, R] at hnz
        split_ifs at hnz with hL2 hR2
        · apply hnot_cw
          rcases hR2 with ⟨h0, h1⟩ | ⟨h1, h0⟩
          · refine ⟨b₀, by rw [hb0_idx]; exact h0, k.val + 1, by omega, fun y hy => ?_⟩
            rcases hall4 y with hy0 | hy1 | hy2 | hy3
            · rw [hy0, ha0_idx]; exact hL2.1
            · rw [hy1, ha1_idx]; exact hL2.2
            · exact absurd hy2 hy
            · rw [hy3, hb1_idx]; exact h1
          · refine ⟨b₁, by rw [hb1_idx]; exact h1, k.val + 1, by omega, fun y hy => ?_⟩
            rcases hall4 y with hy0 | hy1 | hy2 | hy3
            · rw [hy0, ha0_idx]; exact hL2.1
            · rw [hy1, ha1_idx]; exact hL2.2
            · rw [hy2, hb0_idx]; exact h0
            · exact absurd hy3 hy
        all_goals simp at hnz
      simp [Finset.sum_eq_zero (fun k _ => hterm1 k), Finset.sum_eq_zero (fun k _ => hterm2 k)]
  have hle : M.rank ≤ 2 * (d - 1) := by
    calc M.rank = (L * R).rank := by rw [hMR]
      _ ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card (Fin (d - 1) ⊕ Fin (d - 1)) := Matrix.rank_le_card_width L
      _ = 2 * (d - 1) := by
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
  let rowInl : Fin (d - 1) → ((x : {x : Fin 4 // x ∈ A}) → Fin d) := fun k x =>
    if x.1 = a₀ then ⟨0, by omega⟩ else ⟨k.val + 1, by omega⟩
  let rowInr : Fin (d - 1) → ((x : {x : Fin 4 // x ∈ A}) → Fin d) := fun k _ =>
    ⟨k.val + 1, by omega⟩
  let colInl : Fin (d - 1) → ((x : {x : Fin 4 // x ∉ A}) → Fin d) := fun k _ =>
    ⟨k.val + 1, by omega⟩
  let colInr : Fin (d - 1) → ((x : {x : Fin 4 // x ∉ A}) → Fin d) := fun k x =>
    if x.1 = b₀ then ⟨0, by omega⟩ else ⟨k.val + 1, by omega⟩
  let L' : Matrix (Fin (d - 1) ⊕ Fin (d - 1)) ((x : {x : Fin 4 // x ∈ A}) → Fin d) ℂ :=
    fun s r => match s with
    | Sum.inl k => if r = rowInl k then 1 else 0
    | Sum.inr k => if r = rowInr k then 1 else 0
  let R' : Matrix ((x : {x : Fin 4 // x ∉ A}) → Fin d) (Fin (d - 1) ⊕ Fin (d - 1)) ℂ :=
    fun c s => match s with
    | Sum.inl k => if c = colInl k then 1 else 0
    | Sum.inr k => if c = colInr k then 1 else 0
  have hLMR : L' * M * R' = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    let rOf : (Fin (d - 1) ⊕ Fin (d - 1)) → ((x : {x : Fin 4 // x ∈ A}) → Fin d) :=
      fun s => match s with | Sum.inl k => rowInl k | Sum.inr k => rowInr k
    let cOf : (Fin (d - 1) ⊕ Fin (d - 1)) → ((x : {x : Fin 4 // x ∉ A}) → Fin d) :=
      fun s => match s with | Sum.inl k => colInl k | Sum.inr k => colInr k
    rw [Finset.sum_eq_single (rOf s₁)]
    · have hMR_eval : (M * R') (rOf s₁) s₂ = M (rOf s₁) (cOf s₂) := by
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single (cOf s₂)]
        · cases s₂ <;> simp [R', cOf]
        · intro c _ hc
          cases s₂ <;> simp [R', cOf, hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hL_eval : L' s₁ (rOf s₁) = 1 := by cases s₁ <;> simp [L', rOf]
      rw [hL_eval, one_mul, hMR_eval, hMR, Matrix.mul_apply, Fintype.sum_sum_type]
      rcases s₁ with k₁ | k₁ <;> rcases s₂ with k₂ | k₂
      · rw [Matrix.one_apply]
        have hs_eq : (Sum.inl k₁ = (Sum.inl k₂ : Fin (d - 1) ⊕ Fin (d - 1))) ↔ k₁ = k₂ := by simp
        have sum2 : ∑ k : Fin (d - 1), L (rOf (Sum.inl k₁)) (Sum.inr k) *
            R (Sum.inr k) (cOf (Sum.inl k₂)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [L, R, rOf, rowInl]
        have sum_1 : ∑ k : Fin (d - 1), L (rOf (Sum.inl k₁)) (Sum.inl k) *
            R (Sum.inl k) (cOf (Sum.inl k₂)) = if k₁ = k₂ then 1 else 0 := by
          by_cases hk : k₁ = k₂
          · subst hk
            rw [ite_eq_left rfl, Finset.sum_eq_single k₁]
            · simp [L, R, rOf, cOf, rowInl, colInl, ha_ne.symm]
            · intro k _ hk_ne
              have hkval : k₁.val + 1 ≠ k.val + 1 := fun h => hk_ne (Fin.ext (by omega)).symm
              have hL0 : L (rOf (Sum.inl k₁)) (Sum.inl k) = 0 := by
                simp [L, rOf, rowInl, ha_ne.symm]; omega
              rw [hL0, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ k₁) hm
          · rw [ite_eq_right hk]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases h1 : k.val = k₁.val
            · have h2 : k.val ≠ k₂.val := fun h => hk (Fin.ext (h1.symm.trans h))
              have hR0 : R (Sum.inl k) (cOf (Sum.inl k₂)) = 0 := by
                simp [R, cOf, colInl]; omega
              rw [hR0, mul_zero]
            · have hL0 : L (rOf (Sum.inl k₁)) (Sum.inl k) = 0 := by
                simp [L, rOf, rowInl, ha_ne.symm]; omega
              rw [hL0, zero_mul]
        rw [sum_1, sum2, add_zero, if_congr hs_eq rfl rfl]
      · rw [Matrix.one_apply_ne (by simp)]
        have sum1 : ∑ k : Fin (d - 1), L (rOf (Sum.inl k₁)) (Sum.inl k) *
            R (Sum.inl k) (cOf (Sum.inr k₂)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [R, cOf, colInr]
        have sum2 : ∑ k : Fin (d - 1), L (rOf (Sum.inl k₁)) (Sum.inr k) *
            R (Sum.inr k) (cOf (Sum.inr k₂)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [L, rOf, rowInl]
        rw [sum1, sum2, add_zero]
      · rw [Matrix.one_apply_ne (by simp)]
        have sum1 : ∑ k : Fin (d - 1), L (rOf (Sum.inr k₁)) (Sum.inl k) *
            R (Sum.inl k) (cOf (Sum.inl k₂)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [L, rOf, rowInr]
        have sum2 : ∑ k : Fin (d - 1), L (rOf (Sum.inr k₁)) (Sum.inr k) *
            R (Sum.inr k) (cOf (Sum.inl k₂)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [R, cOf, colInl]
        rw [sum1, sum2, add_zero]
      · rw [Matrix.one_apply]
        have hs_eq : (Sum.inr k₁ = (Sum.inr k₂ : Fin (d - 1) ⊕ Fin (d - 1))) ↔ k₁ = k₂ := by simp
        have sum1 : ∑ k : Fin (d - 1), L (rOf (Sum.inr k₁)) (Sum.inl k) *
            R (Sum.inl k) (cOf (Sum.inr k₂)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [L, rOf, rowInr]
        have sum2 : ∑ k : Fin (d - 1), L (rOf (Sum.inr k₁)) (Sum.inr k) *
            R (Sum.inr k) (cOf (Sum.inr k₂)) = if k₁ = k₂ then 1 else 0 := by
          by_cases hk : k₁ = k₂
          · subst hk
            rw [ite_eq_left rfl, Finset.sum_eq_single k₁]
            · simp [L, R, rOf, cOf, rowInr, colInr, hb_ne.symm]
            · intro k _ hk_ne
              have hkval : k₁.val + 1 ≠ k.val + 1 := fun h => hk_ne (Fin.ext (by omega)).symm
              dsimp only [L, rOf, rowInr]
              rw [ite_eq_right (by simp; omega), zero_mul]
            · intro hm; exact absurd (Finset.mem_univ k₁) hm
          · rw [ite_eq_right hk]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases h1 : k.val = k₁.val
            · have h2 : k.val ≠ k₂.val := fun h => hk (Fin.ext (h1.symm.trans h))
              have hR0 : R (Sum.inr k) (cOf (Sum.inr k₂)) = 0 := by
                simp [R, cOf, colInr, hb_ne.symm]; omega
              rw [hR0, mul_zero]
            · dsimp only [L, rOf, rowInr]
              rw [ite_eq_right (by simp; omega), zero_mul]
        rw [sum1, sum2, zero_add, if_congr hs_eq rfl rfl]
    · intro r _ hr
      have hL0 : L' s₁ r = 0 := by cases s₁ <;> simp [L', rOf, hr]
      rw [hL0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hge : 2 * (d - 1) ≤ M.rank := by
    have h1 : (1 : Matrix (Fin (d - 1) ⊕ Fin (d - 1)) (Fin (d - 1) ⊕ Fin (d - 1)) ℂ).rank =
        2 * (d - 1) := by
      rw [Matrix.rank_one, Fintype.card_sum, Fintype.card_fin]
      omega
    calc 2 * (d - 1) = (L' * M * R').rank := by rw [hLMR, h1]
      _ ≤ (L' * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- Across every nontrivial bipartite cut `A : Finset (Fin 4)`, `littleCW4 d` (`d ≥ 2`) has
flattening matrix rank at least `d` (`= d` on `1|3` cuts and `= 2*(d - 1) ≥ d` on `2|2` cuts). -/
theorem cw4_cut_rank_ge (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 4))
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) :
    d ≤ Matrix.rank (PlacedTensor.flattenCut (littleCW4 d) A) := by
  have hcard1 : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hcard4 : A.card < 4 := by
    have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hnu⟩)
    simpa using hlt
  rcases (by omega : A.card = 1 ∨ A.card = 2 ∨ A.card = 3) with h1 | h2 | h3
  · rw [cw4_cut_rank_1_3 d hd A (Or.inl h1)]
  · rw [cw4_cut_rank_2_2 d hd A h2]
    omega
  · rw [cw4_cut_rank_1_3 d hd A (Or.inr h3)]

/-- Every nontrivial bipartite cut of the 4-party GHZ state `D_{0,1,2,3}(d)` (`d ≥ 1`)
has exact flattening matrix rank `d`. -/
theorem sharedIndex4_cut_rank_eq (d : ℕ) (_hd : 0 < d) (A : Finset (Fin 4))
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) :
    Matrix.rank
        (PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d) A) = d := by
  classical
  let n_si : BondProfile (Fin 4) := fun x => if x ∈ (Finset.univ : Finset (Fin 4)) then d else 1
  have hn_si : ∀ x : Fin 4, n_si x = d := fun x => by simp [n_si]
  obtain ⟨a, haA⟩ := hne
  have hAc_ne : Aᶜ.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc
    exact hnu hc
  obtain ⟨b, hbAc⟩ := hAc_ne
  have hb_notin : b ∉ A := Finset.mem_compl.mp hbAc
  let M := PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d) A
  let L : Matrix ((x : {x : Fin 4 // x ∈ A}) → Fin (if x.1 ∈ Finset.univ then d else 1)) (Fin d) ℂ :=
    fun r k => if ∀ x : {x : Fin 4 // x ∈ A}, (r x).val = k.val then 1 else 0
  let R : Matrix (Fin d) ((x : {x : Fin 4 // x ∉ A}) → Fin (if x.1 ∈ Finset.univ then d else 1)) ℂ :=
    fun k c => if ∀ x : {x : Fin 4 // x ∉ A}, (c x).val = k.val then 1 else 0
  have hMR : M = L * R := by
    ext r c
    rw [Matrix.mul_apply]
    dsimp only [M, PlacedTensor.flattenCut, PlacedTensor.sharedIndex]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heqv : (∀ x : Fin 4, x ∈ (Finset.univ : Finset (Fin 4)) →
        ((if h : x ∈ A then r ⟨x, h⟩ else c ⟨x, h⟩ : Fin (if x ∈ Finset.univ then d else 1)).val = k.val)) ↔
        ((∀ x : {x : Fin 4 // x ∈ A}, (r x).val = k.val) ∧
         (∀ x : {x : Fin 4 // x ∉ A}, (c x).val = k.val)) := by
      constructor
      · intro h
        refine ⟨fun x => ?_, fun x => ?_⟩
        · have hx := h x.1 (Finset.mem_univ _)
          simpa [x.2] using hx
        · have hx := h x.1 (Finset.mem_univ _)
          simpa [x.2] using hx
      · rintro ⟨hr, hc⟩ x _
        by_cases hx : x ∈ A
        · simpa [hx] using hr ⟨x, hx⟩
        · simpa [hx] using hc ⟨x, hx⟩
    by_cases hp : (∀ x : {x : Fin 4 // x ∈ A}, (r x).val = k.val) ∧
        (∀ x : {x : Fin 4 // x ∉ A}, (c x).val = k.val)
    · have hp' : ∀ x : Fin 4, x ∈ (Finset.univ : Finset (Fin 4)) →
          ((if h : x ∈ A then r ⟨x, h⟩ else c ⟨x, h⟩ : Fin (if x ∈ Finset.univ then d else 1)).val = k.val) :=
        heqv.mpr hp
      dsimp only [L, R]
      rw [ite_eq_left hp.1, ite_eq_left hp.2, ite_eq_left hp', mul_one]
    · have hp' : ¬ ∀ x : Fin 4, x ∈ (Finset.univ : Finset (Fin 4)) →
          ((if h : x ∈ A then r ⟨x, h⟩ else c ⟨x, h⟩ : Fin (if x ∈ Finset.univ then d else 1)).val = k.val) :=
        fun h => hp (heqv.mp h)
      by_cases hp1 : ∀ x : {x : Fin 4 // x ∈ A}, (r x).val = k.val
      · have hp2 : ¬ ∀ x : {x : Fin 4 // x ∉ A}, (c x).val = k.val := fun h => hp ⟨hp1, h⟩
        simp only [L, R, hp1, hp2, hp', ↓reduceIte, mul_zero]
      · simp only [L, R, hp1, hp', ↓reduceIte, zero_mul]
  have hle : M.rank ≤ d := by
    calc M.rank = (L * R).rank := by rw [hMR]
      _ ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card (Fin d) := Matrix.rank_le_card_width L
      _ = d := Fintype.card_fin d
  let constR : Fin d → ((x : {x : Fin 4 // x ∈ A}) → Fin (if x.1 ∈ Finset.univ then d else 1)) :=
    fun k x => Fin.cast (hn_si x.1).symm k
  let constC : Fin d → ((x : {x : Fin 4 // x ∉ A}) → Fin (if x.1 ∈ Finset.univ then d else 1)) :=
    fun k x => Fin.cast (hn_si x.1).symm k
  let L' : Matrix (Fin d) ((x : {x : Fin 4 // x ∈ A}) → Fin (if x.1 ∈ Finset.univ then d else 1)) ℂ := fun k r =>
    if r = constR k then 1 else 0
  let R' : Matrix ((x : {x : Fin 4 // x ∉ A}) → Fin (if x.1 ∈ Finset.univ then d else 1)) (Fin d) ℂ := fun c k =>
    if c = constC k then 1 else 0
  have hLMR : L' * M * R' = 1 := by
    ext k₁ k₂
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single (constR k₁)]
    · have hMR_eval : (M * R') (constR k₁) k₂ = M (constR k₁) (constC k₂) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (constC k₂)]
        · simp [R']
        · intro c _ hc; simp [R', hc]
        · intro hm; exact absurd (Finset.mem_univ (constC k₂)) hm
      have hL1 : L' k₁ (constR k₁) = 1 := by simp [L']
      rw [hL1, one_mul, hMR_eval]
      change M (constR k₁) (constC k₂) = (1 : Matrix (Fin d) (Fin d) ℂ) k₁ k₂
      rw [hMR, Matrix.mul_apply, Matrix.one_apply]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [ite_eq_left rfl, Finset.sum_eq_single k₁]
        · have hR : ∀ x : {x : Fin 4 // x ∈ A}, (constR k₁ x).val = k₁.val := fun x => by
            simp [constR]
          have hC : ∀ x : {x : Fin 4 // x ∉ A}, (constC k₁ x).val = k₁.val := fun x => by
            simp [constC]
          simp [L, R, hR, hC]
        · intro k _ hk_ne
          have hfalse : ¬ (∀ x : {x : Fin 4 // x ∈ A}, (constR k₁ x).val = k.val) := by
            intro h
            have h0 := h ⟨a, haA⟩
            simp only [constR, Fin.val_cast] at h0
            exact hk_ne (Fin.ext h0.symm)
          dsimp only [L]
          rw [ite_eq_right hfalse, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ k₁) hm
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk1 : k = k₁
        · subst hk1
          have hfalse : ¬ (∀ x : {x : Fin 4 // x ∉ A}, (constC k₂ x).val = k.val) := by
            intro h
            have h0 := h ⟨b, hb_notin⟩
            simp only [constC, Fin.val_cast] at h0
            exact hk (Fin.ext h0.symm)
          dsimp only [R]
          rw [ite_eq_right hfalse, mul_zero]
        · have hfalse : ¬ (∀ x : {x : Fin 4 // x ∈ A}, (constR k₁ x).val = k.val) := by
            intro h
            have h0 := h ⟨a, haA⟩
            simp only [constR, Fin.val_cast] at h0
            exact hk1 (Fin.ext h0.symm)
          dsimp only [L]
          rw [ite_eq_right hfalse, zero_mul]
    · intro r _ hr; simp [L', hr]
    · intro hm; exact absurd (Finset.mem_univ (constR k₁)) hm
  have hge : d ≤ M.rank := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).rank = d := by rw [Matrix.rank_one, Fintype.card_fin]
    calc d = (L' * M * R').rank := by rw [hLMR, h1]
      _ ≤ (L' * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-!
## 7. Sharp `k = 4` Phase-Transition Thresholds (`d*_ℍ = 253` & `d*_𝔼 = 12,911`)
-/

/-- **Sharp Ideal-`ℍ²` Crossover (`d ≥ 253`):**
In the ideal `AdS₃` diagonal limit `D_diag = L`, `cw4`'s upper bound strictly drops below
`D_{0,1,2,3}(d)`'s cost `(2L) log₂ d` for **every** `d ≥ 253`. -/
theorem cw4_strict_separation_hyperbolic_ideal_of_253_le (L : ℝ) (hL : 0 < L)
    (d : ℕ) (hd : 253 ≤ d) :
    (L + L / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + (2 * L) * Real.logb 2 4 <
      (2 * L) * Real.logb 2 (d : ℝ) := by
  have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  set t : ℝ := (d : ℝ) - 253
  have ht : 0 ≤ t := by
    have : (253 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by rw [hd1_eq]; linarith
  have hdiff : (d : ℝ) ^ 4 - 256 * ((d - 1 : ℕ) : ℝ) ^ 3 =
      t ^ 4 + 756 * t ^ 3 + 190518 * t ^ 2 + 16006036 * t + 382033 := by
    rw [hd1_eq]
    dsimp [t]
    ring
  have hpos_diff : 0 < (d : ℝ) ^ 4 - 256 * ((d - 1 : ℕ) : ℝ) ^ 3 := by
    rw [hdiff]
    positivity
  have hpoly : 256 * ((d - 1 : ℕ) : ℝ) ^ 3 < (d : ℝ) ^ 4 := by linarith
  have hlog : Real.logb 2 (256 * ((d - 1 : ℕ) : ℝ) ^ 3) < Real.logb 2 ((d : ℝ) ^ 4) :=
    Real.logb_lt_logb (by norm_num) (mul_pos (by norm_num) (pow_pos hd1_pos 3)) hpoly
  have hlhs : Real.logb 2 (256 * ((d - 1 : ℕ) : ℝ) ^ 3) =
      4 * Real.logb 2 4 + 3 * Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
    have h256 : (256 : ℝ) = 4 ^ 4 := by norm_num
    rw [Real.logb_mul (by norm_num) (pow_ne_zero 3 hd1_pos.ne'), h256, Real.logb_pow, Real.logb_pow]
    push_cast; ring
  have hrhs : Real.logb 2 ((d : ℝ) ^ 4) = 4 * Real.logb 2 (d : ℝ) := by
    rw [Real.logb_pow]; push_cast; ring
  rw [hlhs, hrhs] at hlog
  have hmul : (L / 2) * (4 * Real.logb 2 4 + 3 * Real.logb 2 ((d - 1 : ℕ) : ℝ)) <
      (L / 2) * (4 * Real.logb 2 (d : ℝ)) :=
    mul_lt_mul_of_pos_left hlog (by linarith)
  linarith

/-- **Sharp Ideal-`ℍ²` Non-Separation Below Threshold (`2 ≤ d ≤ 252`):**
For every `2 ≤ d ≤ 252`, `253` is optimal: the ideal `ℍ²` upper bound on `littleCW4 d`
does not beat `(2L) log₂ d`. -/
theorem cw4_ideal_upper_ge_ghz_of_le_252 (L : ℝ) (hL : 0 < L)
    (d : ℕ) (hd2 : 2 ≤ d) (hd : d ≤ 252) :
    (2 * L) * Real.logb 2 (d : ℝ) ≤
      (L + L / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + (2 * L) * Real.logb 2 4 := by
  have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    rw [hd1_eq]; linarith
  have hpoly : (d : ℝ) ^ 4 ≤ 256 * ((d - 1 : ℕ) : ℝ) ^ 3 := by
    by_cases h4 : d < 4
    · have : d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl <;> norm_num
    · have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
      have hd252 : (d : ℝ) ≤ 252 := by exact_mod_cast hd
      let f : ℝ → ℝ := fun x => x ^ 4 / (x - 1) ^ 3
      have hderiv : ∀ x ∈ Set.Ici (4 : ℝ),
          HasDerivAt f ((x ^ 3 * (x - 4)) / (x - 1) ^ 4) x := by
        intro x hx
        have hx1 : x - 1 ≠ 0 := by linarith [Set.mem_Ici.mp hx]
        have hd_num : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by
          simpa using (hasDerivAt_pow 4 x)
        have hd_den : HasDerivAt (fun x : ℝ => (x - 1) ^ 3) (3 * (x - 1) ^ 2 * 1) x := by
          exact ((hasDerivAt_id x).sub_const 1).pow 3
        convert hd_num.div hd_den (pow_ne_zero 3 hx1) using 1
        field_simp [hx1]
        ring
      have hmono : MonotoneOn f (Set.Ici (4 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 4)
        · exact continuousOn_of_forall_continuousAt fun x hx =>
            (hderiv x hx).continuousAt
        · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx4 : 4 ≤ x := interior_subset hx
          rw [(hderiv x (interior_subset hx)).deriv]
          have hsub : 0 ≤ x - 4 := by linarith
          positivity
      have hfle : f (d : ℝ) ≤ f 252 := hmono hd4 (by norm_num) hd252
      have h252 : f 252 ≤ 256 := by dsimp [f]; norm_num
      have hdiv : (d : ℝ) ^ 4 / ((d : ℝ) - 1) ^ 3 ≤ 256 := hfle.trans h252
      rw [hd1_eq]
      have h1d : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have hden_pos : (0 : ℝ) < ((d : ℝ) - 1) ^ 3 := by positivity
      exact (div_le_iff₀ hden_pos).mp hdiv
  have hlog : Real.logb 2 ((d : ℝ) ^ 4) ≤ Real.logb 2 (256 * ((d - 1 : ℕ) : ℝ) ^ 3) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity) hpoly
  have hlhs : Real.logb 2 ((d : ℝ) ^ 4) = 4 * Real.logb 2 (d : ℝ) := by
    rw [Real.logb_pow]; push_cast; ring
  have hrhs : Real.logb 2 (256 * ((d - 1 : ℕ) : ℝ) ^ 3) =
      4 * Real.logb 2 4 + 3 * Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
    have h256 : (256 : ℝ) = 4 ^ 4 := by norm_num
    rw [Real.logb_mul (by norm_num) (by positivity), h256, Real.logb_pow, Real.logb_pow]
    push_cast; ring
  rw [hlhs, hrhs] at hlog
  have hmul : (L / 2) * (4 * Real.logb 2 (d : ℝ)) ≤
      (L / 2) * (4 * Real.logb 2 4 + 3 * Real.logb 2 ((d - 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  linarith

private lemma log_one_sub_le_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -(u + u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x => Real.log (1 - x) + (x + x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-(x ^ 2 / (1 - x))) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      exact ((hasDerivAt_id x).const_sub 1).congr_deriv (by ring)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x :=
      h1.log hx1
    have hpoly : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + x) x := by
      have hx2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
      exact (hasDerivAt_id x).add hx2
    exact (hlog.add hpoly).congr_deriv (by field_simp [hx1]; ring)
  have hanti : AntitoneOn g (Set.Ico (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · exact continuousOn_of_forall_continuousAt fun x hx => (hderiv x hx).continuousAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxIco := interior_subset hx
      rw [(hderiv x hxIco).deriv]
      have h1x : 0 < 1 - x := by linarith [hxIco.2]
      have hnonneg : 0 ≤ x ^ 2 / (1 - x) := by positivity
      linarith
  have hle : g u ≤ g 0 := hanti (by exact ⟨le_rfl, by norm_num⟩) ⟨hu0, hu1⟩ hu0
  dsimp [g] at hle
  norm_num at hle
  linarith

private lemma neg_cub_le_log_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -(u + u ^ 2 / 2 + u ^ 3 / (3 * (1 - u))) ≤ Real.log (1 - u) := by
  let h : ℝ → ℝ := fun x => Real.log (1 - x) + (x + x ^ 2 / 2) + x ^ 3 / (3 * (1 - x))
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt h (x ^ 3 / (3 * (1 - x) ^ 2)) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      exact ((hasDerivAt_id x).const_sub 1).congr_deriv (by ring)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x :=
      h1.log hx1
    have hpoly : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + x) x := by
      have hx2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
      exact (hasDerivAt_id x).add hx2
    have hnum : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
      exact (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun x : ℝ => 3 * (1 - x)) (3 * (-1)) x :=
      h1.const_mul 3
    have hrat : HasDerivAt (fun x : ℝ => x ^ 3 / (3 * (1 - x)))
        ((3 * x ^ 2 * (3 * (1 - x)) - x ^ 3 * (3 * (-1))) / (3 * (1 - x)) ^ 2) x :=
      hnum.div hden (mul_ne_zero (by norm_num) hx1)
    exact ((hlog.add hpoly).add hrat).congr_deriv (by field_simp [hx1]; ring)
  have hmono : MonotoneOn h (Set.Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact continuousOn_of_forall_continuousAt fun x hx => (hderiv x hx).continuousAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxIco := interior_subset hx
      rw [(hderiv x hxIco).deriv]
      have hx0 : 0 ≤ x := hxIco.1
      have h1x : 0 < 1 - x := by linarith [hxIco.2]
      positivity
  have hge : h 0 ≤ h u := hmono (by exact ⟨le_rfl, by norm_num⟩) ⟨hu0, hu1⟩ hu0
  dsimp [h] at hge
  norm_num at hge
  linarith

private lemma flat_gap_strictMonoOn :
    StrictMonoOn (fun x : ℝ => 2 * Real.log x - (1 + Real.sqrt 2 / 2) * Real.log (x - 1))
      (Set.Ici (10 : ℝ)) := by
  let c : ℝ := 1 + Real.sqrt 2 / 2
  let g : ℝ → ℝ := fun x => 2 * Real.log x - c * Real.log (x - 1)
  have hsqrt_lt : Real.sqrt 2 < 19601 / 13860 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hderiv : ∀ x ∈ Set.Ici (10 : ℝ),
      HasDerivAt g (2 / x - c / (x - 1)) x := by
    intro x hx
    have hx10 : 10 ≤ x := Set.mem_Ici.mp hx
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    have hlog1 : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 * x⁻¹) x :=
      (Real.hasDerivAt_log hx0).const_mul 2
    have hlog2 : HasDerivAt (fun x : ℝ => c * Real.log (x - 1)) (c * (x - 1)⁻¹) x := by
      have hs : HasDerivAt (fun x : ℝ => x - 1) 1 x := by
        simpa using (hasDerivAt_id x).sub_const 1
      simpa using (hs.log hx1).const_mul c
    convert hlog1.sub hlog2 using 1
    simp [div_eq_mul_inv]
  apply strictMonoOn_of_deriv_pos (convex_Ici 10)
  · exact continuousOn_of_forall_continuousAt fun x hx => (hderiv x hx).continuousAt
  · intro x hx
    have hx10 : 10 < x := by
      simpa [interior_Ici] using hx
    rw [(hderiv x (le_of_lt hx10)).deriv]
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x - 1 := by linarith
    have hc_lt : c < 2 - 2 / 10 := by
      dsimp [c]
      linarith
    have hnum : 0 < 2 * (x - 1) - c * x := by
      have : (2 - c) * x > 2 := by nlinarith
      linarith
    have heq : 2 / x - c / (x - 1) = (2 * (x - 1) - c * x) / (x * (x - 1)) := by
      field_simp [hx0.ne', hx1.ne']
    rw [heq]
    positivity

private lemma log_12960_bounds :
    5 * (0.6931471803 : ℝ) + 4 * 1.0986122885 + 1.6094379123 < Real.log 12960 ∧
    Real.log 12960 < 5 * (0.6931471808 : ℝ) + 4 * 1.0986122888 + 1.6094379126 := by
  have hfact : (12960 : ℝ) = 2 ^ 5 * 3 ^ 4 * 5 := by norm_num
  have hlog : Real.log 12960 = 5 * Real.log 2 + 4 * Real.log 3 + Real.log 5 := by
    rw [hfact, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  constructor <;> linarith

/-- **Sharp Flat-`ℝ²` Non-Separation Below Threshold (`2 ≤ d ≤ 12,910`):**
In flat `ℝ²` (`D_diag = √2 L`), `littleCW4 d`'s upper bound strictly exceeds `(2L) log₂ d`
for every `2 ≤ d ≤ 12,910`. -/
theorem cw4_flat_upper_exceeds_ghz_of_le_12910 (L : ℝ) (hL : 0 < L)
    (d : ℕ) (hd2 : 2 ≤ d) (hd : d ≤ 12910) :
    (2 * L) * Real.logb 2 (d : ℝ) <
      (L + Real.sqrt 2 * L / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + (2 * L) * Real.logb 2 4 := by
  have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcore : 2 * Real.log (d : ℝ) <
      (1 + Real.sqrt 2 / 2) * Real.log ((d - 1 : ℕ) : ℝ) + 4 * Real.log 2 := by
    by_cases h10 : d < 10
    · have hd9 : (d : ℝ) ^ 2 < 16 * ((d - 1 : ℕ) : ℝ) := by
        have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        rw [hd1_eq]; linarith
      have hd1_ge1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        rw [hd1_eq]; linarith
      have hlog_nonneg : 0 ≤ Real.log ((d - 1 : ℕ) : ℝ) := Real.log_nonneg hd1_ge1
      have hc_ge1 : 1 ≤ 1 + Real.sqrt 2 / 2 := by
        have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        linarith
      have hlog_lt : Real.log ((d : ℝ) ^ 2) < Real.log (16 * ((d - 1 : ℕ) : ℝ)) :=
        Real.log_lt_log (by positivity) hd9
      have h2d : Real.log ((d : ℝ) ^ 2) = 2 * Real.log (d : ℝ) := by
        rw [Real.log_pow]; push_cast; ring
      have h16 : Real.log (16 * ((d - 1 : ℕ) : ℝ)) =
          4 * Real.log 2 + Real.log ((d - 1 : ℕ) : ℝ) := by
        have h24 : (16 : ℝ) = 2 ^ 4 := by norm_num
        rw [Real.log_mul (by norm_num) hd1_pos.ne', h24, Real.log_pow]
        push_cast; ring
      rw [h2d, h16] at hlog_lt
      nlinarith
    · have hd10 : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 10 ≤ d)
      have hd12910 : (d : ℝ) ≤ 12910 := by exact_mod_cast hd
      have hmono := flat_gap_strictMonoOn.monotoneOn hd10 (by norm_num) hd12910
      have h12910_sub : (12910 : ℝ) - 1 = 12909 := by norm_num
      have hd_gap_le : 2 * Real.log (d : ℝ) - (1 + Real.sqrt 2 / 2) * Real.log ((d - 1 : ℕ) : ℝ) ≤
          2 * Real.log 12910 - (1 + Real.sqrt 2 / 2) * Real.log 12909 := by
        rw [hd1_eq]
        simpa [h12910_sub] using hmono
      have hu10 : Real.log 12910 ≤
          Real.log 12960 - ((50 / 12960 : ℝ) + (50 / 12960) ^ 2 / 2) := by
        have hsub : (12910 : ℝ) = 12960 * (1 - 50 / 12960) := by norm_num
        rw [hsub, Real.log_mul (by norm_num) (by norm_num)]
        have hle := log_one_sub_le_quad (u := 50 / 12960) (by norm_num) (by norm_num)
        linarith
      have hl09 : Real.log 12960 -
          ((51 / 12960 : ℝ) + (51 / 12960) ^ 2 / 2 + (51 / 12960) ^ 3 / (3 * (1 - 51 / 12960))) ≤
          Real.log 12909 := by
        have hsub : (12909 : ℝ) = 12960 * (1 - 51 / 12960) := by norm_num
        rw [hsub, Real.log_mul (by norm_num) (by norm_num)]
        have hge := neg_cub_le_log_one_sub (u := 51 / 12960) (by norm_num) (by norm_num)
        linarith
      obtain ⟨hl12960, hu12960⟩ := log_12960_bounds
      have hlog09_pos : 0 < Real.log 12909 := Real.log_pos (by norm_num)
      have hsqrt_gt : 8119 / 5741 < Real.sqrt 2 :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      have h2a := Real.log_two_gt_d9
      nlinarith
  have hlogb : 2 * Real.logb 2 (d : ℝ) <
      (1 + Real.sqrt 2 / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + 4 * Real.logb 2 2 := by
    rw [Real.logb, Real.logb, Real.logb]
    rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, div_lt_div_iff_of_pos_right hlog2_pos]
    exact hcore
  have h4eq : Real.logb 2 4 = 2 * Real.logb 2 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.logb_pow]; push_cast; ring
  have hmul := mul_lt_mul_of_pos_left hlogb hL
  rw [h4eq]
  linarith

/-- **Sharp Flat-`ℝ²` Separation (`d ≥ 12,911`):**
In flat `ℝ²` (`D_diag = √2 L`), `littleCW4 d`'s upper bound strictly beats `(2L) log₂ d`
for every `d ≥ 12,911`. -/
theorem cw4_flat_strict_separation_of_12911_le (L : ℝ) (hL : 0 < L)
    (d : ℕ) (hd : 12911 ≤ d) :
    (L + Real.sqrt 2 * L / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + (2 * L) * Real.logb 2 4 <
      (2 * L) * Real.logb 2 (d : ℝ) := by
  have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd12911 : (12911 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmono := flat_gap_strictMonoOn.monotoneOn (by norm_num) (by linarith : (10 : ℝ) ≤ (d : ℝ)) hd12911
  have h12911_sub : (12911 : ℝ) - 1 = 12910 := by norm_num
  have hd_gap_ge : 2 * Real.log 12911 - (1 + Real.sqrt 2 / 2) * Real.log 12910 ≤
      2 * Real.log (d : ℝ) - (1 + Real.sqrt 2 / 2) * Real.log ((d - 1 : ℕ) : ℝ) := by
    rw [hd1_eq]
    simpa [h12911_sub] using hmono
  have hu10 : Real.log 12910 ≤
      Real.log 12960 - ((50 / 12960 : ℝ) + (50 / 12960) ^ 2 / 2) := by
    have hsub : (12910 : ℝ) = 12960 * (1 - 50 / 12960) := by norm_num
    rw [hsub, Real.log_mul (by norm_num) (by norm_num)]
    have hle := log_one_sub_le_quad (u := 50 / 12960) (by norm_num) (by norm_num)
    linarith
  have hl11 : Real.log 12960 -
      ((49 / 12960 : ℝ) + (49 / 12960) ^ 2 / 2 + (49 / 12960) ^ 3 / (3 * (1 - 49 / 12960))) ≤
      Real.log 12911 := by
    have hsub : (12911 : ℝ) = 12960 * (1 - 49 / 12960) := by norm_num
    rw [hsub, Real.log_mul (by norm_num) (by norm_num)]
    have hge := neg_cub_le_log_one_sub (u := 49 / 12960) (by norm_num) (by norm_num)
    linarith
  obtain ⟨hl12960, hu12960⟩ := log_12960_bounds
  have hlog10_pos : 0 < Real.log 12910 := Real.log_pos (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 19601 / 13860 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2b := Real.log_two_lt_d9
  have hcore : (1 + Real.sqrt 2 / 2) * Real.log ((d - 1 : ℕ) : ℝ) + 4 * Real.log 2 <
      2 * Real.log (d : ℝ) := by
    nlinarith
  have hlogb : (1 + Real.sqrt 2 / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + 4 * Real.logb 2 2 <
      2 * Real.logb 2 (d : ℝ) := by
    rw [Real.logb, Real.logb, Real.logb]
    rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, div_lt_div_iff_of_pos_right hlog2_pos]
    exact hcore
  have h4eq : Real.logb 2 4 = 2 * Real.logb 2 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.logb_pow]; push_cast; ring
  have hmul := mul_lt_mul_of_pos_left hlogb hL
  rw [h4eq]
  linarith

/-- **Flat-`ℝ²` `CroftonSpectralSystem` Separation (`d ≥ 12,911`):**
For any convex flat square of side `L` and diagonal `√2 * L`, strict holographic separation
holds for `littleCW4 d` vs `D_{0,1,2,3}(d)` whenever `d ≥ 12,911`. -/
theorem cw4_flat_square_strict_separation_of_12911_le {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 4 ↪ X)
    (L : ℝ) (hL : 0 < L)
    (hmeas : ∀ i : Fin 4, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb i) = false})
    (hcross : CroftonSpace.mu (crossingWalls (emb 0) (emb 1) (emb 2) (emb 3)) = 0)
    (hsides : croftonDist (emb 0) (emb 1) = L ∧ croftonDist (emb 1) (emb 2) = L ∧
              croftonDist (emb 2) (emb 3) = L ∧ croftonDist (emb 3) (emb 0) = L)
    (hdiags : croftonDist (emb 0) (emb 2) = Real.sqrt 2 * L ∧
              croftonDist (emb 1) (emb 3) = Real.sqrt 2 * L)
    (d : ℕ) (hd : 12911 ≤ d) :
    softRank sys emb (littleCW4 d) <
      softRank sys emb (PlacedTensor.sharedIndex Finset.univ d) := by
  have hD : 0 < Real.sqrt 2 * L := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hL
  obtain ⟨hup, hghz⟩ := cw4_curvature_phase_shift sys emb L (Real.sqrt 2 * L) hL hD
    hmeas hcross hsides hdiags d (by omega)
  have hgap := cw4_flat_strict_separation_of_12911_le L hL d hd
  linarith

/-!
## 8. Sprint A Theorem Aliases & `CroftonSpectralSystem` Threshold Corollaries
-/

/-- Alias of `sharedIndex4_cut_rank_eq` matching Sprint A naming. -/
theorem sharedIndex_fin4_cut_rank_eq (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 4))
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) :
    (PlacedTensor.flattenCut (PlacedTensor.sharedIndex (R := ℂ) Finset.univ d) A).rank = d :=
  sharedIndex4_cut_rank_eq d (by omega) A hne hnu

/-- Alias of `cw4_cut_rank_1_3` matching Sprint A naming. -/
theorem cw4_cut_rank_one_three (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 4))
    (hA : A.card = 1 ∨ A.card = 3) :
    (PlacedTensor.flattenCut (littleCW4 d) A).rank = d :=
  cw4_cut_rank_1_3 d hd A hA

/-- Alias of `cw4_cut_rank_2_2` matching Sprint A naming. -/
theorem cw4_cut_rank_two_two (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin 4)) (hA : A.card = 2) :
    (PlacedTensor.flattenCut (littleCW4 d) A).rank = 2 * (d - 1) :=
  cw4_cut_rank_2_2 d hd A hA

/-- Ideal-`ℍ²` `CroftonSpectralSystem` separation at the sharp minimum threshold `d = 253`. -/
theorem cw4_strict_separation_hyperbolic_ideal_at_253 {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 4 ↪ X)
    (L : ℝ) (hL : 0 < L)
    (hmeas : ∀ i : Fin 4, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb i) = false})
    (hcross : CroftonSpace.mu (crossingWalls (emb 0) (emb 1) (emb 2) (emb 3)) = 0)
    (hsides : croftonDist (emb 0) (emb 1) = L ∧ croftonDist (emb 1) (emb 2) = L ∧
              croftonDist (emb 2) (emb 3) = L ∧ croftonDist (emb 3) (emb 0) = L)
    (hdiags : croftonDist (emb 0) (emb 2) = L ∧ croftonDist (emb 1) (emb 3) = L) :
    softRank sys emb (littleCW4 253) <
      softRank sys emb (PlacedTensor.sharedIndex Finset.univ 253) := by
  obtain ⟨hup, hghz⟩ := cw4_curvature_phase_shift sys emb L L hL hL hmeas hcross hsides hdiags 253 (by decide)
  have hgap := cw4_strict_separation_hyperbolic_ideal_of_253_le L hL 253 le_rfl
  norm_num at hup hghz hgap
  linarith

/-- Sharp ideal-`ℍ²` non-separation for every `2 ≤ d ≤ 252`. -/
theorem cw4_no_separation_hyperbolic_ideal_le_252 (L : ℝ) (hL : 0 < L)
    (d : ℕ) (hd2 : 2 ≤ d) (hd : d ≤ 252) :
    (2 * L) * Real.logb 2 (d : ℝ) ≤
      (L + L / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) + (2 * L) * Real.logb 2 4 :=
  cw4_ideal_upper_ge_ghz_of_le_252 L hL d hd2 hd

/-- Sharp flat-`ℝ²` separation at `d = 12,911`. -/
theorem cw4_flat_strict_separation_at_12911 (L : ℝ) (hL : 0 < L) :
    (L + Real.sqrt 2 * L / 2) * Real.logb 2 12910 + (2 * L) * Real.logb 2 4 <
      (2 * L) * Real.logb 2 12911 := by
  simpa using cw4_flat_strict_separation_of_12911_le L hL 12911 le_rfl

/-- Sharp flat-`ℝ²` non-separation at `d = 12,910`. -/
theorem cw4_flat_upper_exceeds_ghz_at_12910 (L : ℝ) (hL : 0 < L) :
    (2 * L) * Real.logb 2 12910 <
      (L + Real.sqrt 2 * L / 2) * Real.logb 2 12909 + (2 * L) * Real.logb 2 4 := by
  simpa using cw4_flat_upper_exceeds_ghz_of_le_12910 L hL 12910 (by norm_num) le_rfl

end ATG.Geometry
