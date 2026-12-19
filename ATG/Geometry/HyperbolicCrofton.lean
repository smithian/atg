module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import ATG.Tier2.CroftonPlacedTensors
public import ATG.Geometry.EuclideanCrofton

/-!
# Hyperbolic Crofton Space on the Poincaré Upper Half-Plane `ℍ`

This file instantiates `ATG.Tier2.CroftonSpace` concretely on Mathlib's `UpperHalfPlane` (`ℍ`):
- **Walls** are oriented ideal boundary endpoint pairs `(a, b) ∈ ℝ × ℝ`.
- **Measure (`hypMu`)** is the `SL₂(ℝ)`-invariant Santaló/Crofton geodesic measure
  `2 / (b - a)² da db` on `{ (a, b) | a < b }`, normalized so that `croftonDist` agrees
  exactly with the hyperbolic Riemannian distance `dist`.
- **Sides (`hypSide`)** test whether `z ∈ ℍ` lies strictly inside the Euclidean semicircle
  with diameter `[a, b]` on `∂ℍ = ℝ` (`a < b ∧ (z.re - a)(z.re - b) + z.im² < 0`).

We prove:
1. `hyp_cut_finite` and `instCroftonSpaceUpperHalfPlane : CroftonSpace UpperHalfPlane` (`sorry`-free).
2. `hyp_croftonDist_vertical`: exact geodesic distance calibration along vertical geodesics:
   `croftonDist z₁ z₂ = dist z₁ z₂ = Real.log (z₂.im / z₁.im)`.
3. `hyp_croftonWidth_triple`: the universal 3-point Crofton identity instantiated on `ℍ`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Topology
open Classical Filter MeasureTheory ATG.Tier2 UpperHalfPlane

namespace ATG.Geometry

/-!
## 1. Invariant Geodesic Measure & Semicircle Side Predicate on `ℍ`
-/

/-- The `SL₂(ℝ)`-invariant Crofton geodesic density `2 / (b - a)²` on `{ (a, b) | a < b }`.
The factor `2` balances the `1 / 2` in `croftonWidth`, yielding `croftonDist = dist` on `ℍ`. -/
def hypDensity (w : ℝ × ℝ) : ℝ≥0∞ :=
  if w.1 < w.2 then ENNReal.ofReal (((2 : ℕ) : ℝ) / (w.2 - w.1) ^ 2) else 0

/-- The `SL₂(ℝ)`-invariant Crofton measure on oriented geodesic endpoints `(a, b) ∈ ℝ × ℝ`. -/
def hypMu : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity hypDensity

/-- Predicate testing whether `z ∈ ℍ` lies strictly inside the hyperbolic geodesic semicircle
with ideal endpoints `w.1 < w.2`. Since `(x - a)(x - b) + y² = (x - (a+b)/2)² + y² - ((b-a)/2)²`,
this is equivalent to `dist z ((a+b)/2) < (b-a)/2` when `a < b`. -/
def inSemicircle (w : ℝ × ℝ) (z : UpperHalfPlane) : Prop :=
  w.1 < w.2 ∧ (z.re - w.1) * (z.re - w.2) + z.im ^ 2 < 0

/-- Side indicator assigning `true` inside the semicircle `w` and `false` outside (or if `w.2 ≤ w.1`). -/
def hypSide (w : ℝ × ℝ) (z : UpperHalfPlane) : Bool :=
  decide (inSemicircle w z)

@[simp] lemma hypSide_eq_true (w : ℝ × ℝ) (z : UpperHalfPlane) :
    hypSide w z = true ↔ inSemicircle w z := iff_of_eq decide_eq_true_eq

@[simp] lemma hypSide_eq_false (w : ℝ × ℝ) (z : UpperHalfPlane) :
    hypSide w z = false ↔ ¬inSemicircle w z := decide_eq_false_iff_not

lemma measurable_hypDensity : Measurable hypDensity := by
  unfold hypDensity
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
  refine ENNReal.continuous_ofReal.measurable.comp ?_
  exact measurable_const.div ((measurable_snd.sub measurable_fst).pow_const 2)

lemma measurableSet_hypSide_true (z : UpperHalfPlane) :
    MeasurableSet {w : ℝ × ℝ | hypSide w z = true} := by
  have hset : {w : ℝ × ℝ | hypSide w z = true} =
      {w : ℝ × ℝ | w.1 < w.2} ∩ {w : ℝ × ℝ | (z.re - w.1) * (z.re - w.2) + z.im ^ 2 < 0} := by
    ext w
    simp [inSemicircle]
  rw [hset]
  refine (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_lt ?_ measurable_const)
  exact ((continuous_const.sub continuous_fst).mul (continuous_const.sub continuous_snd) |>.add
    continuous_const).measurable

lemma measurableSet_hypSide_false (z : UpperHalfPlane) :
    MeasurableSet {w : ℝ × ℝ | hypSide w z = false} := by
  have hcomp : {w : ℝ × ℝ | hypSide w z = false} = ({w : ℝ × ℝ | hypSide w z = true})ᶜ := by
    ext w
    cases hypSide w z <;> simp
  rw [hcomp]
  exact (measurableSet_hypSide_true z).compl

lemma measurableSet_hyp_separatingWalls (I : Finset UpperHalfPlane) :
    MeasurableSet {w : ℝ × ℝ | (∃ x ∈ I, hypSide w x = false) ∧ (∃ y ∈ I, hypSide w y = true)} := by
  have h1 : MeasurableSet {w : ℝ × ℝ | ∃ x ∈ I, hypSide w x = false} := by
    have : {w : ℝ × ℝ | ∃ x ∈ I, hypSide w x = false} =
        ⋃ x ∈ I, {w : ℝ × ℝ | hypSide w x = false} := by ext w; simp
    rw [this]
    exact Finset.measurableSet_biUnion I (fun x _ => measurableSet_hypSide_false x)
  have h2 : MeasurableSet {w : ℝ × ℝ | ∃ y ∈ I, hypSide w y = true} := by
    have : {w : ℝ × ℝ | ∃ y ∈ I, hypSide w y = true} =
        ⋃ y ∈ I, {w : ℝ × ℝ | hypSide w y = true} := by ext w; simp
    rw [this]
    exact Finset.measurableSet_biUnion I (fun y _ => measurableSet_hypSide_true y)
  exact h1.inter h2

/-!
## 2. Exact `1 / (b - a)²` Integral Helpers (No Change of Variables Required)
-/

private lemma setLIntegral_two_div_sub_sq_Ioc {a p q : ℝ} (hap : a < p) (hpq : p ≤ q) :
    ∫⁻ b in Set.Ioc p q, ENNReal.ofReal (2 / (b - a) ^ 2) =
      ENNReal.ofReal (2 / (p - a) - 2 / (q - a)) := by
  let f : ℝ → ℝ := fun b => 2 / (b - a) ^ 2
  have hcontIcc : ContinuousOn f (Set.Icc p q) := by
    refine ContinuousOn.div continuousOn_const ((continuousOn_id.sub continuousOn_const).pow 2) ?_
    intro b hb
    have hpos : 0 < b - a := by linarith [hb.1]
    exact pow_ne_zero 2 hpos.ne'
  have hcont : ContinuousOn f (Set.uIcc p q) := Set.uIcc_of_le hpq ▸ hcontIcc
  have hint_able : IntegrableOn f (Set.Ioc p q) volume :=
    (hcontIcc.intervalIntegrable_of_Icc hpq).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc p q)] f :=
    ae_of_all _ (fun b => by dsimp [f]; positivity)
  rw [ofReal_integral_eq_lintegral_ofReal hint_able hnn |>.symm,
    ← intervalIntegral.integral_of_le hpq]
  have hderiv : ∀ b ∈ Set.uIcc p q,
      HasDerivAt (fun t : ℝ => -(2 : ℝ) * (t - a)⁻¹) (f b) b := by
    intro b hb
    rw [Set.uIcc_of_le hpq] at hb
    have hne : b - a ≠ 0 := by linarith [hb.1]
    have hinv := ((hasDerivAt_id b).sub_const a).inv hne
    have hmul := hinv.const_mul (-(2 : ℝ))
    convert hmul using 1
    dsimp [f]
    simp only [id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hring : -(2 : ℝ) * (q - a)⁻¹ - (-(2 : ℝ) * (p - a)⁻¹) = 2 / (p - a) - 2 / (q - a) := by
    ring
  rw [hring]

private lemma setLIntegral_two_div_sub_sq_Ioi {a p : ℝ} (hap : a < p) :
    ∫⁻ b in Set.Ioi p, ENNReal.ofReal (2 / (b - a) ^ 2) =
      ENNReal.ofReal (2 / (p - a)) := by
  let g : ℝ → ℝ≥0∞ := fun b => ENNReal.ofReal (2 / (b - a) ^ 2)
  let seq : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Ioc p (p + (n : ℝ))).indicator g
  have hUnion : Set.Ioi p = ⋃ n : ℕ, Set.Ioc p (p + (n : ℝ)) := by
    ext b
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hb
      obtain ⟨n, hn⟩ := exists_nat_ge (b - p)
      exact ⟨n, hb, by linarith⟩
    · rintro ⟨n, hb, _⟩
      exact hb
  have hsup : ∀ b, (Set.Ioi p).indicator g b = ⨆ n : ℕ, seq n b := by
    intro b
    by_cases hb : b ∈ Set.Ioi p
    · have hb_u : b ∈ ⋃ n : ℕ, Set.Ioc p (p + (n : ℝ)) := hUnion ▸ hb
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hb_u
      rw [Set.indicator_of_mem hb]
      refine le_antisymm ?_ (iSup_le fun n => ?_)
      · exact le_iSup_of_le n₀ (by simp [seq, hn₀])
      · by_cases hn : b ∈ Set.Ioc p (p + (n : ℝ))
        · simp [seq, hn]
        · simp [seq, hn]
    · have hnot : ∀ n : ℕ, b ∉ Set.Ioc p (p + (n : ℝ)) := fun n hmem =>
        hb (hUnion ▸ Set.mem_iUnion.mpr ⟨n, hmem⟩)
      simp [seq, hb, hnot]
  have hmeas_g : Measurable g :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.div ((measurable_id.sub measurable_const).pow_const 2))
  have hmeas_seq : ∀ n : ℕ, Measurable (seq n) := fun n => hmeas_g.indicator measurableSet_Ioc
  have hmono_seq : Monotone seq := by
    intro m n hmn b
    by_cases hm : b ∈ Set.Ioc p (p + (m : ℝ))
    · have hn : b ∈ Set.Ioc p (p + (n : ℝ)) :=
        ⟨hm.1, hm.2.trans (by gcongr)⟩
      simp [seq, hm, hn]
    · simp [seq, hm]
  rw [← lintegral_indicator measurableSet_Ioi, lintegral_congr hsup, lintegral_iSup hmeas_seq hmono_seq]
  have hval : ∀ n : ℕ, ∫⁻ b, seq n b = ENNReal.ofReal (2 / (p - a) - 2 / (p + (n : ℝ) - a)) := by
    intro n
    rw [lintegral_indicator measurableSet_Ioc]
    exact setLIntegral_two_div_sub_sq_Ioc hap (by linarith)
  simp_rw [hval]
  have hmono_val : Monotone (fun n : ℕ => ENNReal.ofReal (2 / (p - a) - 2 / (p + (n : ℝ) - a))) := by
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    have hle : p + (m : ℝ) - a ≤ p + (n : ℝ) - a := by gcongr
    have hpos : 0 < p + (m : ℝ) - a := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv : 2 / (p + (n : ℝ) - a) ≤ 2 / (p + (m : ℝ) - a) :=
      div_le_div_of_nonneg_left (by norm_num) hpos hle
    linarith
  have htend_denom : Tendsto (fun n : ℕ => (p - a) + (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have htend_inv : Tendsto (fun n : ℕ => 2 / (p + (n : ℝ) - a)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => 2 / (p + (n : ℝ) - a)) =
        fun n : ℕ => 2 * ((p - a) + (n : ℝ))⁻¹ := by
      ext n; ring
    rw [heq]
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp htend_denom)
  have htend_sub : Tendsto (fun n : ℕ => 2 / (p - a) - 2 / (p + (n : ℝ) - a))
      atTop (𝓝 (2 / (p - a))) := by
    simpa using tendsto_const_nhds.sub htend_inv
  have htend_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (2 / (p - a) - 2 / (p + (n : ℝ) - a)))
      atTop (𝓝 (ENNReal.ofReal (2 / (p - a)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_sub
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend_enn

private lemma setLIntegral_two_div_sub_sq_Ioc_left {q b : ℝ} (hqb : q < b) (p : ℝ) (hpq : p ≤ q) :
    ∫⁻ a in Set.Ico p q, ENNReal.ofReal (2 / (b - a) ^ 2) =
      ENNReal.ofReal (2 / (b - q) - 2 / (b - p)) := by
  let f : ℝ → ℝ := fun a => 2 / (b - a) ^ 2
  have hcontIcc : ContinuousOn f (Set.Icc p q) := by
    refine ContinuousOn.div continuousOn_const ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro a ha
    have hpos : 0 < b - a := by linarith [ha.2]
    exact pow_ne_zero 2 hpos.ne'
  have hcont : ContinuousOn f (Set.uIcc p q) := Set.uIcc_of_le hpq ▸ hcontIcc
  rw [Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Ioc]
  have hint_able : IntegrableOn f (Set.Ioc p q) volume :=
    (hcontIcc.intervalIntegrable_of_Icc hpq).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc p q)] f :=
    ae_of_all _ (fun a => by dsimp [f]; positivity)
  rw [ofReal_integral_eq_lintegral_ofReal hint_able hnn |>.symm,
    ← intervalIntegral.integral_of_le hpq]
  have hderiv : ∀ a ∈ Set.uIcc p q,
      HasDerivAt (fun t : ℝ => (2 : ℝ) * (b - t)⁻¹) (f a) a := by
    intro a ha
    rw [Set.uIcc_of_le hpq] at ha
    have hne : b - a ≠ 0 := by linarith [ha.2]
    have hsub : HasDerivAt (fun t : ℝ => b - t) (-1) a := by
      have h' : HasDerivAt (fun t : ℝ => b + -t) (-1) a := by
        simpa using (hasDerivAt_id a).neg.const_add b
      convert h' using 1
    have hinv := hsub.inv hne
    have hmul := hinv.const_mul (2 : ℝ)
    convert hmul using 1
    dsimp [f]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hring : (2 : ℝ) * (b - q)⁻¹ - (2 : ℝ) * (b - p)⁻¹ = 2 / (b - q) - 2 / (b - p) := by
    ring
  rw [hring]

private lemma setLIntegral_two_div_sub_sq_Iio {q b : ℝ} (hqb : q < b) :
    ∫⁻ a in Set.Iio q, ENNReal.ofReal (2 / (b - a) ^ 2) =
      ENNReal.ofReal (2 / (b - q)) := by
  let g : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (2 / (b - a) ^ 2)
  let seq : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Ico (q - (n : ℝ)) q).indicator g
  have hUnion : Set.Iio q = ⋃ n : ℕ, Set.Ico (q - (n : ℝ)) q := by
    ext a
    simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro ha
      obtain ⟨n, hn⟩ := exists_nat_ge (q - a)
      exact ⟨n, by linarith, ha⟩
    · rintro ⟨n, _, ha⟩
      exact ha
  have hsup : ∀ a, (Set.Iio q).indicator g a = ⨆ n : ℕ, seq n a := by
    intro a
    by_cases ha : a ∈ Set.Iio q
    · have ha_u : a ∈ ⋃ n : ℕ, Set.Ico (q - (n : ℝ)) q := hUnion ▸ ha
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp ha_u
      rw [Set.indicator_of_mem ha]
      refine le_antisymm ?_ (iSup_le fun n => ?_)
      · exact le_iSup_of_le n₀ (by simp [seq, hn₀])
      · by_cases hn : a ∈ Set.Ico (q - (n : ℝ)) q
        · simp [seq, hn]
        · simp [seq, hn]
    · have hnot : ∀ n : ℕ, a ∉ Set.Ico (q - (n : ℝ)) q := fun n hmem =>
        ha (hUnion ▸ Set.mem_iUnion.mpr ⟨n, hmem⟩)
      simp [seq, ha, hnot]
  have hmeas_g : Measurable g :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.div ((measurable_const.sub measurable_id).pow_const 2))
  have hmeas_seq : ∀ n : ℕ, Measurable (seq n) := fun n => hmeas_g.indicator measurableSet_Ico
  have hmono_seq : Monotone seq := by
    intro m n hmn a
    by_cases hm : a ∈ Set.Ico (q - (m : ℝ)) q
    · have hn : a ∈ Set.Ico (q - (n : ℝ)) q :=
        ⟨(by linarith [show (m : ℝ) ≤ n by gcongr, hm.1]), hm.2⟩
      simp [seq, hm, hn]
    · simp [seq, hm]
  rw [← lintegral_indicator measurableSet_Iio, lintegral_congr hsup, lintegral_iSup hmeas_seq hmono_seq]
  have hval : ∀ n : ℕ, ∫⁻ a, seq n a = ENNReal.ofReal (2 / (b - q) - 2 / (b - (q - (n : ℝ)))) := by
    intro n
    rw [lintegral_indicator measurableSet_Ico]
    exact setLIntegral_two_div_sub_sq_Ioc_left hqb (q - (n : ℝ)) (by linarith)
  simp_rw [hval]
  have hmono_val : Monotone (fun n : ℕ => ENNReal.ofReal (2 / (b - q) - 2 / (b - (q - (n : ℝ))))) := by
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    have hle : b - (q - (m : ℝ)) ≤ b - (q - (n : ℝ)) := by gcongr
    have hpos : 0 < b - (q - (m : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv : 2 / (b - (q - (n : ℝ))) ≤ 2 / (b - (q - (m : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) hpos hle
    linarith
  have htend_denom : Tendsto (fun n : ℕ => (b - q) + (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have htend_inv : Tendsto (fun n : ℕ => 2 / (b - (q - (n : ℝ)))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => 2 / (b - (q - (n : ℝ)))) =
        fun n : ℕ => 2 * ((b - q) + (n : ℝ))⁻¹ := by
      ext n; ring
    rw [heq]
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp htend_denom)
  have htend_sub : Tendsto (fun n : ℕ => 2 / (b - q) - 2 / (b - (q - (n : ℝ))))
      atTop (𝓝 (2 / (b - q))) := by
    simpa using tendsto_const_nhds.sub htend_inv
  have htend_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (2 / (b - q) - 2 / (b - (q - (n : ℝ)))))
      atTop (𝓝 (ENNReal.ofReal (2 / (b - q)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_sub
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend_enn

/-!
## 3. Finiteness of Separating Geodesics & `CroftonSpace UpperHalfPlane` Instance
-/

/-- If `a < b` and `z` lies strictly inside the semicircle `(a, b)`, then `a < z.re < b`
and `(z.re - a) * (b - z.re) > z.im²`. -/
private lemma inSemicircle_bounds {w : ℝ × ℝ} {z : UpperHalfPlane} (hw : inSemicircle w z) :
    w.1 < z.re ∧ z.re < w.2 ∧ z.im ^ 2 < (z.re - w.1) * (w.2 - z.re) := by
  have hprod : z.im ^ 2 < (z.re - w.1) * (w.2 - z.re) := by linarith [hw.2]
  have hpos : 0 < (z.re - w.1) * (w.2 - z.re) := by
    have hy : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
    linarith
  rcases mul_pos_iff.mp hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨by linarith, by linarith, hprod⟩
  · exfalso
    linarith [hw.1]

/-- For any two points `z₁, z₂ ∈ ℍ`, the measure of geodesics containing `z₁` strictly inside
while leaving `z₂` outside/on is finite. -/
theorem hyp_pair_one_sided_finite (z₁ z₂ : UpperHalfPlane) :
    hypMu {w : ℝ × ℝ | inSemicircle w z₁ ∧ ¬inSemicircle w z₂} < ⊤ := by
  let x₁ : ℝ := z₁.re
  let y₁ : ℝ := z₁.im
  let x₂ : ℝ := z₂.re
  let y₂ : ℝ := z₂.im
  let M : ℝ := |x₂ - x₁| + 1
  let R : ℝ := M + max 1 (y₂ ^ 2)
  have hM_pos : 0 < M := by positivity
  have hy₁_pos : 0 < y₁ := z₁.im_pos
  have hMR : M ≤ R := by dsimp [R]; linarith [le_max_left (1 : ℝ) (y₂ ^ 2)]
  let S₁ : Set (ℝ × ℝ) :=
    {w : ℝ × ℝ | w.1 ∈ Set.Ico (x₁ - M) x₁ ∧ x₁ + y₁ ^ 2 / (x₁ - w.1) < w.2}
  let S₂ : Set (ℝ × ℝ) :=
    {w : ℝ × ℝ | w.2 ∈ Set.Ioc x₁ (x₁ + M) ∧ w.1 < x₁ - y₁ ^ 2 / (w.2 - x₁)}
  let S₃ : Set (ℝ × ℝ) :=
    Set.Ico (x₁ - R) (x₁ - M) ×ˢ Set.Ioc (x₁ + M) (x₁ + R)
  have hm₁ : MeasurableSet S₁ := by
    refine (measurableSet_Ico.preimage measurable_fst).inter (measurableSet_lt ?_ measurable_snd)
    exact measurable_const.add (measurable_const.div (measurable_const.sub measurable_fst))
  have hm₂ : MeasurableSet S₂ := by
    refine (measurableSet_Ioc.preimage measurable_snd).inter (measurableSet_lt measurable_fst ?_)
    exact measurable_const.sub (measurable_const.div (measurable_snd.sub measurable_const))
  have hm₃ : MeasurableSet S₃ := measurableSet_Ico.prod measurableSet_Ioc
  have hcover : {w : ℝ × ℝ | inSemicircle w z₁ ∧ ¬inSemicircle w z₂} ⊆ S₁ ∪ S₂ ∪ S₃ := by
    rintro ⟨a, b⟩ ⟨hw1, hw2⟩
    obtain ⟨ha1, hb1, hprod1⟩ := inSemicircle_bounds hw1
    have hnot2 : (x₂ - a) * (b - x₂) ≤ y₂ ^ 2 := by
      have h : ¬ ((x₂ - a) * (x₂ - b) + y₂ ^ 2 < 0) := fun hc => hw2 ⟨hw1.1, hc⟩
      linarith
    by_cases hA : x₁ - M ≤ a
    · left; left
      refine ⟨⟨hA, ha1⟩, ?_⟩
      have hu : 0 < x₁ - a := by linarith
      have : y₁ ^ 2 / (x₁ - a) < b - x₁ := (div_lt_iff₀ hu).mpr (by linarith)
      linarith
    · by_cases hB : b ≤ x₁ + M
      · left; right
        refine ⟨⟨hb1, hB⟩, ?_⟩
        have hv : 0 < b - x₁ := by linarith
        have : y₁ ^ 2 / (b - x₁) < x₁ - a := (div_lt_iff₀ hv).mpr (by linarith)
        linarith
      · right
        push Not at hA hB
        have hua : 1 < x₂ - a := by
          have hdx : -(x₂ - x₁) ≤ |x₂ - x₁| := neg_le_abs _
          dsimp [M] at hA
          linarith
        have hvb : 1 < b - x₂ := by
          have hdx : x₂ - x₁ ≤ |x₂ - x₁| := le_abs_self _
          dsimp [M] at hB
          linarith
        have hub_le : x₂ - a ≤ y₂ ^ 2 := by
          have : x₂ - a ≤ (x₂ - a) * (b - x₂) := by nlinarith
          exact this.trans hnot2
        have hvb_le : b - x₂ ≤ y₂ ^ 2 := by
          have : b - x₂ ≤ (x₂ - a) * (b - x₂) := by nlinarith
          exact this.trans hnot2
        have hx1a : x₁ - a ≤ R := by
          have hdx : x₁ - x₂ ≤ |x₂ - x₁| := by rw [abs_sub_comm]; exact le_abs_self _
          dsimp [R, M]
          linarith [le_max_right (1 : ℝ) (y₂ ^ 2)]
        have hbx1 : b - x₁ ≤ R := by
          have hdx : x₂ - x₁ ≤ |x₂ - x₁| := le_abs_self _
          dsimp [R, M]
          linarith [le_max_right (1 : ℝ) (y₂ ^ 2)]
        exact ⟨⟨by linarith, hA⟩, ⟨hB, by linarith⟩⟩
  have hfin₁ : hypMu S₁ < ⊤ := by
    rw [hypMu, withDensity_apply hypDensity hm₁,
      ← lintegral_indicator hm₁,
      lintegral_prod _ (measurable_hypDensity.indicator hm₁).aemeasurable]
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * M / y₁ ^ 2)
    have hbound : ∫⁻ a, ∫⁻ b, S₁.indicator hypDensity (a, b) ≤
        ∫⁻ a, (Set.Ico (x₁ - M) x₁).indicator (fun _ => C) a := by
      refine lintegral_mono fun a => ?_
      by_cases ha : a ∈ Set.Ico (x₁ - M) x₁
      · rw [Set.indicator_of_mem ha]
        let p : ℝ := x₁ + y₁ ^ 2 / (x₁ - a)
        have hu : 0 < x₁ - a := by linarith [ha.2]
        have hap : a < p := by
          dsimp [p]
          have : 0 < y₁ ^ 2 / (x₁ - a) := by positivity
          linarith
        have hslice : (fun b => S₁.indicator hypDensity (a, b)) =
            (Set.Ioi p).indicator (fun b => ENNReal.ofReal (2 / (b - a) ^ 2)) := by
          ext b
          by_cases hb : b ∈ Set.Ioi p
          · have hab : a < b := hap.trans hb
            have hm : (a, b) ∈ S₁ := ⟨ha, hb⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hb]
            simp [hypDensity, hab]
          · have hnm : (a, b) ∉ S₁ := fun h => hb h.2
            simp [hnm, hb]
        rw [hslice, lintegral_indicator measurableSet_Ioi, setLIntegral_two_div_sub_sq_Ioi hap]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpa : p - a = ((x₁ - a) ^ 2 + y₁ ^ 2) / (x₁ - a) := by
          dsimp [p]; field_simp [hu.ne']; ring
        rw [hpa, div_div_eq_mul_div]
        have hden : y₁ ^ 2 ≤ (x₁ - a) ^ 2 + y₁ ^ 2 := by nlinarith [sq_nonneg (x₁ - a)]
        have hnum : 2 * (x₁ - a) ≤ 2 * M := by linarith [ha.1]
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hy₁_pos) hden
      · have hzero : ∀ b, S₁.indicator hypDensity (a, b) = 0 := fun b =>
          Set.indicator_of_notMem (s := S₁) (fun h => ha h.1) _
        simp [ha, hzero]
    refine hbound.trans_lt ?_
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hfin₂ : hypMu S₂ < ⊤ := by
    rw [hypMu, withDensity_apply hypDensity hm₂,
      ← lintegral_indicator hm₂,
      lintegral_prod_symm _ (measurable_hypDensity.indicator hm₂).aemeasurable]
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * M / y₁ ^ 2)
    have hbound : ∫⁻ b, ∫⁻ a, S₂.indicator hypDensity (a, b) ≤
        ∫⁻ b, (Set.Ioc x₁ (x₁ + M)).indicator (fun _ => C) b := by
      refine lintegral_mono fun b => ?_
      by_cases hb : b ∈ Set.Ioc x₁ (x₁ + M)
      · rw [Set.indicator_of_mem hb]
        let q : ℝ := x₁ - y₁ ^ 2 / (b - x₁)
        have hv : 0 < b - x₁ := by linarith [hb.1]
        have hqb : q < b := by
          dsimp [q]
          have : 0 < y₁ ^ 2 / (b - x₁) := by positivity
          linarith
        have hslice : (fun a => S₂.indicator hypDensity (a, b)) =
            (Set.Iio q).indicator (fun a => ENNReal.ofReal (2 / (b - a) ^ 2)) := by
          ext a
          by_cases ha : a ∈ Set.Iio q
          · have hab : a < b := lt_trans ha hqb
            have hm : (a, b) ∈ S₂ := ⟨hb, ha⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem ha]
            simp [hypDensity, hab]
          · have hnm : (a, b) ∉ S₂ := fun h => ha h.2
            simp [hnm, ha]
        rw [hslice, lintegral_indicator measurableSet_Iio, setLIntegral_two_div_sub_sq_Iio hqb]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbq : b - q = ((b - x₁) ^ 2 + y₁ ^ 2) / (b - x₁) := by
          dsimp [q]; field_simp [hv.ne']; ring
        rw [hbq, div_div_eq_mul_div]
        have hden : y₁ ^ 2 ≤ (b - x₁) ^ 2 + y₁ ^ 2 := by nlinarith [sq_nonneg (b - x₁)]
        have hnum : 2 * (b - x₁) ≤ 2 * M := by linarith [hb.2]
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hy₁_pos) hden
      · have hzero : ∀ a, S₂.indicator hypDensity (a, b) = 0 := fun a =>
          Set.indicator_of_notMem (s := S₂) (fun h => hb h.1) _
        simp [hb, hzero]
    refine hbound.trans_lt ?_
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hfin₃ : hypMu S₃ < ⊤ := by
    rw [hypMu, withDensity_apply hypDensity hm₃]
    have hle1 : ∫⁻ w in S₃, hypDensity w ∂(volume.prod volume) ≤ ∫⁻ _ in S₃, (1 : ℝ≥0∞) ∂(volume.prod volume) := by
      refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ ?_)
      rintro ⟨a, b⟩ ⟨⟨_, haM⟩, ⟨hbM, _⟩⟩
      dsimp [hypDensity]
      split_ifs with hab
      · refine ENNReal.ofReal_le_one.mpr ?_
        have hba : 2 ≤ b - a := by dsimp [M] at haM hbM; linarith [abs_nonneg (x₂ - x₁)]
        have hsq : (4 : ℝ) ≤ (b - a) ^ 2 := by nlinarith
        rw [div_le_one (by positivity)]
        linarith
      · exact zero_le_one
    refine hle1.trans_lt ?_
    simp only [setLIntegral_const, one_mul, S₃, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  calc
    hypMu {w : ℝ × ℝ | inSemicircle w z₁ ∧ ¬inSemicircle w z₂}
        ≤ hypMu (S₁ ∪ S₂ ∪ S₃) := measure_mono hcover
    _ ≤ hypMu S₁ + hypMu S₂ + hypMu S₃ :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le S₁ S₂) le_rfl)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hfin₁, hfin₂⟩, hfin₃⟩

/-- Every finite configuration `I ⊆ ℍ` has finite separating hyperbolic geodesic measure. -/
theorem hyp_cut_finite (I : Finset UpperHalfPlane) :
    hypMu {w : ℝ × ℝ | (∃ x ∈ I, hypSide w x = false) ∧ (∃ y ∈ I, hypSide w y = true)} < ⊤ := by
  have hsub :
      {w : ℝ × ℝ | (∃ x ∈ I, hypSide w x = false) ∧ (∃ y ∈ I, hypSide w y = true)} ⊆
        ⋃ p ∈ I ×ˢ I, {w : ℝ × ℝ | inSemicircle w p.2 ∧ ¬inSemicircle w p.1} := by
    intro w ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    simp only [hypSide, decide_eq_true_eq, decide_eq_false_iff_not] at hxf hyt
    exact ⟨hyt, hxf⟩
  refine (measure_mono hsub).trans_lt ?_
  refine (measure_biUnion_finset_le (I ×ˢ I) _).trans_lt ?_
  exact ENNReal.sum_lt_top.mpr (fun p _ => hyp_pair_one_sided_finite p.2 p.1)

instance instCroftonSpaceUpperHalfPlane : CroftonSpace UpperHalfPlane where
  Wall := ℝ × ℝ
  instMeas := inferInstance
  mu := hypMu
  side := hypSide
  cut_finite := hyp_cut_finite

@[simp] private lemma hyp_side_eq (w : ℝ × ℝ) (z : UpperHalfPlane) :
    CroftonSpace.side w z = hypSide w z := rfl

@[simp] private lemma hyp_mu_eq (s : Set (ℝ × ℝ)) :
    CroftonSpace.mu (X := UpperHalfPlane) s = hypMu s := rfl

/-!
## 4. Exact Vertical Distance Calibration & Hyperbolic Triangle Identity
-/

/-- **Hyperbolic Crofton Distance Calibration (Vertical Geodesics):**
For any two vertically aligned points `z₁ = x₀ + i y₁`, `z₂ = x₀ + i y₂` (`0 < y₁ ≤ y₂`) in `ℍ`,
the Crofton distance induced by `hypMu` equals the hyperbolic Riemannian distance `log (y₂ / y₁)`. -/
theorem hyp_croftonDist_vertical (z₁ z₂ : UpperHalfPlane)
    (hre : z₁.re = z₂.re) (him : z₁.im ≤ z₂.im) :
    croftonDist z₁ z₂ = dist z₁ z₂ ∧ dist z₁ z₂ = Real.log (z₂.im / z₁.im) := by
  have hy₁ : 0 < z₁.im := z₁.im_pos
  have hy₂ : 0 < z₂.im := z₂.im_pos
  have hdist : dist z₁ z₂ = Real.log (z₂.im / z₁.im) := by
    have hlog_nn : 0 ≤ Real.log (z₂.im / z₁.im) :=
      Real.log_nonneg ((one_le_div hy₁).mpr him)
    apply Real.cosh_injOn dist_nonneg hlog_nn
    rw [UpperHalfPlane.cosh_dist, Real.cosh_log (div_pos hy₂ hy₁)]
    have hcdist : dist (z₁ : ℂ) (z₂ : ℂ) = z₂.im - z₁.im := by
      rw [Complex.dist_eq, show (z₁ : ℂ) - (z₂ : ℂ) = (((z₁.im - z₂.im : ℝ) : ℂ) * Complex.I) by
        apply Complex.ext <;> simp [hre]]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr him)]
      ring
    rw [hcdist]
    field_simp [hy₁.ne', hy₂.ne']
    ring
  refine ⟨?_, hdist⟩
  rw [hdist]
  rcases eq_or_lt_of_le him with him_eq | him_lt
  · have hzz : z₁ = z₂ := UpperHalfPlane.ext_re_im hre him_eq
    subst hzz
    rw [croftonDist_self, div_self hy₁.ne', Real.log_one]
  · let x₀ : ℝ := z₁.re
    let y₁ : ℝ := z₁.im
    let y₂ : ℝ := z₂.im
    have hy₁' : 0 < y₁ := hy₁
    have hy₂' : 0 < y₂ := hy₂
    have hpair_eq :
        separatingWalls ({z₁, z₂} : Finset UpperHalfPlane) =
          {w : ℝ × ℝ | w.1 < x₀ ∧ w.2 ∈ Set.Ioc (x₀ + y₁ ^ 2 / (x₀ - w.1)) (x₀ + y₂ ^ 2 / (x₀ - w.1))} := by
      ext ⟨a, b⟩
      simp only [separatingWalls, hyp_side_eq, hypSide_eq_true, hypSide_eq_false,
        Finset.mem_insert, Finset.mem_singleton, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨z, hz, hzf⟩, ⟨w, hw, hwt⟩⟩
        rcases hw with rfl | rfl
        · obtain ⟨ha, _, _⟩ := inSemicircle_bounds hwt
          have hu : 0 < x₀ - a := by linarith
          rcases hz with rfl | rfl
          · exact absurd hwt hzf
          · have hnot_lt : ¬ ((z.re - a) * (z.re - b) + z.im ^ 2 < 0) :=
              fun hc => hzf ⟨hwt.1, hc⟩
            have hnot2 : (x₀ - a) * (b - x₀) ≤ y₂ ^ 2 := by
              have hle := not_lt.mp hnot_lt
              dsimp [x₀, y₂]
              rw [← hre] at hle
              linarith
            have hprod1 : y₁ ^ 2 < (x₀ - a) * (b - x₀) := hwt.2 |> fun h => by
              dsimp [x₀, y₁]; linarith
            refine ⟨ha, ?_, ?_⟩
            · have : y₁ ^ 2 / (x₀ - a) < b - x₀ := (div_lt_iff₀ hu).mpr (by linarith)
              linarith
            · have : b - x₀ ≤ y₂ ^ 2 / (x₀ - a) := (le_div_iff₀ hu).mpr (by linarith)
              linarith
        · exfalso
          obtain ⟨_, _, hprod2⟩ := inSemicircle_bounds hwt
          have hprod1 : y₁ ^ 2 < (x₀ - a) * (b - x₀) :=
            (sq_lt_sq' (by linarith) him_lt).trans (by simpa [x₀, y₂, ← hre] using hprod2)
          rcases hz with rfl | rfl
          · apply hzf
            refine ⟨hwt.1, ?_⟩
            dsimp [x₀, y₁] at hprod1
            linarith
          · exact absurd hwt hzf
      · rintro ⟨ha, hL, hU⟩
        have hu : 0 < x₀ - a := by linarith
        have hax : a < b := by
          have : 0 < y₁ ^ 2 / (x₀ - a) := by positivity
          linarith
        have h1 : (x₀ - a) * (x₀ - b) + y₁ ^ 2 < 0 := by
          have hmul : y₁ ^ 2 < (b - x₀) * (x₀ - a) := (div_lt_iff₀ hu).mp (by linarith)
          linarith
        have h2 : 0 ≤ (z₂.re - a) * (z₂.re - b) + y₂ ^ 2 := by
          have hmul : (b - x₀) * (x₀ - a) ≤ y₂ ^ 2 := (le_div_iff₀ hu).mp (by linarith)
          rw [← hre]
          dsimp [x₀, y₂] at *
          linarith
        exact ⟨⟨z₂, Or.inr rfl, fun hc => not_lt.mpr h2 hc.2⟩, ⟨z₁, Or.inl rfl, ⟨hax, h1⟩⟩⟩
    let S : Set (ℝ × ℝ) :=
      {w : ℝ × ℝ | w.1 < x₀ ∧ w.2 ∈ Set.Ioc (x₀ + y₁ ^ 2 / (x₀ - w.1)) (x₀ + y₂ ^ 2 / (x₀ - w.1))}
    have hmS : MeasurableSet S := by
      have hSeq : S = {w : ℝ × ℝ | (∃ x ∈ ({z₁, z₂} : Finset UpperHalfPlane), hypSide w x = false) ∧
          (∃ y ∈ ({z₁, z₂} : Finset UpperHalfPlane), hypSide w y = true)} := by
        change S = separatingWalls ({z₁, z₂} : Finset UpperHalfPlane)
        exact hpair_eq.symm
      rw [hSeq]
      exact measurableSet_hyp_separatingWalls {z₁, z₂}
    have hmu_eval : hypMu S = ENNReal.ofReal (2 * Real.log (y₂ / y₁)) := by
      rw [hypMu, withDensity_apply hypDensity hmS, ← lintegral_indicator hmS,
        lintegral_prod _ (measurable_hypDensity.indicator hmS).aemeasurable]
      let g : ℝ → ℝ := fun a =>
        2 * (x₀ - a) / ((x₀ - a) ^ 2 + y₁ ^ 2) - 2 * (x₀ - a) / ((x₀ - a) ^ 2 + y₂ ^ 2)
      have hinner : ∀ a : ℝ,
          ∫⁻ b, S.indicator hypDensity (a, b) = (Set.Iio x₀).indicator (fun t => ENNReal.ofReal (g t)) a := by
        intro a
        by_cases ha : a < x₀
        · have ha_mem : a ∈ Set.Iio x₀ := ha
          rw [Set.indicator_of_mem ha_mem]
          have hu : 0 < x₀ - a := by linarith
          let p : ℝ := x₀ + y₁ ^ 2 / (x₀ - a)
          let q : ℝ := x₀ + y₂ ^ 2 / (x₀ - a)
          have hap : a < p := by
            dsimp [p]
            have : 0 < y₁ ^ 2 / (x₀ - a) := by positivity
            linarith
          have hpq : p ≤ q := by
            dsimp [p, q]
            have : y₁ ^ 2 ≤ y₂ ^ 2 := by nlinarith
            gcongr
          have hslice : (fun b => S.indicator hypDensity (a, b)) =
              (Set.Ioc p q).indicator (fun b => ENNReal.ofReal (2 / (b - a) ^ 2)) := by
            ext b
            by_cases hb : b ∈ Set.Ioc p q
            · have hab : a < b := hap.trans hb.1
              have hm : (a, b) ∈ S := ⟨ha, hb⟩
              rw [Set.indicator_of_mem hm, Set.indicator_of_mem hb]
              simp [hypDensity, hab]
            · have hnm : (a, b) ∉ S := fun h => hb h.2
              simp [hnm, hb]
          rw [hslice, lintegral_indicator measurableSet_Ioc, setLIntegral_two_div_sub_sq_Ioc hap hpq]
          congr 1
          have hpa : p - a = ((x₀ - a) ^ 2 + y₁ ^ 2) / (x₀ - a) := by
            dsimp [p]; field_simp [hu.ne']; ring
          have hqa : q - a = ((x₀ - a) ^ 2 + y₂ ^ 2) / (x₀ - a) := by
            dsimp [q]; field_simp [hu.ne']; ring
          rw [hpa, hqa]
          dsimp [g]
          field_simp [hu.ne']
        · have hzero : ∀ b, S.indicator hypDensity (a, b) = 0 := fun b =>
            Set.indicator_of_notMem (s := S) (fun h => ha h.1) _
          simp [ha, hzero]
      simp_rw [hinner]
      let seq : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Ico (x₀ - (n : ℝ)) x₀).indicator (fun t => ENNReal.ofReal (g t))
      have hUnion : Set.Iio x₀ = ⋃ n : ℕ, Set.Ico (x₀ - (n : ℝ)) x₀ := by
        ext a
        simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ico]
        constructor
        · intro ha; obtain ⟨n, hn⟩ := exists_nat_ge (x₀ - a); exact ⟨n, by linarith, ha⟩
        · rintro ⟨n, _, ha⟩; exact ha
      have hsup : ∀ a, (Set.Iio x₀).indicator (fun t => ENNReal.ofReal (g t)) a = ⨆ n : ℕ, seq n a := by
        intro a
        by_cases ha : a ∈ Set.Iio x₀
        · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (hUnion ▸ ha)
          rw [Set.indicator_of_mem ha]
          refine le_antisymm (le_iSup_of_le n₀ (by simp [seq, hn₀])) (iSup_le fun n => ?_)
          by_cases hn : a ∈ Set.Ico (x₀ - (n : ℝ)) x₀ <;> simp [seq, hn]
        · have hnot : ∀ n : ℕ, a ∉ Set.Ico (x₀ - (n : ℝ)) x₀ := fun n hmem =>
            ha (hUnion ▸ Set.mem_iUnion.mpr ⟨n, hmem⟩)
          simp [seq, ha, hnot]
      have hcont_g : Continuous g := by
        refine Continuous.sub ?_ ?_
        · exact (continuous_const.mul (continuous_const.sub continuous_id)).div
            (((continuous_const.sub continuous_id).pow 2).add continuous_const)
            (fun t => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy₁')))
        · exact (continuous_const.mul (continuous_const.sub continuous_id)).div
            (((continuous_const.sub continuous_id).pow 2).add continuous_const)
            (fun t => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy₂')))
      have hmeas_seq : ∀ n : ℕ, Measurable (seq n) := fun n =>
        (ENNReal.continuous_ofReal.measurable.comp hcont_g.measurable).indicator measurableSet_Ico
      have hmono_seq : Monotone seq := by
        intro m n hmn a
        by_cases hm : a ∈ Set.Ico (x₀ - (m : ℝ)) x₀
        · have hn : a ∈ Set.Ico (x₀ - (n : ℝ)) x₀ :=
            ⟨(by linarith [show (m : ℝ) ≤ n by gcongr, hm.1]), hm.2⟩
          simp [seq, hm, hn]
        · simp [seq, hm]
      rw [lintegral_congr hsup, lintegral_iSup hmeas_seq hmono_seq]
      let val : ℕ → ℝ := fun n =>
        2 * Real.log (y₂ / y₁) - Real.log (((n : ℝ) ^ 2 + y₂ ^ 2) / ((n : ℝ) ^ 2 + y₁ ^ 2))
      have hval : ∀ n : ℕ, ∫⁻ a, seq n a = ENNReal.ofReal (val n) := by
        intro n
        rw [lintegral_indicator measurableSet_Ico,
          Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Ioc]
        have hle : x₀ - (n : ℝ) ≤ x₀ := by linarith
        have hgnn : ∀ t ∈ Set.Ioc (x₀ - (n : ℝ)) x₀, 0 ≤ g t := by
          intro t ht
          have hu : 0 ≤ x₀ - t := by linarith [ht.2]
          dsimp [g]
          have hden : (x₀ - t) ^ 2 + y₁ ^ 2 ≤ (x₀ - t) ^ 2 + y₂ ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (x₀ - t))
            (by positivity : 0 < (x₀ - t) ^ 2 + y₁ ^ 2) hden
          linarith
        have hint : IntegrableOn g (Set.Ioc (x₀ - (n : ℝ)) x₀) volume :=
          (hcont_g.intervalIntegrable (x₀ - (n : ℝ)) x₀).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hgnn),
          ← intervalIntegral.integral_of_le hle]
        let F : ℝ → ℝ := fun a =>
          Real.log ((x₀ - a) ^ 2 + y₂ ^ 2) - Real.log ((x₀ - a) ^ 2 + y₁ ^ 2)
        have hF : ∀ a ∈ Set.uIcc (x₀ - (n : ℝ)) x₀, HasDerivAt F (g a) a := by
          intro a _
          have hsub : HasDerivAt (fun t : ℝ => x₀ - t) (-1) a := by
            have h' : HasDerivAt (fun t : ℝ => x₀ + -t) (-1) a := by
              simpa using (hasDerivAt_id a).neg.const_add x₀
            convert h' using 1
          have hsq : HasDerivAt (fun t : ℝ => (x₀ - t) ^ 2) (2 * (x₀ - a) ^ 1 * (-1)) a :=
            (hasDerivAt_pow 2 (x₀ - a)).comp a hsub
          have hd2 : HasDerivAt (fun t : ℝ => Real.log ((x₀ - t) ^ 2 + y₂ ^ 2))
              ((-2 * (x₀ - a)) / ((x₀ - a) ^ 2 + y₂ ^ 2)) a := by
            have := (hsq.add_const (y₂ ^ 2)).log (by positivity)
            convert this using 1; ring
          have hd1 : HasDerivAt (fun t : ℝ => Real.log ((x₀ - t) ^ 2 + y₁ ^ 2))
              ((-2 * (x₀ - a)) / ((x₀ - a) ^ 2 + y₁ ^ 2)) a := by
            have := (hsq.add_const (y₁ ^ 2)).log (by positivity)
            convert this using 1; ring
          convert hd2.sub hd1 using 1
          dsimp [g]
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_g.intervalIntegrable _ _)]
        congr 1
        have hF0 : F x₀ = 2 * Real.log (y₂ / y₁) := by
          dsimp [F]
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          rw [← Real.log_div (sq_pos_of_pos hy₂).ne' (sq_pos_of_pos hy₁).ne',
            show y₂ ^ 2 / y₁ ^ 2 = (y₂ / y₁) ^ 2 by ring, Real.log_pow]
          norm_num
        have hFn : F (x₀ - (n : ℝ)) = Real.log (((n : ℝ) ^ 2 + y₂ ^ 2) / ((n : ℝ) ^ 2 + y₁ ^ 2)) := by
          dsimp [F]
          have hdiff : x₀ - (x₀ - (n : ℝ)) = (n : ℝ) := by ring
          rw [hdiff, ← Real.log_div (by positivity) (by positivity)]
        rw [hF0, hFn]
      simp_rw [hval]
      have hmono_val : Monotone (fun n : ℕ => ENNReal.ofReal (val n)) := by
        intro m n hmn
        dsimp only
        rw [← hval m, ← hval n]
        exact lintegral_mono fun a => hmono_seq hmn a
      have htend_ratio : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 + y₂ ^ 2) / ((n : ℝ) ^ 2 + y₁ ^ 2))
          atTop (𝓝 1) := by
        have hinv2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        have ht_num : Tendsto (fun n : ℕ => 1 + y₂ ^ 2 * ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv2)
        have ht_den : Tendsto (fun n : ℕ => 1 + y₁ ^ 2 * ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv2)
        have ht_div := ht_num.div ht_den one_ne_zero
        rw [div_one] at ht_div
        refine ht_div.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        dsimp only [Pi.div_apply]
        field_simp [hn_pos.ne']
      have htend_log : Tendsto (fun n : ℕ => Real.log (((n : ℝ) ^ 2 + y₂ ^ 2) / ((n : ℝ) ^ 2 + y₁ ^ 2)))
          atTop (𝓝 0) := by
        rw [← Real.log_one]
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp htend_ratio
      have htend_val : Tendsto val atTop (𝓝 (2 * Real.log (y₂ / y₁))) := by
        simpa [val] using tendsto_const_nhds.sub htend_log
      have htend_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (val n)) atTop
          (𝓝 (ENNReal.ofReal (2 * Real.log (y₂ / y₁)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_val
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend_enn
    unfold croftonDist croftonWidth
    rw [hpair_eq, hyp_mu_eq, hmu_eval, ENNReal.toReal_ofReal (by
      have h1 : 1 ≤ y₂ / y₁ := (one_le_div hy₁).mpr him_lt.le
      have hlog : 0 ≤ Real.log (y₂ / y₁) := Real.log_nonneg h1
      linarith)]
    ring

/-- **Hyperbolic 3-Point Crofton Identity:**
Any three points `z₀, z₁, z₂ ∈ ℍ` satisfy `Δ(z₀, z₁, z₂) = ½(d_H(z₀, z₁) + d_H(z₁, z₂) + d_H(z₀, z₂))`. -/
theorem hyp_croftonWidth_triple (z₀ z₁ z₂ : UpperHalfPlane) :
    croftonWidth (letI := Classical.propDecidable; ({z₀, z₁, z₂} : Finset UpperHalfPlane)) =
      (1 / 2 : ℝ) * (croftonDist z₀ z₁ + croftonDist z₁ z₂ + croftonDist z₀ z₂) := by
  refine croftonWidth_triple z₀ z₁ z₂ fun z _ => ?_
  change MeasurableSet {w : ℝ × ℝ | hypSide w z = false}
  exact measurableSet_hypSide_false z

/-!
## 5. General Hyperbolic Distance Calibration (`croftonDist = dist` for all `z₁, z₂ ∈ ℍ`)
-/

def hypShift (t : ℝ) (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(z : ℂ) + t, by simpa using z.im_pos⟩

lemma hypShift_re (t : ℝ) (z : UpperHalfPlane) :
    (hypShift t z).re = z.re + t := rfl

lemma hypShift_im (t : ℝ) (z : UpperHalfPlane) :
    (hypShift t z).im = z.im := by
  change ((z : ℂ) + (t : ℂ)).im = z.im
  simp [UpperHalfPlane.coe_im]

def hypScale (a : ℝ) (ha : 0 < a) (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(a : ℂ) * (z : ℂ), by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos ha z.im_pos⟩

lemma hypScale_re (a : ℝ) (ha : 0 < a) (z : UpperHalfPlane) :
    (hypScale a ha z).re = a * z.re := by
  change ((a : ℂ) * (z : ℂ)).re = a * z.re
  simp [Complex.mul_re]

lemma hypScale_im (a : ℝ) (ha : 0 < a) (z : UpperHalfPlane) :
    (hypScale a ha z).im = a * z.im := by
  change ((a : ℂ) * (z : ℂ)).im = a * z.im
  simp [Complex.mul_im]

private lemma mem_sepWalls_pair_iff (x y : UpperHalfPlane) (w : ℝ × ℝ) :
    w ∈ separatingWalls (letI := Classical.propDecidable; ({x, y} : Finset UpperHalfPlane)) ↔
      hypSide w x ≠ hypSide w y := by
  simp only [separatingWalls, hyp_side_eq, Finset.mem_insert, Finset.mem_singleton]
  change ((∃ x₁, (x₁ = x ∨ x₁ = y) ∧ hypSide w x₁ = false) ∧
    ∃ y₁, (y₁ = x ∨ y₁ = y) ∧ hypSide w y₁ = true) ↔ hypSide w x ≠ hypSide w y
  simp only [exists_eq_or_imp, exists_eq_left]
  cases hypSide w x <;> cases hypSide w y <;> decide

def hypInv (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨-(z : ℂ)⁻¹, by
    have hz_ne : (z : ℂ) ≠ 0 := fun h => z.im_pos.ne' (by simp [← UpperHalfPlane.coe_im, h])
    have hns : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr hz_ne
    change 0 < (-(z : ℂ)⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, UpperHalfPlane.coe_im, neg_div, neg_neg]
    exact div_pos z.im_pos hns⟩

lemma hypInv_re (z : UpperHalfPlane) :
    (hypInv z).re = -z.re / (z.re ^ 2 + z.im ^ 2) := by
  have hns : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    change z.re * z.re + z.im * z.im = z.re ^ 2 + z.im ^ 2
    ring
  change (-(z : ℂ)⁻¹).re = _
  rw [Complex.neg_re, Complex.inv_re, hns, neg_div]
  rfl

lemma hypInv_im (z : UpperHalfPlane) :
    (hypInv z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
  have hns : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    change z.re * z.re + z.im * z.im = z.re ^ 2 + z.im ^ 2
    ring
  change (-(z : ℂ)⁻¹).im = _
  rw [Complex.neg_im, Complex.inv_im, hns, neg_div, neg_neg]
  rfl

private lemma dist_hypShift (t : ℝ) (z₁ z₂ : UpperHalfPlane) :
    dist (hypShift t z₁) (hypShift t z₂) = dist z₁ z₂ := by
  apply Real.cosh_injOn dist_nonneg dist_nonneg
  rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist]
  have hcd : dist ((hypShift t z₁ : ℂ)) ((hypShift t z₂ : ℂ)) = dist (z₁ : ℂ) (z₂ : ℂ) := by
    simp only [Complex.dist_eq, hypShift]
    congr 1
    ring
  simp [hcd, hypShift_im]

private lemma dist_hypInv (z₁ z₂ : UpperHalfPlane) :
    dist (hypInv z₁) (hypInv z₂) = dist z₁ z₂ := by
  apply Real.cosh_injOn dist_nonneg dist_nonneg
  rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist]
  have hz₁ : (z₁ : ℂ) ≠ 0 := fun h => z₁.im_pos.ne' (by simp [← UpperHalfPlane.coe_im, h])
  have hz₂ : (z₂ : ℂ) ≠ 0 := fun h => z₂.im_pos.ne' (by simp [← UpperHalfPlane.coe_im, h])
  have hsq₁ : Complex.normSq (z₁ : ℂ) = ‖(z₁ : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hsq₂ : Complex.normSq (z₂ : ℂ) = ‖(z₂ : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hns₁ : Complex.normSq (z₁ : ℂ) = z₁.re ^ 2 + z₁.im ^ 2 := by
    rw [Complex.normSq_apply]; change z₁.re * z₁.re + z₁.im * z₁.im = _; ring
  have hns₂ : Complex.normSq (z₂ : ℂ) = z₂.re ^ 2 + z₂.im ^ 2 := by
    rw [Complex.normSq_apply]; change z₂.re * z₂.re + z₂.im * z₂.im = _; ring
  have hdiff : (-(z₁ : ℂ)⁻¹) - (-(z₂ : ℂ)⁻¹) = ((z₁ : ℂ) - (z₂ : ℂ)) * ((z₁ : ℂ)⁻¹ * (z₂ : ℂ)⁻¹) := by
    field_simp [hz₁, hz₂]
    ring
  have hdist_sq : dist (hypInv z₁ : ℂ) (hypInv z₂ : ℂ) ^ 2 =
      dist (z₁ : ℂ) (z₂ : ℂ) ^ 2 / ((z₁.re ^ 2 + z₁.im ^ 2) * (z₂.re ^ 2 + z₂.im ^ 2)) := by
    rw [Complex.dist_eq, Complex.dist_eq]
    change ‖(-(z₁ : ℂ)⁻¹) - (-(z₂ : ℂ)⁻¹)‖ ^ 2 = _
    rw [hdiff, norm_mul, norm_mul, norm_inv, norm_inv, mul_pow, mul_pow, inv_pow, inv_pow,
      ← hsq₁, ← hsq₂, hns₁, hns₂, ← mul_inv]
    ring
  have hN₁ : 0 < z₁.re ^ 2 + z₁.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z₁.im_pos)
  have hN₂ : 0 < z₂.re ^ 2 + z₂.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z₂.im_pos)
  rw [hdist_sq, hypInv_im, hypInv_im]
  field_simp [hN₁.ne', hN₂.ne', z₁.im_pos.ne', z₂.im_pos.ne']

private lemma hyp_croftonDist_shift (t : ℝ) (z₁ z₂ : UpperHalfPlane) :
    croftonDist (hypShift t z₁) (hypShift t z₂) = croftonDist z₁ z₂ := by
  let S₁ : Set (ℝ × ℝ) := separatingWalls (letI := Classical.propDecidable; ({z₁, z₂} : Finset UpperHalfPlane))
  let S₂ : Set (ℝ × ℝ) := separatingWalls (letI := Classical.propDecidable; ({hypShift t z₁, hypShift t z₂} : Finset UpperHalfPlane))
  have hmS₁ : MeasurableSet S₁ := measurableSet_hyp_separatingWalls _
  have hmS₂ : MeasurableSet S₂ := measurableSet_hyp_separatingWalls _
  have hside : ∀ (a b : ℝ) (z : UpperHalfPlane),
      hypSide (a + t, b + t) (hypShift t z) = hypSide (a, b) z := by
    intro a b z
    apply Bool.eq_iff_iff.mpr
    simp only [hypSide_eq_true, inSemicircle, hypShift_re, hypShift_im, add_lt_add_iff_right]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hmem : ∀ a b : ℝ, (a + t, b + t) ∈ S₂ ↔ (a, b) ∈ S₁ := by
    intro a b
    dsimp only [S₁, S₂]
    rw [mem_sepWalls_pair_iff, mem_sepWalls_pair_iff, hside a b z₁, hside a b z₂]
  have hdens : ∀ a b : ℝ, hypDensity (a + t, b + t) = hypDensity (a, b) := by
    intro a b
    unfold hypDensity
    by_cases hab : a < b
    · have hab' : a + t < b + t := by linarith
      simp [hab, hab', show (b + t) - (a + t) = b - a by ring]
    · have hab' : ¬ (a + t < b + t) := by linarith
      simp [hab, hab']
  have hind : ∀ a b : ℝ, S₂.indicator hypDensity (a + t, b + t) = S₁.indicator hypDensity (a, b) := by
    intro a b
    by_cases h : (a, b) ∈ S₁
    · have h2 : (a + t, b + t) ∈ S₂ := (hmem a b).mpr h
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h, hdens]
    · have h2 : (a + t, b + t) ∉ S₂ := fun hc => h ((hmem a b).mp hc)
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h]
  have hmu : hypMu S₂ = hypMu S₁ := by
    dsimp only [hypMu]
    rw [withDensity_apply hypDensity hmS₂, ← lintegral_indicator hmS₂,
      lintegral_prod _ (measurable_hypDensity.indicator hmS₂).aemeasurable]
    rw [← lintegral_add_right_eq_self _ t]
    conv_lhs =>
      arg 2; ext a
      rw [← lintegral_add_right_eq_self (fun b => S₂.indicator hypDensity (a + t, b)) t]
    simp_rw [hind]
    rw [← lintegral_prod _ (measurable_hypDensity.indicator hmS₁).aemeasurable,
      lintegral_indicator hmS₁, ← withDensity_apply hypDensity hmS₁]
  unfold croftonDist croftonWidth
  change (1 / 2 : ℝ) * (hypMu S₂).toReal = (1 / 2 : ℝ) * (hypMu S₁).toReal
  rw [hmu]

private lemma lintegral_neg_inv_mul (g : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, g x = ∫⁻ x : ℝ, ENNReal.ofReal ((x ^ 2)⁻¹) * g (-x⁻¹) := by
  let s : Set ℝ := ({0} : Set ℝ)ᶜ
  have hs : MeasurableSet s := (measurableSet_singleton 0).compl
  let f : ℝ → ℝ := fun x => -x⁻¹
  let f' : ℝ → ℝ := fun x => (x ^ 2)⁻¹
  have hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    have hd : HasDerivAt f (f' x) x := by
      have hinv := (hasDerivAt_inv hx0).neg
      convert hinv using 1
      dsimp [f']
      ring
    exact hd.hasDerivWithinAt
  have hf_inj : Set.InjOn f s := by
    intro x _ y _ hxy
    have hinv : x⁻¹ = y⁻¹ := neg_inj.mp hxy
    exact inv_inj.mp hinv
  have hf_img : f '' s = s := by
    ext y
    simp only [Set.mem_image, s, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx0, rfl⟩ hy0
      apply hx0
      have h1 : x⁻¹ = 0 := neg_eq_zero.mp hy0
      exact inv_eq_zero.mp h1
    · intro hy0
      refine ⟨-y⁻¹, fun h => hy0 (inv_eq_zero.mp (neg_eq_zero.mp h)), ?_⟩
      dsimp [f]
      simp
  have hsc : volume sᶜ = 0 := by
    simp [s]
  have hL : ∫⁻ x : ℝ, g x = ∫⁻ x in s, g x := by
    rw [← lintegral_add_compl g hs]
    have hz : ∫⁻ x in sᶜ, g x = 0 := setLIntegral_measure_zero sᶜ g hsc
    rw [hz, add_zero]
  have hR : ∫⁻ x : ℝ, ENNReal.ofReal (f' x) * g (f x) = ∫⁻ x in s, ENNReal.ofReal (f' x) * g (f x) := by
    rw [← lintegral_add_compl (fun x => ENNReal.ofReal (f' x) * g (f x)) hs]
    have hz : ∫⁻ x in sᶜ, ENNReal.ofReal (f' x) * g (f x) = 0 :=
      setLIntegral_measure_zero sᶜ _ hsc
    rw [hz, add_zero]
  have hmap : ∫⁻ x in s, g x = ∫⁻ x in s, ENNReal.ofReal (f' x) * g (f x) := by
    conv_lhs => rw [← hf_img]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hs hf' hf_inj g]
    refine setLIntegral_congr_fun hs (fun x _ => ?_)
    have hnn : 0 ≤ f' x := by dsimp [f']; positivity
    rw [abs_of_nonneg hnn]
  rw [hL, hR, hmap]

private lemma hypMu_zero_axes :
    hypMu {w : ℝ × ℝ | w.1 = 0 ∨ w.2 = 0} = 0 := by
  let Z : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 = 0 ∨ w.2 = 0}
  have hmZ : MeasurableSet Z := (measurable_fst (measurableSet_singleton 0)).union
    (measurable_snd (measurableSet_singleton 0))
  have hvolZ : (volume.prod volume) Z = 0 := by
    have hZeq : Z = (({0} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) := by
      ext ⟨a, b⟩; simp [Z]
    rw [hZeq]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod]; simp
    · rw [Measure.prod_prod]; simp
  rw [hypMu, withDensity_apply hypDensity hmZ]
  exact setLIntegral_measure_zero Z hypDensity hvolZ

private lemma hypMu_boundary_eq_zero (z : UpperHalfPlane) :
    hypMu {w : ℝ × ℝ | (z.re - w.1) * (z.re - w.2) + z.im ^ 2 = 0} = 0 := by
  let B : Set (ℝ × ℝ) := {w : ℝ × ℝ | (z.re - w.1) * (z.re - w.2) + z.im ^ 2 = 0}
  have hcont : Continuous fun w : ℝ × ℝ => (z.re - w.1) * (z.re - w.2) + z.im ^ 2 :=
    ((continuous_const.sub continuous_fst).mul (continuous_const.sub continuous_snd)).add continuous_const
  have hmB : MeasurableSet B := measurableSet_eq_fun hcont.measurable measurable_const
  have hvolB : (volume.prod volume) B = 0 := by
    rw [← lintegral_indicator_one hmB, lintegral_prod _ (measurable_one.indicator hmB).aemeasurable]
    have hae_zero : (fun a => ∫⁻ b, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, b)) =ᵐ[volume] 0 := by
      have hae : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ z.re := by
        rw [ae_iff]
        simp
      filter_upwards [hae] with a ha
      have hslice : (fun b => B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, b)) =
          ({z.re + z.im ^ 2 / (z.re - a)} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) := by
        ext b
        have ha' : z.re - a ≠ 0 := sub_ne_zero.mpr ha.symm
        by_cases hb : (a, b) ∈ B
        · have hbeq : b = z.re + z.im ^ 2 / (z.re - a) := by
            have hb0 : (z.re - a) * (z.re - b) + z.im ^ 2 = 0 := hb
            field_simp [ha']
            linarith
          subst hbeq
          rw [Set.indicator_of_mem hb, Set.indicator_of_mem (Set.mem_singleton _)]
          rfl
        · have hbne : b ≠ z.re + z.im ^ 2 / (z.re - a) := by
            intro heq
            apply hb
            dsimp [B]
            rw [heq]
            field_simp [ha']
            ring
          rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hbne]
      rw [hslice, lintegral_indicator_one (measurableSet_singleton _), Real.volume_singleton]
      rfl
    rw [lintegral_congr_ae hae_zero]
    simp
  rw [hypMu, withDensity_apply hypDensity hmB]
  exact setLIntegral_measure_zero B hypDensity hvolB

private lemma hyp_croftonDist_inv (z₁ z₂ : UpperHalfPlane) :
    croftonDist (hypInv z₁) (hypInv z₂) = croftonDist z₁ z₂ := by
  let S₁ : Set (ℝ × ℝ) := separatingWalls (letI := Classical.propDecidable; ({z₁, z₂} : Finset UpperHalfPlane))
  let S₂ : Set (ℝ × ℝ) := separatingWalls (letI := Classical.propDecidable; ({hypInv z₁, hypInv z₂} : Finset UpperHalfPlane))
  let Z0 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 = 0 ∨ w.2 = 0}
  let Bz : UpperHalfPlane → Set (ℝ × ℝ) := fun z =>
    {w : ℝ × ℝ | (z.re - w.1) * (z.re - w.2) + z.im ^ 2 = 0}
  let N₁ := Z0 ∪ Bz z₁ ∪ Bz z₂
  let N₂ := Z0 ∪ Bz (hypInv z₁) ∪ Bz (hypInv z₂)
  have hmZ0 : MeasurableSet Z0 := (measurable_fst (measurableSet_singleton 0)).union
    (measurable_snd (measurableSet_singleton 0))
  have hmBz : ∀ z, MeasurableSet (Bz z) := fun z =>
    measurableSet_eq_fun (((continuous_const.sub continuous_fst).mul
      (continuous_const.sub continuous_snd)).add continuous_const).measurable measurable_const
  have hmN₁ : MeasurableSet N₁ := (hmZ0.union (hmBz z₁)).union (hmBz z₂)
  have hmN₂ : MeasurableSet N₂ := (hmZ0.union (hmBz (hypInv z₁))).union (hmBz (hypInv z₂))
  have hmuN₁ : hypMu N₁ = 0 :=
    le_antisymm (((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hypMu_zero_axes.le (hypMu_boundary_eq_zero z₁).le))
      (hypMu_boundary_eq_zero z₂).le)).trans_eq (by simp)) bot_le
  have hmuN₂ : hypMu N₂ = 0 :=
    le_antisymm (((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hypMu_zero_axes.le (hypMu_boundary_eq_zero (hypInv z₁)).le))
      (hypMu_boundary_eq_zero (hypInv z₂)).le)).trans_eq (by simp)) bot_le
  have hmS₁ : MeasurableSet S₁ := measurableSet_hyp_separatingWalls _
  have hmS₂ : MeasurableSet S₂ := measurableSet_hyp_separatingWalls _
  let E₁ := S₁ \ N₁
  let E₂ := S₂ \ N₂
  have hmE₁ : MeasurableSet E₁ := hmS₁.diff hmN₁
  have hmE₂ : MeasurableSet E₂ := hmS₂.diff hmN₂
  have hmuE₁ : hypMu E₁ = hypMu S₁ := measure_sdiff_null hmuN₁
  have hmuE₂ : hypMu E₂ = hypMu S₂ := measure_sdiff_null hmuN₂
  have hquad : ∀ (a b : ℝ) (z : UpperHalfPlane), a ≠ 0 → b ≠ 0 →
      ((hypInv z).re - (-a⁻¹)) * ((hypInv z).re - (-b⁻¹)) + (hypInv z).im ^ 2 =
        ((z.re - a) * (z.re - b) + z.im ^ 2) / ((z.re ^ 2 + z.im ^ 2) * a * b) := by
    intro a b z ha hb
    have hN : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    rw [hypInv_re, hypInv_im]
    field_simp [ha, hb, hN.ne']
    ring
  have hin_same : ∀ (a b : ℝ) (z : UpperHalfPlane), a ≠ 0 → b ≠ 0 → 0 < a * b →
      (inSemicircle (-a⁻¹, -b⁻¹) (hypInv z) ↔ inSemicircle (a, b) z) := by
    intro a b z ha hb hab_pos
    have hN : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    have hord : -a⁻¹ < -b⁻¹ ↔ a < b := by
      have heq : (-b⁻¹) - (-a⁻¹) = (b - a) / (a * b) := by field_simp [ha, hb]; ring
      constructor <;> intro h
      · have hpos : 0 < (b - a) / (a * b) := by linarith [heq]
        have : 0 < b - a := by
          by_contra hle
          exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hab_pos.le) (not_le.mpr hpos)
        linarith
      · have hpos : 0 < (b - a) / (a * b) := div_pos (by linarith) hab_pos
        linarith [heq]
    have hq := hquad a b z ha hb
    have hden : 0 < (z.re ^ 2 + z.im ^ 2) * a * b := by
      rw [mul_assoc]; exact mul_pos hN hab_pos
    simp only [inSemicircle, hord, hq]
    constructor
    · rintro ⟨h1, hlt⟩
      refine ⟨h1, ?_⟩
      by_contra hge
      have hnonneg : 0 ≤ ((z.re - a) * (z.re - b) + z.im ^ 2) / ((z.re ^ 2 + z.im ^ 2) * a * b) :=
        div_nonneg (not_lt.mp hge) hden.le
      linarith
    · rintro ⟨h1, hlt⟩
      exact ⟨h1, div_neg_of_neg_of_pos hlt hden⟩
  have hin_opp : ∀ (a b : ℝ) (z : UpperHalfPlane), a < 0 → 0 < b →
      ((z.re - a) * (z.re - b) + z.im ^ 2 ≠ 0) →
      (inSemicircle (-b⁻¹, -a⁻¹) (hypInv z) ↔ ¬ inSemicircle (a, b) z) := by
    intro a b z ha hb hnz
    have hN : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    have hlt1 : a < b := ha.trans hb
    have hlt2 : -b⁻¹ < -a⁻¹ := by
      have h1 : -b⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hb)
      have h2 : 0 < -a⁻¹ := neg_pos.mpr (inv_neg_iff.mpr ha)
      linarith
    have hq := hquad b a z hb.ne' ha.ne
    have hq' : ((hypInv z).re - (-b⁻¹)) * ((hypInv z).re - (-a⁻¹)) + (hypInv z).im ^ 2 =
        ((z.re - a) * (z.re - b) + z.im ^ 2) / ((z.re ^ 2 + z.im ^ 2) * b * a) := by
      rw [hq]; ring
    have hden : (z.re ^ 2 + z.im ^ 2) * b * a < 0 := mul_neg_of_pos_of_neg (mul_pos hN hb) ha
    simp only [inSemicircle, hlt1, hlt2, true_and, hq']
    constructor
    · intro hlt hneg
      have hpos : 0 < ((z.re - a) * (z.re - b) + z.im ^ 2) / ((z.re ^ 2 + z.im ^ 2) * b * a) :=
        div_pos_of_neg_of_neg hneg hden
      linarith
    · intro hnlt
      have hpos : 0 < (z.re - a) * (z.re - b) + z.im ^ 2 :=
        lt_of_le_of_ne (not_lt.mp hnlt) hnz.symm
      exact div_neg_of_pos_of_neg hpos hden
  let Ppos : Set (ℝ × ℝ) := {w : ℝ × ℝ | 0 < w.1 * w.2}
  let Pneg : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 * w.2 < 0}
  have hmPpos : MeasurableSet Ppos := measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  have hmPneg : MeasurableSet Pneg := measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
  let E₁p := E₁ ∩ Ppos
  let E₁n := E₁ ∩ Pneg
  let E₂p := E₂ ∩ Ppos
  let E₂n := E₂ ∩ Pneg
  have hdisj₁ : Disjoint E₁p E₁n := by
    rw [Set.disjoint_left]; intro w h1 h2
    have hp : 0 < w.1 * w.2 := h1.2
    have hn : w.1 * w.2 < 0 := h2.2
    linarith
  have hdisj₂ : Disjoint E₂p E₂n := by
    rw [Set.disjoint_left]; intro w h1 h2
    have hp : 0 < w.1 * w.2 := h1.2
    have hn : w.1 * w.2 < 0 := h2.2
    linarith
  have hunion₁ : E₁ = E₁p ∪ E₁n := by
    ext ⟨a, b⟩
    simp only [E₁p, E₁n, Set.mem_union, Set.mem_inter_iff, Ppos, Pneg, Set.mem_ofPred_eq]
    constructor
    · intro h
      have ha0 : a ≠ 0 := fun ha => h.2 (Or.inl (Or.inl (Or.inl ha)))
      have hb0 : b ≠ 0 := fun hb => h.2 (Or.inl (Or.inl (Or.inr hb)))
      rcases lt_or_gt_of_ne (mul_ne_zero ha0 hb0) with hn | hp
      · exact Or.inr ⟨h, hn⟩
      · exact Or.inl ⟨h, hp⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hunion₂ : E₂ = E₂p ∪ E₂n := by
    ext ⟨a, b⟩
    simp only [E₂p, E₂n, Set.mem_union, Set.mem_inter_iff, Ppos, Pneg, Set.mem_ofPred_eq]
    constructor
    · intro h
      have ha0 : a ≠ 0 := fun ha => h.2 (Or.inl (Or.inl (Or.inl ha)))
      have hb0 : b ≠ 0 := fun hb => h.2 (Or.inl (Or.inl (Or.inr hb)))
      rcases lt_or_gt_of_ne (mul_ne_zero ha0 hb0) with hn | hp
      · exact Or.inr ⟨h, hn⟩
      · exact Or.inl ⟨h, hp⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hBz_inv : ∀ (a b : ℝ) (z : UpperHalfPlane), a ≠ 0 → b ≠ 0 →
      (((hypInv z).re - (-a⁻¹)) * ((hypInv z).re - (-b⁻¹)) + (hypInv z).im ^ 2 = 0 ↔
        (z.re - a) * (z.re - b) + z.im ^ 2 = 0) := by
    intro a b z ha hb
    have hN : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    have hden : (z.re ^ 2 + z.im ^ 2) * a * b ≠ 0 := mul_ne_zero (mul_ne_zero hN.ne' ha) hb
    rw [hquad a b z ha hb, div_eq_zero_iff]
    simp [hden]
  have hiff_p : ∀ a b : ℝ, (-a⁻¹, -b⁻¹) ∈ E₂p ↔ (a, b) ∈ E₁p := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [E₂p, E₂, N₂, Z0, E₁p, E₁, N₁, Ppos]
    · by_cases hb : b = 0
      · subst hb; simp [E₂p, E₂, N₂, Z0, E₁p, E₁, N₁, Ppos]
      · have han : -a⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
        have hbn : -b⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb)
        have hmul_pos : 0 < (-a⁻¹) * (-b⁻¹) ↔ 0 < a * b := by
          have : (-a⁻¹) * (-b⁻¹) = (a * b)⁻¹ := by ring
          rw [this, inv_pos]
        by_cases hmul : 0 < a * b
        · have hmul' : 0 < (-a⁻¹) * (-b⁻¹) := hmul_pos.mpr hmul
          have hNiff : (-a⁻¹, -b⁻¹) ∈ N₂ ↔ (a, b) ∈ N₁ := by
            simp only [N₁, N₂, Z0, Bz, Set.mem_union, Set.mem_ofPred_eq, ha, hb, han, hbn, or_self,
              false_or]
            rw [hBz_inv a b z₁ ha hb, hBz_inv a b z₂ ha hb]
          have hside₁ : hypSide (-a⁻¹, -b⁻¹) (hypInv z₁) = hypSide (a, b) z₁ :=
            Bool.eq_iff_iff.mpr (by simpa only [hypSide_eq_true] using hin_same a b z₁ ha hb hmul)
          have hside₂ : hypSide (-a⁻¹, -b⁻¹) (hypInv z₂) = hypSide (a, b) z₂ :=
            Bool.eq_iff_iff.mpr (by simpa only [hypSide_eq_true] using hin_same a b z₂ ha hb hmul)
          have hSiff : (-a⁻¹, -b⁻¹) ∈ S₂ ↔ (a, b) ∈ S₁ := by
            dsimp only [S₁, S₂]
            rw [mem_sepWalls_pair_iff, mem_sepWalls_pair_iff, hside₁, hside₂]
          simp only [E₂p, E₁p, E₂, E₁, Set.mem_inter_iff, Set.mem_sdiff, hSiff, hNiff, Ppos,
            Set.mem_ofPred_eq, hmul, hmul']
        · have hmul' : ¬ 0 < (-a⁻¹) * (-b⁻¹) := fun h => hmul (hmul_pos.mp h)
          exact ⟨fun h => absurd h.2 hmul', fun h => absurd h.2 hmul⟩
  have hiff_n : ∀ a b : ℝ, (-b⁻¹, -a⁻¹) ∈ E₂n ↔ (a, b) ∈ E₁n := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [E₂n, E₂, N₂, Z0, E₁n, E₁, N₁, Pneg]
    · by_cases hb : b = 0
      · subst hb; simp [E₂n, E₂, N₂, Z0, E₁n, E₁, N₁, Pneg]
      · have han : -a⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
        have hbn : -b⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb)
        have hmul_neg : (-b⁻¹) * (-a⁻¹) < 0 ↔ a * b < 0 := by
          have : (-b⁻¹) * (-a⁻¹) = (a * b)⁻¹ := by ring
          rw [this, inv_lt_zero]
        by_cases hmul : a * b < 0
        · have hmul' : (-b⁻¹) * (-a⁻¹) < 0 := hmul_neg.mpr hmul
          have hNiff : (-b⁻¹, -a⁻¹) ∈ N₂ ↔ (a, b) ∈ N₁ := by
            simp only [N₁, N₂, Z0, Bz, Set.mem_union, Set.mem_ofPred_eq, ha, hb, han, hbn, or_self,
              false_or]
            have hb1 : (((hypInv z₁).re - (-b⁻¹)) * ((hypInv z₁).re - (-a⁻¹)) + (hypInv z₁).im ^ 2 = 0) ↔
                (z₁.re - a) * (z₁.re - b) + z₁.im ^ 2 = 0 := by
              rw [hBz_inv b a z₁ hb ha]; ring_nf
            have hb2 : (((hypInv z₂).re - (-b⁻¹)) * ((hypInv z₂).re - (-a⁻¹)) + (hypInv z₂).im ^ 2 = 0) ↔
                (z₂.re - a) * (z₂.re - b) + z₂.im ^ 2 = 0 := by
              rw [hBz_inv b a z₂ hb ha]; ring_nf
            rw [hb1, hb2]
          by_cases hN1 : (a, b) ∈ N₁
          · have hN2 : (-b⁻¹, -a⁻¹) ∈ N₂ := hNiff.mpr hN1
            exact ⟨fun h => absurd hN2 h.1.2, fun h => absurd hN1 h.1.2⟩
          · have hN2 : (-b⁻¹, -a⁻¹) ∉ N₂ := fun h => hN1 (hNiff.mp h)
            have hnz1 : (z₁.re - a) * (z₁.re - b) + z₁.im ^ 2 ≠ 0 := fun h =>
              hN1 (Or.inl (Or.inr h))
            have hnz2 : (z₂.re - a) * (z₂.re - b) + z₂.im ^ 2 ≠ 0 := fun h =>
              hN1 (Or.inr h)
            have hord : (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a) := by
              rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
              · exact absurd (mul_pos_of_neg_of_neg ha' hb') (not_lt.mpr hmul.le)
              · exact Or.inl ⟨ha', hb'⟩
              · exact Or.inr ⟨hb', ha'⟩
              · exact absurd (mul_pos ha' hb') (not_lt.mpr hmul.le)
            rcases hord with ⟨ha_neg, hb_pos⟩ | ⟨hb_neg, ha_pos⟩
            · have hin1 := hin_opp a b z₁ ha_neg hb_pos hnz1
              have hin2 := hin_opp a b z₂ ha_neg hb_pos hnz2
              have hside1 : hypSide (-b⁻¹, -a⁻¹) (hypInv z₁) = !(hypSide (a, b) z₁) := by
                cases h1 : hypSide (a, b) z₁ <;> simp_all [hypSide_eq_true, hypSide_eq_false]
              have hside2 : hypSide (-b⁻¹, -a⁻¹) (hypInv z₂) = !(hypSide (a, b) z₂) := by
                cases h2 : hypSide (a, b) z₂ <;> simp_all [hypSide_eq_true, hypSide_eq_false]
              have hSiff : (-b⁻¹, -a⁻¹) ∈ S₂ ↔ (a, b) ∈ S₁ := by
                dsimp only [S₁, S₂]
                rw [mem_sepWalls_pair_iff, mem_sepWalls_pair_iff, hside1, hside2]
                cases hypSide (a, b) z₁ <;> cases hypSide (a, b) z₂ <;> simp
              exact ⟨fun h => ⟨⟨hSiff.mp h.1.1, hN1⟩, hmul⟩,
                fun h => ⟨⟨hSiff.mpr h.1.1, hN2⟩, hmul'⟩⟩
            · have hs1 : hypSide (a, b) z₁ = false := by
                rw [hypSide_eq_false]; intro h; linarith [h.1, ha_pos, hb_neg]
              have hs2 : hypSide (a, b) z₂ = false := by
                rw [hypSide_eq_false]; intro h; linarith [h.1, ha_pos, hb_neg]
              have hs1' : hypSide (-b⁻¹, -a⁻¹) (hypInv z₁) = false := by
                rw [hypSide_eq_false]; intro h
                have h1 : 0 < -b⁻¹ := neg_pos.mpr (inv_neg_iff.mpr hb_neg)
                have h2 : -a⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr ha_pos)
                linarith [h.1]
              have hs2' : hypSide (-b⁻¹, -a⁻¹) (hypInv z₂) = false := by
                rw [hypSide_eq_false]; intro h
                have h1 : 0 < -b⁻¹ := neg_pos.mpr (inv_neg_iff.mpr hb_neg)
                have h2 : -a⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr ha_pos)
                linarith [h.1]
              have hS₁n : (a, b) ∉ S₁ := by dsimp [S₁]; rw [mem_sepWalls_pair_iff, hs1, hs2]; simp
              have hS₂n : (-b⁻¹, -a⁻¹) ∉ S₂ := by dsimp [S₂]; rw [mem_sepWalls_pair_iff, hs1', hs2']; simp
              exact ⟨fun h => absurd h.1.1 hS₂n, fun h => absurd h.1.1 hS₁n⟩
        · have hmul' : ¬ (-b⁻¹) * (-a⁻¹) < 0 := fun h => hmul (hmul_neg.mp h)
          exact ⟨fun h => absurd h.2 hmul', fun h => absurd h.2 hmul⟩
  have hdens_inv : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → 0 < a * b →
      ENNReal.ofReal ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) * hypDensity (-a⁻¹, -b⁻¹) = hypDensity (a, b) := by
    intro a b ha hb hmul
    have hmul_sq : (0 : ℝ) < (a ^ 2)⁻¹ * (b ^ 2)⁻¹ := by positivity
    unfold hypDensity
    have hord : -a⁻¹ < -b⁻¹ ↔ a < b := by
      have heq : (-b⁻¹) - (-a⁻¹) = (b - a) / (a * b) := by field_simp [ha, hb]; ring
      constructor <;> intro h
      · have : 0 < (b - a) / (a * b) := by linarith [heq]
        have : 0 < b - a := by
          by_contra hle
          exact absurd ((div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hmul.le)) (not_le.mpr this)
        linarith
      · have : 0 < (b - a) / (a * b) := div_pos (by linarith) hmul
        linarith [heq]
    by_cases hab : a < b
    · have hab' : -a⁻¹ < -b⁻¹ := hord.mpr hab
      have hsub2 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      have hsub_inv : (-b⁻¹) - (-a⁻¹) = (b - a) / (a * b) := by field_simp [ha, hb]; ring
      simp only [hab, hab', ↓reduceIte]
      rw [← ENNReal.ofReal_mul hmul_sq.le]
      congr 1
      rw [hsub_inv, div_pow, mul_pow]
      field_simp [ha, hb, hsub2]
    · have hab' : ¬ (-a⁻¹ < -b⁻¹) := fun h => hab (hord.mp h)
      simp [hab, hab']
  have hmu_p : hypMu E₂p = hypMu E₁p := by
    have hm2 : MeasurableSet E₂p := hmE₂.inter hmPpos
    have hm1 : MeasurableSet E₁p := hmE₁.inter hmPpos
    rw [hypMu, withDensity_apply hypDensity hm2, ← lintegral_indicator hm2,
      lintegral_prod _ (measurable_hypDensity.indicator hm2).aemeasurable]
    rw [lintegral_neg_inv_mul]
    conv_lhs =>
      arg 2; ext a
      rw [lintegral_neg_inv_mul]
    have hpt : ∀ a : ℝ,
        ENNReal.ofReal ((a ^ 2)⁻¹) *
          ∫⁻ b, ENNReal.ofReal ((b ^ 2)⁻¹) * E₂p.indicator hypDensity (-a⁻¹, -b⁻¹) =
        ∫⁻ b, E₁p.indicator hypDensity (a, b) := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp [E₁p, E₁, N₁, Z0]
      · rw [← lintegral_const_mul _ (by
          refine (ENNReal.continuous_ofReal.measurable.comp
            ((measurable_id (α := ℝ)).pow_const 2).inv).mul ?_
          have hcomp : Measurable fun b : ℝ => (-a⁻¹, -b⁻¹) :=
            measurable_const.prodMk (measurable_id (α := ℝ)).inv.neg
          exact (measurable_hypDensity.indicator hm2).comp hcomp)]
        refine lintegral_congr fun b => ?_
        by_cases hb : b = 0
        · subst hb; simp [E₁p, E₁, N₁, Z0]
        · by_cases hmem : (a, b) ∈ E₁p
          · have hmem2 : (-a⁻¹, -b⁻¹) ∈ E₂p := (hiff_p a b).mpr hmem
            rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem,
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            exact hdens_inv a b ha hb hmem.2
          · have hmem2 : (-a⁻¹, -b⁻¹) ∉ E₂p := fun hc => hmem ((hiff_p a b).mp hc)
            simp [hmem, hmem2]
    simp_rw [hpt]
    rw [← lintegral_prod _ (measurable_hypDensity.indicator hm1).aemeasurable,
      lintegral_indicator hm1, ← withDensity_apply hypDensity hm1, ← hypMu]
  have hmu_n : hypMu E₂n = hypMu E₁n := by
    have hm2 : MeasurableSet E₂n := hmE₂.inter hmPneg
    have hm1 : MeasurableSet E₁n := hmE₁.inter hmPneg
    rw [hypMu, withDensity_apply hypDensity hm2, ← lintegral_indicator hm2,
      lintegral_prod_symm _ (measurable_hypDensity.indicator hm2).aemeasurable]
    rw [lintegral_neg_inv_mul]
    conv_lhs =>
      arg 2; ext a
      rw [lintegral_neg_inv_mul]
    have hpt : ∀ a : ℝ,
        ENNReal.ofReal ((a ^ 2)⁻¹) *
          ∫⁻ b, ENNReal.ofReal ((b ^ 2)⁻¹) * E₂n.indicator hypDensity (-b⁻¹, -a⁻¹) =
        ∫⁻ b, E₁n.indicator hypDensity (a, b) := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp [E₁n, E₁, N₁, Z0]
      · rw [← lintegral_const_mul _ (by
          refine (ENNReal.continuous_ofReal.measurable.comp
            ((measurable_id (α := ℝ)).pow_const 2).inv).mul ?_
          have hcomp : Measurable fun b : ℝ => (-b⁻¹, -a⁻¹) :=
            (measurable_id (α := ℝ)).inv.neg.prodMk measurable_const
          exact (measurable_hypDensity.indicator hm2).comp hcomp)]
        refine lintegral_congr fun b => ?_
        by_cases hb : b = 0
        · subst hb; simp [E₁n, E₁, N₁, Z0]
        · by_cases hmem : (a, b) ∈ E₁n
          · have hmem2 : (-b⁻¹, -a⁻¹) ∈ E₂n := (hiff_n a b).mpr hmem
            rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem,
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have hmul_sq : (0 : ℝ) < (a ^ 2)⁻¹ * (b ^ 2)⁻¹ := by positivity
            have hsep : hypSide (a, b) z₁ ≠ hypSide (a, b) z₂ :=
              (mem_sepWalls_pair_iff z₁ z₂ (a, b)).mp hmem.1.1
            have hab_lt : a < b := by
              by_cases h1 : hypSide (a, b) z₁ = true
              · exact ((hypSide_eq_true (a, b) z₁).mp h1).1
              · have h2 : hypSide (a, b) z₂ = true := by
                  cases h1c : hypSide (a, b) z₁ <;> cases h2c : hypSide (a, b) z₂ <;> simp_all
                exact ((hypSide_eq_true (a, b) z₂).mp h2).1
            rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
              rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
            · exact absurd (mul_pos_of_neg_of_neg ha_neg hb_neg) (not_lt.mpr hmem.2.le)
            · have hba' : -b⁻¹ < -a⁻¹ := by
                have h1 : -b⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hb_pos)
                have h2 : 0 < -a⁻¹ := neg_pos.mpr (inv_neg_iff.mpr ha_neg)
                linarith
              have hsub2 : b - a ≠ 0 := sub_ne_zero.mpr hab_lt.ne'
              have hsub_inv : (-a⁻¹) - (-b⁻¹) = (a - b) / (a * b) := by
                field_simp [ha, hb]; ring
              simp only [hypDensity, hba', hab_lt, ↓reduceIte]
              rw [← ENNReal.ofReal_mul hmul_sq.le]
              congr 1
              rw [hsub_inv, div_pow, mul_pow, show (a - b) ^ 2 = (b - a) ^ 2 by ring]
              field_simp [ha, hb, hsub2]
            · linarith
            · exact absurd (mul_pos ha_pos hb_pos) (not_lt.mpr hmem.2.le)
          · have hmem2 : (-b⁻¹, -a⁻¹) ∉ E₂n := fun hc => hmem ((hiff_n a b).mp hc)
            simp [hmem, hmem2]
    simp_rw [hpt]
    rw [← lintegral_prod _ (measurable_hypDensity.indicator hm1).aemeasurable,
      lintegral_indicator hm1, ← withDensity_apply hypDensity hm1, ← hypMu]
  have hmu_eq : hypMu S₂ = hypMu S₁ := by
    rw [← hmuE₂, ← hmuE₁, hunion₂, hunion₁,
      measure_union hdisj₂ (hmE₂.inter hmPneg),
      measure_union hdisj₁ (hmE₁.inter hmPneg),
      hmu_p, hmu_n]
  unfold croftonDist croftonWidth
  change (1 / 2 : ℝ) * (hypMu S₂).toReal = (1 / 2 : ℝ) * (hypMu S₁).toReal
  rw [hmu_eq]

/-- **General Hyperbolic Crofton Distance Calibration:**
For ANY two points `z₁, z₂ : UpperHalfPlane`, the Crofton distance induced by `hypMu`
equals the exact hyperbolic Riemannian distance `dist z₁ z₂`. -/
theorem hyp_croftonDist_eq_dist (z₁ z₂ : UpperHalfPlane) :
    croftonDist z₁ z₂ = dist z₁ z₂ := by
  by_cases hre : z₁.re = z₂.re
  · rcases le_total z₁.im z₂.im with him | him
    · exact (hyp_croftonDist_vertical z₁ z₂ hre him).1
    · rw [croftonDist_symm, dist_comm]
      exact (hyp_croftonDist_vertical z₂ z₁ hre.symm him).1
  · let c : ℝ := (z₂.re ^ 2 + z₂.im ^ 2 - (z₁.re ^ 2 + z₁.im ^ 2)) / (2 * (z₂.re - z₁.re))
    let R : ℝ := Real.sqrt ((z₁.re - c) ^ 2 + z₁.im ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z₁.im_pos))
    have hRsq : R ^ 2 = (z₁.re - c) ^ 2 + z₁.im ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hdiff : z₂.re - z₁.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hre)
    have hrad₂ : (z₂.re - c) ^ 2 + z₂.im ^ 2 = R ^ 2 := by
      rw [hRsq]
      dsimp [c]
      field_simp [hdiff]
      ring
    let t : ℝ := R - c
    let w₁ := hypShift t z₁
    let w₂ := hypShift t z₂
    have hw₁_sq : w₁.re ^ 2 + w₁.im ^ 2 = 2 * R * w₁.re := by
      simp only [w₁, hypShift_re, hypShift_im]
      nlinarith [hRsq]
    have hw₂_sq : w₂.re ^ 2 + w₂.im ^ 2 = 2 * R * w₂.re := by
      simp only [w₂, hypShift_re, hypShift_im]
      nlinarith [hrad₂]
    have hw₁_pos : 0 < w₁.re := by
      have hpos : 0 < w₁.re ^ 2 + w₁.im ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos w₁.im_pos)
      nlinarith [hR, hw₁_sq]
    have hw₂_pos : 0 < w₂.re := by
      have hpos : 0 < w₂.re ^ 2 + w₂.im ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos w₂.im_pos)
      nlinarith [hR, hw₂_sq]
    have hinv_re : (hypInv w₁).re = (hypInv w₂).re := by
      rw [hypInv_re, hypInv_re, hw₁_sq, hw₂_sq]
      field_simp [hR.ne', hw₁_pos.ne', hw₂_pos.ne']
    have hvert : croftonDist (hypInv w₁) (hypInv w₂) = dist (hypInv w₁) (hypInv w₂) := by
      rcases le_total (hypInv w₁).im (hypInv w₂).im with him | him
      · exact (hyp_croftonDist_vertical (hypInv w₁) (hypInv w₂) hinv_re him).1
      · rw [croftonDist_symm, dist_comm]
        exact (hyp_croftonDist_vertical (hypInv w₂) (hypInv w₁) hinv_re.symm him).1
    rw [← hyp_croftonDist_shift t z₁ z₂, ← hyp_croftonDist_inv w₁ w₂, hvert,
      dist_hypInv, dist_hypShift]

/-!
## 6. Full `PSL(2, ℝ)` Isometry Invariance of `croftonWidth`
-/

/-- Horizontal shift invariance of `croftonWidth` for arbitrary finite configurations `I ⊆ ℍ`. -/
theorem hyp_croftonWidth_shift (t : ℝ) (I : Finset UpperHalfPlane) :
    croftonWidth (I.image (hypShift t)) = croftonWidth I := by
  let S₁ : Set (ℝ × ℝ) := separatingWalls I
  let S₂ : Set (ℝ × ℝ) := separatingWalls (I.image (hypShift t))
  have hmS₁ : MeasurableSet S₁ := measurableSet_hyp_separatingWalls _
  have hmS₂ : MeasurableSet S₂ := measurableSet_hyp_separatingWalls _
  have hside : ∀ (a b : ℝ) (z : UpperHalfPlane),
      hypSide (a + t, b + t) (hypShift t z) = hypSide (a, b) z := by
    intro a b z
    apply Bool.eq_iff_iff.mpr
    simp only [hypSide_eq_true, inSemicircle, hypShift_re, hypShift_im, add_lt_add_iff_right]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hmem : ∀ a b : ℝ, (a + t, b + t) ∈ S₂ ↔ (a, b) ∈ S₁ := by
    intro a b
    dsimp only [S₁, S₂, separatingWalls]
    simp only [hyp_side_eq, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, ⟨x, hx, rfl⟩, hxf⟩, ⟨_, ⟨y, hy, rfl⟩, hyt⟩⟩
      rw [hside] at hxf hyt
      exact ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
    · rintro ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
      refine ⟨⟨hypShift t x, ⟨x, hx, rfl⟩, ?_⟩, ⟨hypShift t y, ⟨y, hy, rfl⟩, ?_⟩⟩
      · rwa [hside]
      · rwa [hside]
  have hdens : ∀ a b : ℝ, hypDensity (a + t, b + t) = hypDensity (a, b) := by
    intro a b
    unfold hypDensity
    by_cases hab : a < b
    · have hab' : a + t < b + t := by linarith
      simp [hab, hab', show (b + t) - (a + t) = b - a by ring]
    · have hab' : ¬ (a + t < b + t) := by linarith
      simp [hab, hab']
  have hind : ∀ a b : ℝ, S₂.indicator hypDensity (a + t, b + t) = S₁.indicator hypDensity (a, b) := by
    intro a b
    by_cases h : (a, b) ∈ S₁
    · have h2 : (a + t, b + t) ∈ S₂ := (hmem a b).mpr h
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h, hdens]
    · have h2 : (a + t, b + t) ∉ S₂ := fun hc => h ((hmem a b).mp hc)
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h]
  have hmu : hypMu S₂ = hypMu S₁ := by
    dsimp only [hypMu]
    rw [withDensity_apply hypDensity hmS₂, ← lintegral_indicator hmS₂,
      lintegral_prod _ (measurable_hypDensity.indicator hmS₂).aemeasurable]
    rw [← lintegral_add_right_eq_self _ t]
    conv_lhs =>
      arg 2; ext a
      rw [← lintegral_add_right_eq_self (fun b => S₂.indicator hypDensity (a + t, b)) t]
    simp_rw [hind]
    rw [← lintegral_prod _ (measurable_hypDensity.indicator hmS₁).aemeasurable,
      lintegral_indicator hmS₁, ← withDensity_apply hypDensity hmS₁]
  unfold croftonWidth
  change (1 / 2 : ℝ) * (hypMu S₂).toReal = (1 / 2 : ℝ) * (hypMu S₁).toReal
  rw [hmu]

private lemma lintegral_scale_mul {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, g x = ∫⁻ x : ℝ, ENNReal.ofReal a * g (a * x) := by
  let f : ℝ → ℝ := fun x => a * x
  have hf' : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt f a Set.univ x := fun x _ => by
    have hd : HasDerivAt f a x := by
      simpa [f] using (hasDerivAt_id x).const_mul a
    exact hd.hasDerivWithinAt
  have hf_inj : Set.InjOn f Set.univ := fun x _ y _ hxy =>
    mul_left_cancel₀ ha.ne' hxy
  have hf_img : f '' Set.univ = Set.univ := by
    ext y
    simp only [Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨a⁻¹ * y, by dsimp [f]; field_simp [ha.ne']⟩
  have hmap : ∫⁻ x in Set.univ, g x = ∫⁻ x in Set.univ, ENNReal.ofReal a * g (a * x) := by
    conv_lhs => rw [← hf_img]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hf' hf_inj g]
    refine setLIntegral_congr_fun MeasurableSet.univ (fun x _ => ?_)
    rw [abs_of_pos ha]
  simpa using hmap

/-- Positive dilation invariance of `croftonWidth` for arbitrary finite configurations `I ⊆ ℍ`. -/
theorem hyp_croftonWidth_scale (a : ℝ) (ha : 0 < a) (I : Finset UpperHalfPlane) :
    croftonWidth (I.image (hypScale a ha)) = croftonWidth I := by
  let S₁ : Set (ℝ × ℝ) := separatingWalls I
  let S₂ : Set (ℝ × ℝ) := separatingWalls (I.image (hypScale a ha))
  have hmS₁ : MeasurableSet S₁ := measurableSet_hyp_separatingWalls _
  have hmS₂ : MeasurableSet S₂ := measurableSet_hyp_separatingWalls _
  have hside : ∀ (u v : ℝ) (z : UpperHalfPlane),
      hypSide (a * u, a * v) (hypScale a ha z) = hypSide (u, v) z := by
    intro u v z
    apply Bool.eq_iff_iff.mpr
    simp only [hypSide_eq_true, inSemicircle, hypScale_re, hypScale_im]
    have hlt : a * u < a * v ↔ u < v :=
      ⟨fun h => lt_of_mul_lt_mul_left h ha.le, fun h => mul_lt_mul_of_pos_left h ha⟩
    have hquad : (a * z.re - a * u) * (a * z.re - a * v) + (a * z.im) ^ 2 =
        a ^ 2 * ((z.re - u) * (z.re - v) + z.im ^ 2) := by ring
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    rw [hlt, hquad]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hge
      push Not at hge
      linarith [mul_nonneg ha2.le hge]
    · rintro ⟨h1, h2⟩
      exact ⟨h1, mul_neg_of_pos_of_neg ha2 h2⟩
  have hmem : ∀ u v : ℝ, (a * u, a * v) ∈ S₂ ↔ (u, v) ∈ S₁ := by
    intro u v
    dsimp only [S₁, S₂, separatingWalls]
    simp only [hyp_side_eq, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, ⟨x, hx, rfl⟩, hxf⟩, ⟨_, ⟨y, hy, rfl⟩, hyt⟩⟩
      rw [hside] at hxf hyt
      exact ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
    · rintro ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
      refine ⟨⟨hypScale a ha x, ⟨x, hx, rfl⟩, ?_⟩, ⟨hypScale a ha y, ⟨y, hy, rfl⟩, ?_⟩⟩
      · rwa [hside]
      · rwa [hside]
  have hdens : ∀ u v : ℝ,
      ENNReal.ofReal (a * a) * hypDensity (a * u, a * v) = hypDensity (u, v) := by
    intro u v
    unfold hypDensity
    by_cases huv : u < v
    · have huv' : a * u < a * v := mul_lt_mul_of_pos_left huv ha
      have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
      simp only [huv, huv', ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [ha.ne', hvu]
    · have huv' : ¬ (a * u < a * v) := fun h => huv (lt_of_mul_lt_mul_left h ha.le)
      simp [huv, huv']
  have hmu : hypMu S₂ = hypMu S₁ := by
    dsimp only [hypMu]
    rw [withDensity_apply hypDensity hmS₂, ← lintegral_indicator hmS₂,
      lintegral_prod _ (measurable_hypDensity.indicator hmS₂).aemeasurable]
    rw [lintegral_scale_mul ha]
    conv_lhs =>
      arg 2; ext u
      rw [lintegral_scale_mul ha]
    have hpt : ∀ u : ℝ,
        ENNReal.ofReal a * ∫⁻ v : ℝ, ENNReal.ofReal a * S₂.indicator hypDensity (a * u, a * v) =
          ∫⁻ v : ℝ, S₁.indicator hypDensity (u, v) := by
      intro u
      rw [← lintegral_const_mul _ (by
        refine ENNReal.measurable_ofReal.comp measurable_const |>.mul ?_
        have hcomp : Measurable fun v : ℝ => (a * u, a * v) :=
          measurable_const.prodMk (measurable_const.mul measurable_id)
        exact (measurable_hypDensity.indicator hmS₂).comp hcomp)]
      refine lintegral_congr fun v => ?_
      by_cases hmem_uv : (u, v) ∈ S₁
      · have hmem2 : (a * u, a * v) ∈ S₂ := (hmem u v).mpr hmem_uv
        rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem_uv,
          ← mul_assoc, ← ENNReal.ofReal_mul ha.le]
        exact hdens u v
      · have hmem2 : (a * u, a * v) ∉ S₂ := fun hc => hmem_uv ((hmem u v).mp hc)
        simp [hmem_uv, hmem2]
    simp_rw [hpt]
    rw [← lintegral_prod _ (measurable_hypDensity.indicator hmS₁).aemeasurable,
      lintegral_indicator hmS₁, ← withDensity_apply hypDensity hmS₁]
  unfold croftonWidth
  change (1 / 2 : ℝ) * (hypMu S₂).toReal = (1 / 2 : ℝ) * (hypMu S₁).toReal
  rw [hmu]

/-- Inversion `z ↦ -z⁻¹` invariance of `croftonWidth` for arbitrary finite configurations `I ⊆ ℍ`. -/
theorem hyp_croftonWidth_inv (I : Finset UpperHalfPlane) :
    croftonWidth (I.image hypInv) = croftonWidth I := by
  let S₁ : Set (ℝ × ℝ) := separatingWalls I
  let S₂ : Set (ℝ × ℝ) := separatingWalls (I.image hypInv)
  let Z0 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 = 0 ∨ w.2 = 0}
  let Bz : UpperHalfPlane → Set (ℝ × ℝ) := fun z =>
    {w : ℝ × ℝ | (z.re - w.1) * (z.re - w.2) + z.im ^ 2 = 0}
  let N₁ := Z0 ∪ ⋃ z ∈ I, Bz z
  let N₂ := Z0 ∪ ⋃ z ∈ I, Bz (hypInv z)
  have hmZ0 : MeasurableSet Z0 := (measurable_fst (measurableSet_singleton 0)).union
    (measurable_snd (measurableSet_singleton 0))
  have hmBz : ∀ z, MeasurableSet (Bz z) := fun z =>
    measurableSet_eq_fun (((continuous_const.sub continuous_fst).mul
      (continuous_const.sub continuous_snd)).add continuous_const).measurable measurable_const
  have hmN₁ : MeasurableSet N₁ := hmZ0.union (Finset.measurableSet_biUnion I (fun z _ => hmBz z))
  have hmN₂ : MeasurableSet N₂ := hmZ0.union (Finset.measurableSet_biUnion I (fun z _ => hmBz (hypInv z)))
  have hmuN₁ : hypMu N₁ = 0 := by
    refine le_antisymm ?_ bot_le
    calc hypMu N₁
        ≤ hypMu Z0 + hypMu (⋃ z ∈ I, Bz z) := measure_union_le _ _
      _ ≤ 0 + ∑ z ∈ I, hypMu (Bz z) := add_le_add hypMu_zero_axes.le (measure_biUnion_finset_le I Bz)
      _ = 0 := by
          rw [zero_add]
          exact Finset.sum_eq_zero fun z _ => hypMu_boundary_eq_zero z
  have hmuN₂ : hypMu N₂ = 0 := by
    refine le_antisymm ?_ bot_le
    calc hypMu N₂
        ≤ hypMu Z0 + hypMu (⋃ z ∈ I, Bz (hypInv z)) := measure_union_le _ _
      _ ≤ 0 + ∑ z ∈ I, hypMu (Bz (hypInv z)) :=
          add_le_add hypMu_zero_axes.le (measure_biUnion_finset_le I (fun z => Bz (hypInv z)))
      _ = 0 := by
          rw [zero_add]
          exact Finset.sum_eq_zero fun z _ => hypMu_boundary_eq_zero (hypInv z)
  have hmS₁ : MeasurableSet S₁ := measurableSet_hyp_separatingWalls _
  have hmS₂ : MeasurableSet S₂ := measurableSet_hyp_separatingWalls _
  let E₁ := S₁ \ N₁
  let E₂ := S₂ \ N₂
  have hmE₁ : MeasurableSet E₁ := hmS₁.diff hmN₁
  have hmE₂ : MeasurableSet E₂ := hmS₂.diff hmN₂
  have hmuE₁ : hypMu E₁ = hypMu S₁ := measure_sdiff_null hmuN₁
  have hmuE₂ : hypMu E₂ = hypMu S₂ := measure_sdiff_null hmuN₂
  have hquad : ∀ (a b : ℝ) (z : UpperHalfPlane), a ≠ 0 → b ≠ 0 →
      ((hypInv z).re - (-a⁻¹)) * ((hypInv z).re - (-b⁻¹)) + (hypInv z).im ^ 2 =
        ((z.re - a) * (z.re - b) + z.im ^ 2) / ((z.re ^ 2 + z.im ^ 2) * a * b) := by
    intro a b z ha hb
    have hN : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    rw [hypInv_re, hypInv_im]
    field_simp [ha, hb, hN.ne']
    ring
  have hin_same : ∀ (a b : ℝ) (z : UpperHalfPlane), a ≠ 0 → b ≠ 0 → 0 < a * b →
      (inSemicircle (-a⁻¹, -b⁻¹) (hypInv z) ↔ inSemicircle (a, b) z) := by
    intro a b z ha hb hab_pos
    have hN : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    have hord : -a⁻¹ < -b⁻¹ ↔ a < b := by
      have heq : (-b⁻¹) - (-a⁻¹) = (b - a) / (a * b) := by field_simp [ha, hb]; ring
      constructor <;> intro h
      · have hpos : 0 < (b - a) / (a * b) := by linarith [heq]
        have : 0 < b - a := by
          by_contra hle
          exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hab_pos.le) (not_le.mpr hpos)
        linarith
      · have hpos : 0 < (b - a) / (a * b) := div_pos (by linarith) hab_pos
        linarith [heq]
    have hq := hquad a b z ha hb
    have hden : 0 < (z.re ^ 2 + z.im ^ 2) * a * b := by
      rw [mul_assoc]; exact mul_pos hN hab_pos
    simp only [inSemicircle, hord, hq]
    constructor
    · rintro ⟨h1, hlt⟩
      refine ⟨h1, ?_⟩
      by_contra hge
      have hnonneg : 0 ≤ ((z.re - a) * (z.re - b) + z.im ^ 2) / ((z.re ^ 2 + z.im ^ 2) * a * b) :=
        div_nonneg (not_lt.mp hge) hden.le
      linarith
    · rintro ⟨h1, hlt⟩
      exact ⟨h1, div_neg_of_neg_of_pos hlt hden⟩
  have hin_opp : ∀ (a b : ℝ) (z : UpperHalfPlane), a < 0 → 0 < b →
      ((z.re - a) * (z.re - b) + z.im ^ 2 ≠ 0) →
      (inSemicircle (-b⁻¹, -a⁻¹) (hypInv z) ↔ ¬ inSemicircle (a, b) z) := by
    intro a b z ha hb hnz
    have hN : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    have hlt1 : a < b := ha.trans hb
    have hlt2 : -b⁻¹ < -a⁻¹ := by
      have h1 : -b⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hb)
      have h2 : 0 < -a⁻¹ := neg_pos.mpr (inv_neg_iff.mpr ha)
      linarith
    have hq := hquad b a z hb.ne' ha.ne
    have hq' : ((hypInv z).re - (-b⁻¹)) * ((hypInv z).re - (-a⁻¹)) + (hypInv z).im ^ 2 =
        ((z.re - a) * (z.re - b) + z.im ^ 2) / ((z.re ^ 2 + z.im ^ 2) * b * a) := by
      rw [hq]; ring
    have hden : (z.re ^ 2 + z.im ^ 2) * b * a < 0 := mul_neg_of_pos_of_neg (mul_pos hN hb) ha
    simp only [inSemicircle, hlt1, hlt2, true_and, hq']
    constructor
    · intro hlt hneg
      have hpos : 0 < ((z.re - a) * (z.re - b) + z.im ^ 2) / ((z.re ^ 2 + z.im ^ 2) * b * a) :=
        div_pos_of_neg_of_neg hneg hden
      linarith
    · intro hnlt
      have hpos : 0 < (z.re - a) * (z.re - b) + z.im ^ 2 :=
        lt_of_le_of_ne (not_lt.mp hnlt) hnz.symm
      exact div_neg_of_pos_of_neg hpos hden
  let Ppos : Set (ℝ × ℝ) := {w : ℝ × ℝ | 0 < w.1 * w.2}
  let Pneg : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 * w.2 < 0}
  have hmPpos : MeasurableSet Ppos := measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  have hmPneg : MeasurableSet Pneg := measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
  let E₁p := E₁ ∩ Ppos
  let E₁n := E₁ ∩ Pneg
  let E₂p := E₂ ∩ Ppos
  let E₂n := E₂ ∩ Pneg
  have hdisj₁ : Disjoint E₁p E₁n := by
    rw [Set.disjoint_left]; intro w h1 h2
    have hp : 0 < w.1 * w.2 := h1.2
    have hn : w.1 * w.2 < 0 := h2.2
    linarith
  have hdisj₂ : Disjoint E₂p E₂n := by
    rw [Set.disjoint_left]; intro w h1 h2
    have hp : 0 < w.1 * w.2 := h1.2
    have hn : w.1 * w.2 < 0 := h2.2
    linarith
  have hunion₁ : E₁ = E₁p ∪ E₁n := by
    ext ⟨a, b⟩
    simp only [E₁p, E₁n, Set.mem_union, Set.mem_inter_iff, Ppos, Pneg, Set.mem_ofPred_eq]
    constructor
    · intro h
      have ha0 : a ≠ 0 := fun ha => h.2 (Or.inl (Or.inl ha))
      have hb0 : b ≠ 0 := fun hb => h.2 (Or.inl (Or.inr hb))
      rcases lt_or_gt_of_ne (mul_ne_zero ha0 hb0) with hn | hp
      · exact Or.inr ⟨h, hn⟩
      · exact Or.inl ⟨h, hp⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hunion₂ : E₂ = E₂p ∪ E₂n := by
    ext ⟨a, b⟩
    simp only [E₂p, E₂n, Set.mem_union, Set.mem_inter_iff, Ppos, Pneg, Set.mem_ofPred_eq]
    constructor
    · intro h
      have ha0 : a ≠ 0 := fun ha => h.2 (Or.inl (Or.inl ha))
      have hb0 : b ≠ 0 := fun hb => h.2 (Or.inl (Or.inr hb))
      rcases lt_or_gt_of_ne (mul_ne_zero ha0 hb0) with hn | hp
      · exact Or.inr ⟨h, hn⟩
      · exact Or.inl ⟨h, hp⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hBz_inv : ∀ (a b : ℝ) (z : UpperHalfPlane), a ≠ 0 → b ≠ 0 →
      (((hypInv z).re - (-a⁻¹)) * ((hypInv z).re - (-b⁻¹)) + (hypInv z).im ^ 2 = 0 ↔
        (z.re - a) * (z.re - b) + z.im ^ 2 = 0) := by
    intro a b z ha hb
    have hN : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    have hden : (z.re ^ 2 + z.im ^ 2) * a * b ≠ 0 := mul_ne_zero (mul_ne_zero hN.ne' ha) hb
    rw [hquad a b z ha hb, div_eq_zero_iff]
    simp [hden]
  have hiff_p : ∀ a b : ℝ, (-a⁻¹, -b⁻¹) ∈ E₂p ↔ (a, b) ∈ E₁p := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [E₂p, E₂, N₂, Z0, E₁p, E₁, N₁, Ppos]
    · by_cases hb : b = 0
      · subst hb; simp [E₂p, E₂, N₂, Z0, E₁p, E₁, N₁, Ppos]
      · have han : -a⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
        have hbn : -b⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb)
        have hmul_pos : 0 < (-a⁻¹) * (-b⁻¹) ↔ 0 < a * b := by
          have : (-a⁻¹) * (-b⁻¹) = (a * b)⁻¹ := by ring
          rw [this, inv_pos]
        by_cases hmul : 0 < a * b
        · have hmul' : 0 < (-a⁻¹) * (-b⁻¹) := hmul_pos.mpr hmul
          have hNiff : (-a⁻¹, -b⁻¹) ∈ N₂ ↔ (a, b) ∈ N₁ := by
            simp only [N₁, N₂, Z0, Bz, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
              ha, hb, han, hbn, or_self, false_or, exists_prop]
            exact exists_congr fun z => and_congr_right fun _ => hBz_inv a b z ha hb
          have hside : ∀ z : UpperHalfPlane,
              hypSide (-a⁻¹, -b⁻¹) (hypInv z) = hypSide (a, b) z := fun z =>
            Bool.eq_iff_iff.mpr (by simpa only [hypSide_eq_true] using hin_same a b z ha hb hmul)
          have hSiff : (-a⁻¹, -b⁻¹) ∈ S₂ ↔ (a, b) ∈ S₁ := by
            dsimp only [S₁, S₂, separatingWalls]
            simp only [hyp_side_eq, Finset.mem_image]
            constructor
            · rintro ⟨⟨_, ⟨x, hx, rfl⟩, hxf⟩, ⟨_, ⟨y, hy, rfl⟩, hyt⟩⟩
              rw [hside] at hxf hyt
              exact ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
            · rintro ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
              refine ⟨⟨hypInv x, ⟨x, hx, rfl⟩, ?_⟩, ⟨hypInv y, ⟨y, hy, rfl⟩, ?_⟩⟩
              · rwa [hside]
              · rwa [hside]
          simp only [E₂p, E₁p, E₂, E₁, Set.mem_inter_iff, Set.mem_sdiff, hSiff, hNiff, Ppos,
            Set.mem_ofPred_eq, hmul, hmul']
        · have hmul' : ¬ 0 < (-a⁻¹) * (-b⁻¹) := fun h => hmul (hmul_pos.mp h)
          exact ⟨fun h => absurd h.2 hmul', fun h => absurd h.2 hmul⟩
  have hiff_n : ∀ a b : ℝ, (-b⁻¹, -a⁻¹) ∈ E₂n ↔ (a, b) ∈ E₁n := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [E₂n, E₂, N₂, Z0, E₁n, E₁, N₁, Pneg]
    · by_cases hb : b = 0
      · subst hb; simp [E₂n, E₂, N₂, Z0, E₁n, E₁, N₁, Pneg]
      · have han : -a⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
        have hbn : -b⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb)
        have hmul_neg : (-b⁻¹) * (-a⁻¹) < 0 ↔ a * b < 0 := by
          have : (-b⁻¹) * (-a⁻¹) = (a * b)⁻¹ := by ring
          rw [this, inv_lt_zero]
        by_cases hmul : a * b < 0
        · have hmul' : (-b⁻¹) * (-a⁻¹) < 0 := hmul_neg.mpr hmul
          have hNiff : (-b⁻¹, -a⁻¹) ∈ N₂ ↔ (a, b) ∈ N₁ := by
            simp only [N₁, N₂, Z0, Bz, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
              ha, hb, han, hbn, or_self, false_or, exists_prop]
            refine exists_congr fun z => and_congr_right fun _ => ?_
            have hb1 : (((hypInv z).re - (-b⁻¹)) * ((hypInv z).re - (-a⁻¹)) + (hypInv z).im ^ 2 = 0) ↔
                (z.re - a) * (z.re - b) + z.im ^ 2 = 0 := by
              rw [hBz_inv b a z hb ha]; ring_nf
            exact hb1
          by_cases hN1 : (a, b) ∈ N₁
          · have hN2 : (-b⁻¹, -a⁻¹) ∈ N₂ := hNiff.mpr hN1
            exact ⟨fun h => absurd hN2 h.1.2, fun h => absurd hN1 h.1.2⟩
          · have hN2 : (-b⁻¹, -a⁻¹) ∉ N₂ := fun h => hN1 (hNiff.mp h)
            have hnz : ∀ z ∈ I, (z.re - a) * (z.re - b) + z.im ^ 2 ≠ 0 := fun z hz h =>
              hN1 (Or.inr (Set.mem_biUnion hz h))
            have hord : (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a) := by
              rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
              · exact absurd (mul_pos_of_neg_of_neg ha' hb') (not_lt.mpr hmul.le)
              · exact Or.inl ⟨ha', hb'⟩
              · exact Or.inr ⟨hb', ha'⟩
              · exact absurd (mul_pos ha' hb') (not_lt.mpr hmul.le)
            rcases hord with ⟨ha_neg, hb_pos⟩ | ⟨hb_neg, ha_pos⟩
            · have hside : ∀ z ∈ I,
                  hypSide (-b⁻¹, -a⁻¹) (hypInv z) = !(hypSide (a, b) z) := fun z hz => by
                have hin := hin_opp a b z ha_neg hb_pos (hnz z hz)
                cases h1 : hypSide (a, b) z <;> simp_all [hypSide_eq_true, hypSide_eq_false]
              have hSiff : (-b⁻¹, -a⁻¹) ∈ S₂ ↔ (a, b) ∈ S₁ := by
                dsimp only [S₁, S₂, separatingWalls]
                simp only [hyp_side_eq, Finset.mem_image]
                constructor
                · rintro ⟨⟨_, ⟨x, hx, rfl⟩, hxf⟩, ⟨_, ⟨y, hy, rfl⟩, hyt⟩⟩
                  rw [hside x hx] at hxf
                  rw [hside y hy] at hyt
                  refine ⟨⟨y, hy, ?_⟩, ⟨x, hx, ?_⟩⟩
                  · cases hy0 : hypSide (a, b) y <;> simp_all
                  · cases hx0 : hypSide (a, b) x <;> simp_all
                · rintro ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
                  refine ⟨⟨hypInv y, ⟨y, hy, rfl⟩, ?_⟩, ⟨hypInv x, ⟨x, hx, rfl⟩, ?_⟩⟩
                  · rw [hside y hy, hyt]; rfl
                  · rw [hside x hx, hxf]; rfl
              exact ⟨fun h => ⟨⟨hSiff.mp h.1.1, hN1⟩, hmul⟩,
                fun h => ⟨⟨hSiff.mpr h.1.1, hN2⟩, hmul'⟩⟩
            · have hS₁n : (a, b) ∉ S₁ := by
                intro ⟨_, ⟨y, _, hyt⟩⟩
                have h := (hypSide_eq_true (a, b) y).mp hyt
                linarith [h.1, ha_pos, hb_neg]
              have hS₂n : (-b⁻¹, -a⁻¹) ∉ S₂ := by
                intro hmem
                rcases hmem.2 with ⟨_, hy_img, hyt⟩
                rcases Finset.mem_image.mp hy_img with ⟨y, _, rfl⟩
                have h := (hypSide_eq_true (-b⁻¹, -a⁻¹) (hypInv y)).mp hyt
                have h1 : 0 < -b⁻¹ := neg_pos.mpr (inv_neg_iff.mpr hb_neg)
                have h2 : -a⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr ha_pos)
                linarith [h.1]
              exact ⟨fun h => absurd h.1.1 hS₂n, fun h => absurd h.1.1 hS₁n⟩
        · have hmul' : ¬ (-b⁻¹) * (-a⁻¹) < 0 := fun h => hmul (hmul_neg.mp h)
          exact ⟨fun h => absurd h.2 hmul', fun h => absurd h.2 hmul⟩
  have hdens_inv : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → 0 < a * b →
      ENNReal.ofReal ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) * hypDensity (-a⁻¹, -b⁻¹) = hypDensity (a, b) := by
    intro a b ha hb hmul
    have hmul_sq : (0 : ℝ) < (a ^ 2)⁻¹ * (b ^ 2)⁻¹ := by positivity
    unfold hypDensity
    have hord : -a⁻¹ < -b⁻¹ ↔ a < b := by
      have heq : (-b⁻¹) - (-a⁻¹) = (b - a) / (a * b) := by field_simp [ha, hb]; ring
      constructor <;> intro h
      · have : 0 < (b - a) / (a * b) := by linarith [heq]
        have : 0 < b - a := by
          by_contra hle
          exact absurd ((div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hmul.le)) (not_le.mpr this)
        linarith
      · have : 0 < (b - a) / (a * b) := div_pos (by linarith) hmul
        linarith [heq]
    by_cases hab : a < b
    · have hab' : -a⁻¹ < -b⁻¹ := hord.mpr hab
      have hsub2 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      have hsub_inv : (-b⁻¹) - (-a⁻¹) = (b - a) / (a * b) := by field_simp [ha, hb]; ring
      simp only [hab, hab', ↓reduceIte]
      rw [← ENNReal.ofReal_mul hmul_sq.le]
      congr 1
      rw [hsub_inv, div_pow, mul_pow]
      field_simp [ha, hb, hsub2]
    · have hab' : ¬ (-a⁻¹ < -b⁻¹) := fun h => hab (hord.mp h)
      simp [hab, hab']
  have hmu_p : hypMu E₂p = hypMu E₁p := by
    have hm2 : MeasurableSet E₂p := hmE₂.inter hmPpos
    have hm1 : MeasurableSet E₁p := hmE₁.inter hmPpos
    rw [hypMu, withDensity_apply hypDensity hm2, ← lintegral_indicator hm2,
      lintegral_prod _ (measurable_hypDensity.indicator hm2).aemeasurable]
    rw [lintegral_neg_inv_mul]
    conv_lhs =>
      arg 2; ext a
      rw [lintegral_neg_inv_mul]
    have hpt : ∀ a : ℝ,
        ENNReal.ofReal ((a ^ 2)⁻¹) *
          ∫⁻ b, ENNReal.ofReal ((b ^ 2)⁻¹) * E₂p.indicator hypDensity (-a⁻¹, -b⁻¹) =
        ∫⁻ b, E₁p.indicator hypDensity (a, b) := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp [E₁p, E₁, N₁, Z0]
      · rw [← lintegral_const_mul _ (by
          refine (ENNReal.continuous_ofReal.measurable.comp
            ((measurable_id (α := ℝ)).pow_const 2).inv).mul ?_
          have hcomp : Measurable fun b : ℝ => (-a⁻¹, -b⁻¹) :=
            measurable_const.prodMk (measurable_id (α := ℝ)).inv.neg
          exact (measurable_hypDensity.indicator hm2).comp hcomp)]
        refine lintegral_congr fun b => ?_
        by_cases hb : b = 0
        · subst hb; simp [E₁p, E₁, N₁, Z0]
        · by_cases hmem : (a, b) ∈ E₁p
          · have hmem2 : (-a⁻¹, -b⁻¹) ∈ E₂p := (hiff_p a b).mpr hmem
            rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem,
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            exact hdens_inv a b ha hb hmem.2
          · have hmem2 : (-a⁻¹, -b⁻¹) ∉ E₂p := fun hc => hmem ((hiff_p a b).mp hc)
            simp [hmem, hmem2]
    simp_rw [hpt]
    rw [← lintegral_prod _ (measurable_hypDensity.indicator hm1).aemeasurable,
      lintegral_indicator hm1, ← withDensity_apply hypDensity hm1, ← hypMu]
  have hmu_n : hypMu E₂n = hypMu E₁n := by
    have hm2 : MeasurableSet E₂n := hmE₂.inter hmPneg
    have hm1 : MeasurableSet E₁n := hmE₁.inter hmPneg
    rw [hypMu, withDensity_apply hypDensity hm2, ← lintegral_indicator hm2,
      lintegral_prod_symm _ (measurable_hypDensity.indicator hm2).aemeasurable]
    rw [lintegral_neg_inv_mul]
    conv_lhs =>
      arg 2; ext a
      rw [lintegral_neg_inv_mul]
    have hpt : ∀ a : ℝ,
        ENNReal.ofReal ((a ^ 2)⁻¹) *
          ∫⁻ b, ENNReal.ofReal ((b ^ 2)⁻¹) * E₂n.indicator hypDensity (-b⁻¹, -a⁻¹) =
        ∫⁻ b, E₁n.indicator hypDensity (a, b) := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp [E₁n, E₁, N₁, Z0]
      · rw [← lintegral_const_mul _ (by
          refine (ENNReal.continuous_ofReal.measurable.comp
            ((measurable_id (α := ℝ)).pow_const 2).inv).mul ?_
          have hcomp : Measurable fun b : ℝ => (-b⁻¹, -a⁻¹) :=
            (measurable_id (α := ℝ)).inv.neg.prodMk measurable_const
          exact (measurable_hypDensity.indicator hm2).comp hcomp)]
        refine lintegral_congr fun b => ?_
        by_cases hb : b = 0
        · subst hb; simp [E₁n, E₁, N₁, Z0]
        · by_cases hmem : (a, b) ∈ E₁n
          · have hmem2 : (-b⁻¹, -a⁻¹) ∈ E₂n := (hiff_n a b).mpr hmem
            rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem,
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have hmul_sq : (0 : ℝ) < (a ^ 2)⁻¹ * (b ^ 2)⁻¹ := by positivity
            have hab_lt : a < b := by
              obtain ⟨_, ⟨y, _, hyt⟩⟩ := hmem.1.1
              exact ((hypSide_eq_true (a, b) y).mp hyt).1
            rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
              rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
            · exact absurd (mul_pos_of_neg_of_neg ha_neg hb_neg) (not_lt.mpr hmem.2.le)
            · have hba' : -b⁻¹ < -a⁻¹ := by
                have h1 : -b⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hb_pos)
                have h2 : 0 < -a⁻¹ := neg_pos.mpr (inv_neg_iff.mpr ha_neg)
                linarith
              have hsub2 : b - a ≠ 0 := sub_ne_zero.mpr hab_lt.ne'
              have hsub_inv : (-a⁻¹) - (-b⁻¹) = (a - b) / (a * b) := by
                field_simp [ha, hb]; ring
              simp only [hypDensity, hba', hab_lt, ↓reduceIte]
              rw [← ENNReal.ofReal_mul hmul_sq.le]
              congr 1
              rw [hsub_inv, div_pow, mul_pow, show (a - b) ^ 2 = (b - a) ^ 2 by ring]
              field_simp [ha, hb, hsub2]
            · linarith
            · exact absurd (mul_pos ha_pos hb_pos) (not_lt.mpr hmem.2.le)
          · have hmem2 : (-b⁻¹, -a⁻¹) ∉ E₂n := fun hc => hmem ((hiff_n a b).mp hc)
            simp [hmem, hmem2]
    simp_rw [hpt]
    rw [← lintegral_prod _ (measurable_hypDensity.indicator hm1).aemeasurable,
      lintegral_indicator hm1, ← withDensity_apply hypDensity hm1, ← hypMu]
  have hmu_eq : hypMu S₂ = hypMu S₁ := by
    rw [← hmuE₂, ← hmuE₁, hunion₂, hunion₁,
      measure_union hdisj₂ (hmE₂.inter hmPneg),
      measure_union hdisj₁ (hmE₁.inter hmPneg),
      hmu_p, hmu_n]
  unfold croftonWidth
  change (1 / 2 : ℝ) * (hypMu S₂).toReal = (1 / 2 : ℝ) * (hypMu S₁).toReal
  rw [hmu_eq]

private lemma posReal_smul_eq_hypScale (u : {x : ℝ // 0 < x}) (z : UpperHalfPlane) :
    u • z = hypScale u.1 u.2 z := by
  ext
  simp [hypScale]

private lemma vadd_eq_hypShift (v : ℝ) (z : UpperHalfPlane) :
    v +ᵥ z = hypShift v z := by
  ext
  simp [hypShift, add_comm]

private lemma modular_S_smul_eq_hypInv (z : UpperHalfPlane) :
    ModularGroup.S • z = hypInv z := by
  rw [UpperHalfPlane.modular_S_smul]
  ext
  simp [inv_neg, hypInv]

/-- **Full `SL(2, ℝ)` Möbius Invariance of Hyperbolic Crofton Width:**
For every `g : SL(2, ℝ)` and every finite configuration `I ⊆ ℍ`, `croftonWidth` is strictly
preserved under the fractional linear action `z ↦ g • z` (via Bruhat decomposition). -/
theorem hyp_croftonWidth_sl2 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (I : Finset UpperHalfPlane) :
    croftonWidth (I.image (fun z => g • z)) = croftonWidth I := by
  by_cases hc : g 1 0 = 0
  · obtain ⟨u, v, huv⟩ := UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_eq_zero g hc
    have himg : I.image (fun z => g • z) =
        (I.image (hypScale u.1 u.2)).image (hypShift v) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun z _ => ?_
      have h := congrFun huv z
      dsimp only [Function.comp_apply] at h ⊢
      rw [h, posReal_smul_eq_hypScale, vadd_eq_hypShift]
    rw [himg, hyp_croftonWidth_shift, hyp_croftonWidth_scale]
  · obtain ⟨u, v, w, huvw⟩ := UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_ne_zero g hc
    have himg : I.image (fun z => g • z) =
        (((I.image (hypScale u.1 u.2)).image (hypShift v)).image hypInv).image (hypShift w) := by
      rw [Finset.image_image, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun z _ => ?_
      have h := congrFun huvw z
      dsimp only [Function.comp_apply] at h ⊢
      rw [h, posReal_smul_eq_hypScale, vadd_eq_hypShift, modular_S_smul_eq_hypInv, vadd_eq_hypShift]
    rw [himg, hyp_croftonWidth_shift, hyp_croftonWidth_inv,
      hyp_croftonWidth_shift, hyp_croftonWidth_scale]

/-- Alias for `hyp_croftonWidth_sl2`: full Möbius isometry invariance of hyperbolic `croftonWidth`. -/
theorem hyp_croftonWidth_moebius (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (I : Finset UpperHalfPlane) :
    croftonWidth (I.image (fun z => g • z)) = croftonWidth I :=
  hyp_croftonWidth_sl2 g I

end ATG.Geometry
