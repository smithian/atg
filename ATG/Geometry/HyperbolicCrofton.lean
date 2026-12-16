import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import ATG.Tier2.CroftonPlacedTensors
import ATG.Geometry.EuclideanCrofton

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
  if w.1 < w.2 then ENNReal.ofReal (2 / (w.2 - w.1) ^ 2) else 0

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
    cases h : hypSide w z <;> simp [h]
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
        push_neg at hA hB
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

end ATG.Geometry
