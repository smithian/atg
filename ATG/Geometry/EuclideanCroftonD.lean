module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ATG.Tier3.BoxBoundaryContraction

/-!
# General `D`-Dimensional Calibrated Euclidean Crofton Space (`ℝ^D`)

This module constructs `gaussianCalibratedEuclideanCrofton (D : ℕ) : CalibratedEuclideanCrofton D`
for **every spatial dimension `D : ℕ`** (including `D = 3` via `instCalibratedEuclideanCrofton3`)
using the isotropic Gaussian kinematic wall measure on oriented affine hyperplanes
`w = (g, t) : Euc D × ℝ`, `side (g, t) x := decide (⟪g, x⟫_ℝ ≤ t)`:

* Wall measure: `√(2π) • ((eucDGaussian D).prod volume)`, where `eucDGaussian D` is the
  standard `D`-dimensional isotropic Gaussian probability measure `(2π)^{-D/2} exp(-‖g‖²/2) dg`.
* Because `eucDGaussian D` is invariant under every linear isometry `Q : Euc D ≃ₗᵢ[ℝ] Euc D`,
  for every `x, y : Euc D`, rotating `y - x` to `‖y - x‖ • e₀` evaluates
  `croftonDist x y = ½ √(2π) · ‖y - x‖ · √(2/π) = ‖y - x‖ = dist x y`.
* For an axis-aligned box `∏ᵢ [0, aᵢ]` (`∀ i, 0 ≤ a i`), Fubini gives the exact additive
  Crofton width `eucD_box_croftonWidth : croftonWidth (boxCornersD D a) = ∑ i, a i`, specializing
  in `D = 3` to `euc3_box_croftonWidth : croftonWidth (boxCorners3 a b c) = a + b + c`.

Note: `gaussianCalibratedEuclideanCrofton` is exposed as an `@[reducible] def` (with only
`instCalibratedEuclideanCrofton3` registered as a typeclass `instance`) so that the existing
`D = 1, 2` instances in `ATG/Geometry/EuclideanCrofton.lean` remain diamond-free.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory ATG.Tier2 ATG.Tier3

namespace ATG.Geometry

/-!
## 1. 1D Gaussian Normalization & Absolute First Moment
-/

/-- 1D standard Gaussian density `(2π)^(-1/2) * exp (-r^2 / 2)`. -/
def gaussDensity1 (r : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-r ^ 2 / 2)

lemma gaussDensity1_nonneg (r : ℝ) : 0 ≤ gaussDensity1 r := by
  unfold gaussDensity1
  positivity

lemma measurable_gaussDensity1 : Measurable gaussDensity1 := by
  unfold gaussDensity1
  fun_prop

lemma integrable_gaussDensity1 : Integrable gaussDensity1 volume := by
  unfold gaussDensity1
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    ((2 * Real.pi) ^ (-(1 : ℝ) / 2))
  convert h using 1
  ext r
  ring_nf

lemma integral_gaussDensity1 : ∫ r : ℝ, gaussDensity1 r = 1 := by
  unfold gaussDensity1
  rw [integral_const_mul]
  have hg : ∫ r : ℝ, Real.exp (-r ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    have h := integral_gaussian (1 / 2 : ℝ)
    have heq : (fun r : ℝ => Real.exp (-r ^ 2 / 2)) = fun r => Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
      ext r; ring_nf
    rw [heq, h]
    congr 1
    ring
  rw [hg]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add h2pi]
  norm_num

lemma integrable_abs_mul_exp_neg_half_sq :
    Integrable (fun r : ℝ => |r| * Real.exp (-r ^ 2 / 2)) volume := by
  have h := integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  refine h.norm.congr (ae_of_all _ fun r => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  congr 2
  ring

lemma integral_abs_mul_exp_neg_half_sq :
    ∫ r : ℝ, |r| * Real.exp (-r ^ 2 / 2) = 2 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)
      convert hp using 1
      ring
    have h2 := h1.exp.neg
    convert h2 using 1
    ring
  have hint_pos : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) (Set.Ioi 0) volume := by
    have h := integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h.congr (ae_of_all _ fun r => by ring_nf)).integrableOn
  have htend : Filter.Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) Filter.atTop Filter.atBot :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by norm_num)
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
      convert Real.tendsto_exp_atBot.comp hpow using 1
      ext t
      dsimp [Function.comp]
      congr 1
      ring
    simpa using hexp.neg
  have h_ioi : ∫ r : ℝ in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2 / 2) = 1 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_pos htend
    simpa using h
  have h_ioi_abs : ∫ r : ℝ in Set.Ioi (0 : ℝ), |r| * Real.exp (-r ^ 2 / 2) = 1 := by
    rw [← h_ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [abs_of_pos hr]
  have h_iic_abs : ∫ r : ℝ in (Set.Ioi (0 : ℝ))ᶜ, |r| * Real.exp (-r ^ 2 / 2) = 1 := by
    rw [Set.compl_Ioi]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun r : ℝ => |r| * Real.exp (-r ^ 2 / 2))
    have hsym : ∫ x in Set.Ioi (-0 : ℝ), |(-x)| * Real.exp (-(-x) ^ 2 / 2) =
        ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) := by
      rw [neg_zero]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [abs_neg, neg_sq]
    rw [neg_zero] at hneg hsym
    rw [← hneg, hsym, h_ioi_abs]
  rw [← integral_add_compl measurableSet_Ioi integrable_abs_mul_exp_neg_half_sq,
    h_ioi_abs, h_iic_abs]
  norm_num

lemma integrable_abs_mul_gaussDensity1 :
    Integrable (fun r : ℝ => |r| * gaussDensity1 r) volume := by
  have heq : (fun r : ℝ => |r| * gaussDensity1 r) =
      fun r => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (|r| * Real.exp (-r ^ 2 / 2)) := by
    ext r; simp only [gaussDensity1]; ring
  rw [heq]
  exact integrable_abs_mul_exp_neg_half_sq.const_mul _

lemma integral_abs_mul_gaussDensity1 :
    ∫ r : ℝ, |r| * gaussDensity1 r = Real.sqrt (2 / Real.pi) := by
  have heq : (fun r : ℝ => |r| * gaussDensity1 r) =
      fun r => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (|r| * Real.exp (-r ^ 2 / 2)) := by
    ext r; simp only [gaussDensity1]; ring
  rw [heq, integral_const_mul, integral_abs_mul_exp_neg_half_sq]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h2pi.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpipos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [h2pos.ne', hpipos.ne']
  linarith

/-!
## 2. `D`-Dimensional Isotropic Gaussian Measure & Isometry Invariance
-/

/-- `D`-dimensional standard Gaussian product density `∏ i, gaussDensity1 (g i)`. -/
def gaussDensity (D : ℕ) (g : Euc D) : ℝ :=
  ∏ i : Fin D, gaussDensity1 (g i)

lemma gaussDensity_nonneg (D : ℕ) (g : Euc D) : 0 ≤ gaussDensity D g :=
  Finset.prod_nonneg fun i _ => gaussDensity1_nonneg (g i)

lemma gaussDensity_eq_norm (D : ℕ) (g : Euc D) :
    gaussDensity D g = (2 * Real.pi) ^ (-(D : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2) := by
  unfold gaussDensity gaussDensity1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hnorm : ‖g‖ ^ 2 = ∑ i : Fin D, (g i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← Real.exp_sum, hnorm]
  congr 1
  · congr 1; ring
  · congr 1
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

lemma continuous_gaussDensity (D : ℕ) : Continuous (gaussDensity D) := by
  unfold gaussDensity gaussDensity1
  fun_prop

lemma measurable_gaussDensity (D : ℕ) : Measurable (gaussDensity D) :=
  (continuous_gaussDensity D).measurable

/-- Standard `D`-dimensional isotropic Gaussian measure on `Euc D`. -/
def eucDGaussian (D : ℕ) : Measure (Euc D) :=
  volume.withDensity fun g => ENNReal.ofReal (gaussDensity D g)

lemma lintegral_eucDGaussian_eq {D : ℕ} {f : Euc D → ℝ}
    (hf_meas : Measurable f) (_hf_nn : ∀ g, 0 ≤ f g) :
    ∫⁻ g, ENNReal.ofReal (f g) ∂(eucDGaussian D) =
      ∫⁻ g, ENNReal.ofReal (f g * gaussDensity D g) ∂volume := by
  unfold eucDGaussian
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussDensity D).ennreal_ofReal
    hf_meas.ennreal_ofReal]
  refine lintegral_congr fun g => ?_
  change ENNReal.ofReal (gaussDensity D g) * ENNReal.ofReal (f g) =
    ENNReal.ofReal (f g * gaussDensity D g)
  rw [← ENNReal.ofReal_mul (gaussDensity_nonneg D g), mul_comm]

lemma eucDGaussian_univ (D : ℕ) : eucDGaussian D Set.univ = 1 := by
  have h1 : eucDGaussian D Set.univ = ∫⁻ g, ENNReal.ofReal (gaussDensity D g) ∂volume := by
    rw [eucDGaussian, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [h1]
  have hint : Integrable (gaussDensity D) volume := by
    have hcomp : (fun x : Fin D → ℝ => gaussDensity D (WithLp.toLp 2 x)) =
        fun x => ∏ i : Fin D, gaussDensity1 (x i) := by
      ext x; rfl
    have hi : Integrable (fun x : Fin D → ℝ => gaussDensity D (WithLp.toLp 2 x)) volume := by
      rw [hcomp]
      exact Integrable.fintype_prod (fun _ => integrable_gaussDensity1)
    exact ((PiLp.volume_preserving_toLp (Fin D)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding).mp hi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (gaussDensity_nonneg D))]
  have heq : ∫ g : Euc D, gaussDensity D g =
      ∫ x : Fin D → ℝ, ∏ i : Fin D, gaussDensity1 (x i) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin D)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding (gaussDensity D)
    exact hmp.symm
  rw [heq, integral_fintype_prod_volume_eq_pow, integral_gaussDensity1, one_pow, ENNReal.ofReal_one]

instance instIsProbabilityMeasure_eucDGaussian (D : ℕ) :
    IsProbabilityMeasure (eucDGaussian D) :=
  ⟨eucDGaussian_univ D⟩

lemma lintegral_eucDGaussian_comp_linearIsometryEquiv {D : ℕ} (Q : Euc D ≃ₗᵢ[ℝ] Euc D)
    {f : Euc D → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ g, 0 ≤ f g) :
    ∫⁻ g, ENNReal.ofReal (f (Q g)) ∂(eucDGaussian D) =
      ∫⁻ g, ENNReal.ofReal (f g) ∂(eucDGaussian D) := by
  rw [lintegral_eucDGaussian_eq (f := fun g => f (Q g))
      (hf_meas.comp Q.continuous.measurable) (fun g => hf_nn (Q g)),
    lintegral_eucDGaussian_eq hf_meas hf_nn]
  have hmp := Q.measurePreserving
  have hgd : ∀ g : Euc D, gaussDensity D (Q g) = gaussDensity D g := fun g => by
    rw [gaussDensity_eq_norm, gaussDensity_eq_norm, Q.norm_map]
  calc
    ∫⁻ g, ENNReal.ofReal (f (Q g) * gaussDensity D g) ∂volume
        = ∫⁻ g, ENNReal.ofReal (f (Q g) * gaussDensity D (Q g)) ∂volume := by
          refine lintegral_congr fun g => ?_; rw [hgd g]
    _ = ∫⁻ g, ENNReal.ofReal (f g * gaussDensity D g) ∂volume :=
          hmp.lintegral_comp (f := fun g => ENNReal.ofReal (f g * gaussDensity D g))
            (hf_meas.mul (measurable_gaussDensity D)).ennreal_ofReal

/-!
## 3. Gaussian Kinematic Wall Measure & `CalibratedEuclideanCrofton D`
-/

/-- `D`-dimensional Gaussian hyperplane measure `√(2π) • ((eucDGaussian D).prod volume)`. -/
def eucDWallMu (D : ℕ) : Measure (Euc D × ℝ) :=
  ENNReal.ofReal (Real.sqrt (2 * Real.pi)) • (eucDGaussian D).prod volume

/-- Side classification for `(g, t) : Euc D × ℝ` and `x : Euc D`: `true` iff `⟪g, x⟫_ℝ ≤ t`. -/
def eucDSide (D : ℕ) (w : Euc D × ℝ) (x : Euc D) : Bool :=
  decide (inner ℝ w.1 x ≤ w.2)

lemma measurableSet_eucDSide_false (D : ℕ) (x : Euc D) :
    MeasurableSet {w : Euc D × ℝ | eucDSide D w x = false} := by
  have hcont : Continuous (fun w : Euc D × ℝ => w.2 - inner ℝ w.1 x) :=
    continuous_snd.sub (continuous_fst.inner continuous_const)
  have hset : {w : Euc D × ℝ | eucDSide D w x = false} =
      (fun w : Euc D × ℝ => w.2 - inner ℝ w.1 x) ⁻¹' Set.Iio 0 := by
    ext w
    simp [eucDSide, Set.mem_Iio, sub_neg]
  rw [hset]
  exact isOpen_Iio.preimage hcont |>.measurableSet

lemma measurableSet_eucD_separatingWalls (D : ℕ) (I : Finset (Euc D)) :
    MeasurableSet {w : Euc D × ℝ |
      (∃ x ∈ I, eucDSide D w x = false) ∧ (∃ y ∈ I, eucDSide D w y = true)} := by
  have hF : MeasurableSet (⋃ x ∈ I, {w : Euc D × ℝ | eucDSide D w x = false}) :=
    Finset.measurableSet_biUnion I fun x _ => measurableSet_eucDSide_false D x
  have hT : MeasurableSet (⋃ y ∈ I, {w : Euc D × ℝ | eucDSide D w y = true}) :=
    Finset.measurableSet_biUnion I fun y _ => by
      have hcomp : {w : Euc D × ℝ | eucDSide D w y = true} =
          ({w : Euc D × ℝ | eucDSide D w y = false})ᶜ := by
        ext w; cases h : eucDSide D w y <;> simp [h]
      rw [hcomp]
      exact (measurableSet_eucDSide_false D y).compl
  have hEq :
      {w : Euc D × ℝ | (∃ x ∈ I, eucDSide D w x = false) ∧ (∃ y ∈ I, eucDSide D w y = true)} =
        (⋃ x ∈ I, {w : Euc D × ℝ | eucDSide D w x = false}) ∩
        (⋃ y ∈ I, {w : Euc D × ℝ | eucDSide D w y = true}) := by
    ext w; simp
  rw [hEq]
  exact hF.inter hT

private def eucDSpan {D : ℕ} (I : Finset (Euc D)) (hne : I.Nonempty) (g : Euc D) : ℝ :=
  I.sup' hne (fun x => inner ℝ g x) - I.inf' hne (fun x => inner ℝ g x)

private lemma eucDSpan_nonneg {D : ℕ} (I : Finset (Euc D)) (hne : I.Nonempty) (g : Euc D) :
    0 ≤ eucDSpan I hne g := by
  obtain ⟨x, hx⟩ := hne
  have h1 := Finset.inf'_le (fun z => inner ℝ g z) hx
  have h2 := Finset.le_sup' (fun z => inner ℝ g z) hx
  dsimp [eucDSpan]
  linarith

private lemma continuous_eucDSpan {D : ℕ} (I : Finset (Euc D)) (hne : I.Nonempty) :
    Continuous (eucDSpan I hne) := by
  unfold eucDSpan
  have hsup : ∀ J : Finset (Euc D), ∀ hJ : J.Nonempty,
      Continuous (fun g : Euc D => J.sup' hJ (fun x => inner ℝ g x)) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro hJ; exact absurd hJ Finset.not_nonempty_empty
    | @insert a s _ ih =>
      intro hJ
      by_cases hs : s.Nonempty
      · have heq : (fun g : Euc D => (insert a s).sup' hJ (fun x => inner ℝ g x)) =
            fun g => max (inner ℝ g a) (s.sup' hs (fun x => inner ℝ g x)) := by
          ext g; exact Finset.sup'_insert hs (fun x => inner ℝ g x)
        rw [heq]
        exact (continuous_id.inner continuous_const).sup (ih hs)
      · have hse := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse
        simpa using (continuous_id.inner continuous_const : Continuous (fun g : Euc D => inner ℝ g a))
  have hinf : ∀ J : Finset (Euc D), ∀ hJ : J.Nonempty,
      Continuous (fun g : Euc D => J.inf' hJ (fun x => inner ℝ g x)) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro hJ; exact absurd hJ Finset.not_nonempty_empty
    | @insert a s _ ih =>
      intro hJ
      by_cases hs : s.Nonempty
      · have heq : (fun g : Euc D => (insert a s).inf' hJ (fun x => inner ℝ g x)) =
            fun g => min (inner ℝ g a) (s.inf' hs (fun x => inner ℝ g x)) := by
          ext g; exact Finset.inf'_insert hs (fun x => inner ℝ g x)
        rw [heq]
        exact (continuous_id.inner continuous_const).inf (ih hs)
      · have hse := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse
        simpa using (continuous_id.inner continuous_const : Continuous (fun g : Euc D => inner ℝ g a))
  exact (hsup I hne).sub (hinf I hne)

private lemma eucDSpan_le_sum_coord {D : ℕ} (I : Finset (Euc D)) (hne : I.Nonempty) (g : Euc D) :
    eucDSpan I hne g ≤ (2 * ∑ x ∈ I, ‖x‖) * ∑ i : Fin D, |g i| := by
  have hnorm_le : ‖g‖ ≤ ∑ i : Fin D, |g i| := by
    have hsq : ‖g‖ ^ 2 ≤ (∑ i : Fin D, |g i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin D, ‖g i‖ ^ 2
          = ∑ i : Fin D, |g i| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ (∑ i : Fin D, |g i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ => abs_nonneg _)
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hne (fun z => inner ℝ g z)
  obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hne (fun z => inner ℝ g z)
  dsimp [eucDSpan]
  rw [hxmax, hymin]
  have hix : inner ℝ g x ≤ ‖g‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm g x)
  have hiy : -inner ℝ g y ≤ ‖g‖ * ‖y‖ := (neg_le_abs _).trans (abs_real_inner_le_norm g y)
  have hsum_xy : ‖x‖ + ‖y‖ ≤ 2 * ∑ z ∈ I, ‖z‖ := by
    have hxI : ‖x‖ ≤ ∑ z ∈ I, ‖z‖ := Finset.single_le_sum (fun z _ => norm_nonneg z) hx
    have hyI : ‖y‖ ≤ ∑ z ∈ I, ‖z‖ := Finset.single_le_sum (fun z _ => norm_nonneg z) hy
    linarith
  calc inner ℝ g x - inner ℝ g y ≤ ‖g‖ * (‖x‖ + ‖y‖) := by linarith
    _ ≤ (∑ i : Fin D, |g i|) * (2 * ∑ z ∈ I, ‖z‖) :=
        mul_le_mul hnorm_le hsum_xy (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.sum_nonneg fun i _ => abs_nonneg _)
    _ = (2 * ∑ z ∈ I, ‖z‖) * ∑ i : Fin D, |g i| := by ring

private lemma prod_gaussDensity1_mul_abs (D : ℕ) (i₀ : Fin D) (x : Fin D → ℝ) :
    (∏ i : Fin D, if i = i₀ then |x i| * gaussDensity1 (x i) else gaussDensity1 (x i)) =
      |(WithLp.toLp 2 x) i₀| * gaussDensity D (WithLp.toLp 2 x) := by
  dsimp [gaussDensity]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl]
  have hpr : (∏ j ∈ Finset.univ.erase i₀,
      if j = i₀ then |x j| * gaussDensity1 (x j) else gaussDensity1 (x j)) =
        ∏ j ∈ Finset.univ.erase i₀, gaussDensity1 (x j) :=
    Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
  rw [hpr, mul_assoc, ← Finset.mul_prod_erase Finset.univ (fun j => gaussDensity1 (x j))
    (Finset.mem_univ i₀)]

private lemma integrable_coord_mul_gaussDensity (D : ℕ) (i₀ : Fin D) :
    Integrable (fun g : Euc D => |g i₀| * gaussDensity D g) volume := by
  let g1 : Fin D → ℝ → ℝ := fun i r =>
    if i = i₀ then |r| * gaussDensity1 r else gaussDensity1 r
  have hg1 : ∀ i : Fin D, Integrable (g1 i) volume := fun i => by
    dsimp [g1]
    split_ifs
    · exact integrable_abs_mul_gaussDensity1
    · exact integrable_gaussDensity1
  have hf_int : Integrable (fun x : Fin D → ℝ => ∏ i : Fin D, g1 i (x i)) volume :=
    Integrable.fintype_prod hg1
  have heq : (fun x : Fin D → ℝ => ∏ i : Fin D, g1 i (x i)) =
      fun x => |(WithLp.toLp 2 x : Euc D) i₀| * gaussDensity D (WithLp.toLp 2 x) := by
    ext x
    exact prod_gaussDensity1_mul_abs D i₀ x
  rw [heq] at hf_int
  exact ((PiLp.volume_preserving_toLp (Fin D)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding).mp hf_int

private lemma integral_coord_mul_gaussDensity (D : ℕ) (i₀ : Fin D) :
    ∫ g : Euc D, |g i₀| * gaussDensity D g = Real.sqrt (2 / Real.pi) := by
  let g1 : Fin D → ℝ → ℝ := fun i r =>
    if i = i₀ then |r| * gaussDensity1 r else gaussDensity1 r
  have heq : (∫ g : Euc D, |g i₀| * gaussDensity D g) =
      ∫ x : Fin D → ℝ, ∏ i : Fin D, g1 i (x i) := by
    rw [← (PiLp.volume_preserving_toLp (Fin D)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding
      (fun g : Euc D => |g i₀| * gaussDensity D g)]
    congr 1
    ext x
    exact (prod_gaussDensity1_mul_abs D i₀ x).symm
  have h0 : ∫ x : ℝ, g1 i₀ x = Real.sqrt (2 / Real.pi) := by
    simp only [g1, ↓reduceIte, integral_abs_mul_gaussDensity1]
  have hpr1 : (∏ j ∈ Finset.univ.erase i₀, ∫ x : ℝ, g1 j x) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp only [g1, ite_eq_right (Finset.mem_erase.mp hj).1, integral_gaussDensity1]
  rw [heq, integral_fintype_prod_volume_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), h0, hpr1, mul_one]

private lemma integrable_eucDSpan_mul_gaussDensity {D : ℕ} (I : Finset (Euc D)) (hne : I.Nonempty) :
    Integrable (fun g : Euc D => eucDSpan I hne g * gaussDensity D g) volume := by
  let C : ℝ := 2 * ∑ x ∈ I, ‖x‖
  let dom : Euc D → ℝ := fun g => C * ∑ i : Fin D, (|g i| * gaussDensity D g)
  have hdom_int : Integrable dom volume :=
    (integrable_finsetSum Finset.univ fun i _ => integrable_coord_mul_gaussDensity D i).const_mul C
  refine hdom_int.mono (((continuous_eucDSpan I hne).mul (continuous_gaussDensity D)).aestronglyMeasurable)
    (ae_of_all _ fun g => ?_)
  have hgnn := gaussDensity_nonneg D g
  have hsnn := eucDSpan_nonneg I hne g
  rw [Real.norm_of_nonneg (mul_nonneg hsnn hgnn), Real.norm_of_nonneg]
  · calc eucDSpan I hne g * gaussDensity D g
        ≤ (C * ∑ i : Fin D, |g i|) * gaussDensity D g :=
          mul_le_mul_of_nonneg_right (eucDSpan_le_sum_coord I hne g) hgnn
      _ = C * ∑ i : Fin D, (|g i| * gaussDensity D g) := by
          rw [mul_assoc, Finset.sum_mul]
  · exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hgnn)

private lemma eucD_measure_eq_lintegral {D : ℕ} (I : Finset (Euc D)) (hne : I.Nonempty) :
    eucDWallMu D {w : Euc D × ℝ | (∃ x ∈ I, eucDSide D w x = false) ∧ (∃ y ∈ I, eucDSide D w y = true)} =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
        ∫⁻ g : Euc D, ENNReal.ofReal (eucDSpan I hne g) ∂(eucDGaussian D) := by
  let S_sep : Set (Euc D × ℝ) :=
    {w : Euc D × ℝ | (∃ x ∈ I, eucDSide D w x = false) ∧ (∃ y ∈ I, eucDSide D w y = true)}
  have hmeas : MeasurableSet S_sep := measurableSet_eucD_separatingWalls D I
  have hprod : ((eucDGaussian D).prod volume) S_sep = ∫⁻ g, volume (Prod.mk g ⁻¹' S_sep) ∂(eucDGaussian D) :=
    Measure.prod_apply hmeas
  have hslice : ∀ g : Euc D, volume (Prod.mk g ⁻¹' S_sep) = ENNReal.ofReal (eucDSpan I hne g) := by
    intro g
    have hset : Prod.mk g ⁻¹' S_sep =
        Set.Ico (I.inf' hne (fun z => inner ℝ g z)) (I.sup' hne (fun z => inner ℝ g z)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico, S_sep, eucDSide,
        decide_eq_false_iff_not, decide_eq_true_eq, not_le]
      constructor
      · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
        exact ⟨(Finset.inf'_le (fun z => inner ℝ g z) hy).trans hle,
          hlt.trans_le (Finset.le_sup' (fun z => inner ℝ g z) hx)⟩
      · rintro ⟨hinf, hsup⟩
        obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hne (fun z => inner ℝ g z)
        obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hne (fun z => inner ℝ g z)
        exact ⟨⟨x, hx, hxmax ▸ hsup⟩, ⟨y, hy, hymin ▸ hinf⟩⟩
    rw [hset, Real.volume_Ico]
    rfl
  simp_rw [hslice] at hprod
  rw [eucDWallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hprod]

lemma eucD_cut_finite (D : ℕ) (I : Finset (Euc D)) :
    eucDWallMu D {w : Euc D × ℝ | (∃ x ∈ I, eucDSide D w x = false) ∧ (∃ y ∈ I, eucDSide D w y = true)} < ⊤ := by
  by_cases hne : I.Nonempty
  · rw [eucD_measure_eq_lintegral I hne]
    rw [lintegral_eucDGaussian_eq (continuous_eucDSpan I hne).measurable (eucDSpan_nonneg I hne)]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eucDSpan_mul_gaussDensity I hne)
      (ae_of_all _ fun g => mul_nonneg (eucDSpan_nonneg I hne g) (gaussDensity_nonneg D g))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst he
    simp [eucDWallMu]

/-- `D`-dimensional Gaussian Crofton space instance (exposed as `@[reducible] def` to avoid
instance diamonds for `D = 1, 2`). -/
@[reducible] def gaussianCroftonSpace (D : ℕ) : CroftonSpace (Euc D) where
  Wall := Euc D × ℝ
  instMeas := inferInstance
  mu := eucDWallMu D
  side := eucDSide D
  cut_finite := eucD_cut_finite D

private lemma eucD_croftonWidth_eq_lintegral {D : ℕ} (I : Finset (Euc D)) (hne : I.Nonempty) :
    @croftonWidth (Euc D) (gaussianCroftonSpace D) I = (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi) *
      (∫⁻ g : Euc D, ENNReal.ofReal (eucDSpan I hne g) ∂(eucDGaussian D)).toReal := by
  unfold croftonWidth
  have hS_eq : @separatingWalls (Euc D) (gaussianCroftonSpace D) I =
      {w : Euc D × ℝ | (∃ x ∈ I, eucDSide D w x = false) ∧ (∃ y ∈ I, eucDSide D w y = true)} := rfl
  change (1 / 2 : ℝ) * (eucDWallMu D (@separatingWalls (Euc D) (gaussianCroftonSpace D) I)).toReal = _
  rw [hS_eq, eucD_measure_eq_lintegral I hne, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  ring

private lemma eucD_lintegral_abs_coord0 {D : ℕ} (hD : 0 < D) :
    (∫⁻ g : Euc D, ENNReal.ofReal |g ⟨0, hD⟩| ∂(eucDGaussian D)).toReal =
      Real.sqrt (2 / Real.pi) := by
  let i₀ : Fin D := ⟨0, hD⟩
  rw [lintegral_eucDGaussian_eq (by fun_prop) (fun g => abs_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coord_mul_gaussDensity D i₀)
    (ae_of_all _ fun g => mul_nonneg (abs_nonneg _) (gaussDensity_nonneg D g)),
    ENNReal.toReal_ofReal (integral_nonneg fun g => mul_nonneg (abs_nonneg _) (gaussDensity_nonneg D g)),
    integral_coord_mul_gaussDensity D i₀]

lemma eucD_dist_calib (D : ℕ) (x y : Euc D) :
    let : CroftonSpace (Euc D) := gaussianCroftonSpace D
    croftonDist x y = dist x y := by
  dsimp only
  classical
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hr0 | hr_pos
  · have hxy : x = y := dist_eq_zero.mp hr0.symm
    subst hxy
    rw [@croftonDist_self _ (gaussianCroftonSpace D), dist_self]
  · have hne_xy : x - y ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hr_pos)
    have hD : 0 < D := by
      by_contra h0
      have hD0 : D = 0 := by omega
      subst hD0
      apply hne_xy
      ext i
      exact Fin.elim0 i
    let I : Finset (Euc D) := {x, y}
    have hne : I.Nonempty := ⟨x, by simp [I]⟩
    have hI_eq : (let := Classical.propDecidable; ({x, y} : Finset (Euc D))) = I := by
      ext z; simp [I]
    have hspan_pair : ∀ g : Euc D, eucDSpan I hne g = |inner ℝ g (x - y)| := by
      intro g
      dsimp [eucDSpan]
      rw [inner_sub_right]
      have hsup : I.sup' hne (fun z => inner ℝ g z) = max (inner ℝ g x) (inner ℝ g y) := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun z hz => ?_
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le (Finset.le_sup' (fun z => inner ℝ g z) (by simp [I]))
            (Finset.le_sup' (fun z => inner ℝ g z) (by simp [I]))
      have hinf : I.inf' hne (fun z => inner ℝ g z) = min (inner ℝ g x) (inner ℝ g y) := by
        apply le_antisymm
        · exact le_min (Finset.inf'_le (fun z => inner ℝ g z) (by simp [I]))
            (Finset.inf'_le (fun z => inner ℝ g z) (by simp [I]))
        · refine Finset.le_inf' _ _ fun z hz => ?_
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact min_le_left _ _
          · exact min_le_right _ _
      rw [hsup, hinf, max_sub_min_eq_abs]
      exact abs_sub_comm _ _
    let u : Euc D := (dist x y)⁻¹ • (x - y)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← dist_eq_norm,
        inv_mul_cancel₀ hr_pos.ne']
    let i₀ : Fin D := ⟨0, hD⟩
    have hv_ortho : Orthonormal ℝ (({i₀} : Set (Fin D)).domRestrict fun _ : Fin D => u) := by
      rw [orthonormal_iff_ite]
      intro a b
      by_cases hab : a = b
      · subst hab; simp [hu_norm]
      · exact False.elim (hab (Subtype.ext (by simp [a.2.out, b.2.out])))
    have hcard : Module.finrank ℝ (Euc D) = Fintype.card (Fin D) := by simp
    obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : b i₀ = u := hb i₀ (Set.mem_singleton i₀)
    let Q : Euc D ≃ₗᵢ[ℝ] Euc D := b.repr
    have hinner_u : ∀ g : Euc D, inner ℝ g u = Q g i₀ := by
      intro g
      have hrep := b.repr_apply_apply g i₀
      change Q g i₀ = inner ℝ (b i₀) g at hrep
      rw [hrep, hb0, real_inner_comm]
    have hinner_xy : ∀ g : Euc D, |inner ℝ g (x - y)| = dist x y * |Q g i₀| := by
      intro g
      have hxy_u : x - y = (dist x y) • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      rw [hxy_u, inner_smul_right, abs_mul, abs_of_pos hr_pos, hinner_u]
    have hlint_eq :
        ∫⁻ g : Euc D, ENNReal.ofReal (eucDSpan I hne g) ∂(eucDGaussian D) =
          ENNReal.ofReal (dist x y) *
            ∫⁻ g : Euc D, ENNReal.ofReal |g i₀| ∂(eucDGaussian D) := by
      have h1 : ∀ g : Euc D, ENNReal.ofReal (eucDSpan I hne g) =
          ENNReal.ofReal (dist x y) * ENNReal.ofReal |Q g i₀| := fun g => by
        rw [hspan_pair g, hinner_xy g, ENNReal.ofReal_mul hr_pos.le]
      simp_rw [h1]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_eucDGaussian_comp_linearIsometryEquiv (Q := Q)
        (f := fun g : Euc D => |g i₀|)
        (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin D => ℝ) i₀)).measurable
        (fun _ => abs_nonneg _)
    unfold croftonDist
    rw [hI_eq, eucD_croftonWidth_eq_lintegral I hne, hlint_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr_pos.le, eucD_lintegral_abs_coord0 hD]
    have hpi : (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi) * (dist x y * Real.sqrt (2 / Real.pi)) =
        dist x y * ((1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 / Real.pi))) := by ring
    rw [hpi, ← Real.sqrt_mul (by positivity)]
    have hprod_pi : (2 * Real.pi) * (2 / Real.pi) = 4 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hprod_pi, hsq4]
    ring

lemma eucD_translate_inv (D : ℕ) (v : Euc D) (I : Finset (Euc D)) :
    let : CroftonSpace (Euc D) := gaussianCroftonSpace D
    croftonWidth (I.image (· + v)) = croftonWidth I := by
  dsimp only
  unfold croftonWidth
  congr 1
  have hside : ∀ w z, @CroftonSpace.side (Euc D) (gaussianCroftonSpace D) w z =
      eucDSide D w z := fun _ _ => rfl
  have hpre : @separatingWalls (Euc D) (gaussianCroftonSpace D) (I.image (· + v)) =
      (fun w : Euc D × ℝ => (w.1, w.2 - inner ℝ w.1 v)) ⁻¹'
        @separatingWalls (Euc D) (gaussianCroftonSpace D) I := by
    ext w
    simp only [Set.mem_preimage, separatingWalls, Finset.mem_image,
      hside, eucDSide, decide_eq_false_iff_not, decide_eq_true_eq, not_le]
    constructor
    · rintro ⟨⟨x', ⟨x, hx, rfl⟩, hlt⟩, ⟨y', ⟨y, hy, rfl⟩, hle⟩⟩
      rw [inner_add_right] at hlt hle
      exact ⟨⟨x, hx, by linarith⟩, ⟨y, hy, by linarith⟩⟩
    · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
      refine ⟨⟨x + v, ⟨x, hx, rfl⟩, ?_⟩, ⟨y + v, ⟨y, hy, rfl⟩, ?_⟩⟩ <;>
        rw [inner_add_right] <;> linarith
  change (eucDWallMu D (@separatingWalls (Euc D) (gaussianCroftonSpace D) (I.image (· + v)))).toReal =
    (eucDWallMu D (@separatingWalls (Euc D) (gaussianCroftonSpace D) I)).toReal
  rw [hpre]
  have hS_meas : MeasurableSet (@separatingWalls (Euc D) (gaussianCroftonSpace D) I) :=
    measurableSet_eucD_separatingWalls D I
  have hT_meas : MeasurableSet ((fun w : Euc D × ℝ => (w.1, w.2 - inner ℝ w.1 v)) ⁻¹'
      @separatingWalls (Euc D) (gaussianCroftonSpace D) I) :=
    hS_meas.preimage (by fun_prop)
  simp only [eucDWallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Measure.prod_apply hT_meas, Measure.prod_apply hS_meas]
  congr 2
  refine lintegral_congr fun g => ?_
  have hslice : Prod.mk g ⁻¹' ((fun w : Euc D × ℝ => (w.1, w.2 - inner ℝ w.1 v)) ⁻¹'
        @separatingWalls (Euc D) (gaussianCroftonSpace D) I) =
      (fun t => t + (-inner ℝ g v)) ⁻¹'
        (Prod.mk g ⁻¹' @separatingWalls (Euc D) (gaussianCroftonSpace D) I) := by
    ext t
    simp [sub_eq_add_neg]
  rw [hslice, measure_preimage_add_right]

lemma eucD_dilate_homog (D : ℕ) (c : ℝ) (hc : 0 ≤ c) (I : Finset (Euc D)) :
    let : CroftonSpace (Euc D) := gaussianCroftonSpace D
    croftonWidth (I.image (c • ·)) = c * croftonWidth I := by
  dsimp only
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hsub : I.image ((0 : ℝ) • ·) ⊆ ({0} : Finset (Euc D)) := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      simp
    have hle := @croftonWidth_mono _ (gaussianCroftonSpace D) _ _ hsub
    rw [@croftonWidth_singleton _ (gaussianCroftonSpace D) 0] at hle
    have hge := @croftonWidth_nonneg _ (gaussianCroftonSpace D) (I.image ((0 : ℝ) • ·))
    linarith
  · unfold croftonWidth
    have hside : ∀ w z, @CroftonSpace.side (Euc D) (gaussianCroftonSpace D) w z =
        eucDSide D w z := fun _ _ => rfl
    have hpre : @separatingWalls (Euc D) (gaussianCroftonSpace D) (I.image (c • ·)) =
        (fun w : Euc D × ℝ => (w.1, c⁻¹ * w.2)) ⁻¹'
          @separatingWalls (Euc D) (gaussianCroftonSpace D) I := by
      ext w
      simp only [Set.mem_preimage, separatingWalls, Finset.mem_image,
        hside, eucDSide, decide_eq_false_iff_not, decide_eq_true_eq, not_le]
      constructor
      · rintro ⟨⟨x', ⟨x, hx, rfl⟩, hlt⟩, ⟨y', ⟨y, hy, rfl⟩, hle⟩⟩
        rw [inner_smul_right] at hlt hle
        refine ⟨⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
        · rw [inv_mul_eq_div, div_lt_iff₀ hc_pos]; linarith
        · rw [inv_mul_eq_div, le_div_iff₀ hc_pos]; linarith
      · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
        refine ⟨⟨c • x, ⟨x, hx, rfl⟩, ?_⟩, ⟨c • y, ⟨y, hy, rfl⟩, ?_⟩⟩ <;>
          rw [inner_smul_right]
        · rw [inv_mul_eq_div, div_lt_iff₀ hc_pos] at hlt; linarith
        · rw [inv_mul_eq_div, le_div_iff₀ hc_pos] at hle; linarith
    have hS_meas : MeasurableSet (@separatingWalls (Euc D) (gaussianCroftonSpace D) I) :=
      measurableSet_eucD_separatingWalls D I
    have hT_meas : MeasurableSet ((fun w : Euc D × ℝ => (w.1, c⁻¹ * w.2)) ⁻¹'
        @separatingWalls (Euc D) (gaussianCroftonSpace D) I) :=
      hS_meas.preimage (by fun_prop)
    change (1 / 2 : ℝ) * (eucDWallMu D (@separatingWalls (Euc D) (gaussianCroftonSpace D) (I.image (c • ·)))).toReal =
      c * ((1 / 2 : ℝ) * (eucDWallMu D (@separatingWalls (Euc D) (gaussianCroftonSpace D) I)).toReal)
    rw [hpre]
    simp only [eucDWallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Measure.prod_apply hT_meas, Measure.prod_apply hS_meas]
    have hlint : ∫⁻ g : Euc D, volume (Prod.mk g ⁻¹' ((fun w : Euc D × ℝ => (w.1, c⁻¹ * w.2)) ⁻¹'
            @separatingWalls (Euc D) (gaussianCroftonSpace D) I))
          ∂(eucDGaussian D) =
        ENNReal.ofReal c * ∫⁻ g : Euc D,
          volume (Prod.mk g ⁻¹' @separatingWalls (Euc D) (gaussianCroftonSpace D) I) ∂(eucDGaussian D) := by
      have hslice : ∀ g : Euc D,
          volume (Prod.mk g ⁻¹' ((fun w : Euc D × ℝ => (w.1, c⁻¹ * w.2)) ⁻¹'
              @separatingWalls (Euc D) (gaussianCroftonSpace D) I)) =
            ENNReal.ofReal c *
              volume (Prod.mk g ⁻¹' @separatingWalls (Euc D) (gaussianCroftonSpace D) I) := by
        intro g
        have hset : Prod.mk g ⁻¹' ((fun w : Euc D × ℝ => (w.1, c⁻¹ * w.2)) ⁻¹'
              @separatingWalls (Euc D) (gaussianCroftonSpace D) I) =
            (fun t : ℝ => c⁻¹ * t) ⁻¹'
              (Prod.mk g ⁻¹' @separatingWalls (Euc D) (gaussianCroftonSpace D) I) := rfl
        rw [hset, Real.volume_preimage_mul_left (inv_ne_zero hc_pos.ne'), inv_inv, abs_of_pos hc_pos]
      simp_rw [hslice]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
    ring

/-- **Arbitrary-Dimension Calibrated Euclidean Crofton Structure (`D : ℕ`):**
Exposed as `@[reducible] def` (not a global `instance`) to avoid overlapping with the dedicated
1D/2D instances in `ATG/Geometry/EuclideanCrofton.lean`. Discharges
`[CalibratedEuclideanCrofton D]` in `BoxBoundaryContraction.lean` across every dimension `D : ℕ`. -/
@[reducible] def gaussianCalibratedEuclideanCrofton (D : ℕ) : CalibratedEuclideanCrofton D where
  toCroftonSpace := gaussianCroftonSpace D
  dist_calib := eucD_dist_calib D
  translate_inv := eucD_translate_inv D
  dilate_homog := eucD_dilate_homog D

/-- Canonical `3D` calibrated Euclidean Crofton instance on `ℝ³`. -/
instance instCalibratedEuclideanCrofton3 : CalibratedEuclideanCrofton 3 :=
  gaussianCalibratedEuclideanCrofton 3

/-!
## 4. Exact `D`-Box & `3D`-Box Crofton Widths (`∏ᵢ [0, aᵢ]`)
-/

/-- The `2^D` corner vertices of the axis-aligned box `∏ i : Fin D, [0, a i]` in `Euc D`. -/
def boxCornersD (D : ℕ) (a : Fin D → ℝ) : Finset (Euc D) :=
  Finset.univ.image fun mask : Fin D → Bool =>
    WithLp.toLp 2 (fun i => if mask i then a i else 0)

/-- The 8 corner vertices of `[0, a] × [0, b] × [0, c]` in `Euc 3`. -/
def boxCorners3 (a b c : ℝ) : Finset (Euc 3) :=
  boxCornersD 3 ![a, b, c]

/-- **Exact `D`-Box Crofton Width (`∏ᵢ [0, aᵢ]`):**
Under `gaussianCalibratedEuclideanCrofton D`, `croftonWidth (boxCornersD D a) = ∑ i, a i`. -/
theorem eucD_box_croftonWidth (D : ℕ) (a : Fin D → ℝ) (ha : ∀ i, 0 ≤ a i) :
    let : CalibratedEuclideanCrofton D := gaussianCalibratedEuclideanCrofton D
    croftonWidth (boxCornersD D a) = ∑ i : Fin D, a i := by
  dsimp only
  let I := boxCornersD D a
  have hne : I.Nonempty := ⟨WithLp.toLp 2 (fun _ => 0),
    Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩
  have hspan_box : ∀ g : Euc D, eucDSpan I hne g = ∑ i : Fin D, a i * |g i| := by
    intro g
    let posMask : Fin D → Bool := fun i => decide (0 ≤ g i)
    let negMask : Fin D → Bool := fun i => decide (g i < 0)
    let p_max : Euc D := WithLp.toLp 2 (fun i => if posMask i then a i else 0)
    let p_min : Euc D := WithLp.toLp 2 (fun i => if negMask i then a i else 0)
    have hpmax : p_max ∈ I := Finset.mem_image.mpr ⟨posMask, Finset.mem_univ _, rfl⟩
    have hpmin : p_min ∈ I := Finset.mem_image.mpr ⟨negMask, Finset.mem_univ _, rfl⟩
    have hpt_le : ∀ z ∈ I, inner ℝ g z ≤ inner ℝ g p_max := by
      intro z hz
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [p_max, posMask]
      by_cases hg : 0 ≤ g i <;> cases m i <;> simp [hg] <;>
        nlinarith [ha i]
    have hpt_ge : ∀ z ∈ I, inner ℝ g p_min ≤ inner ℝ g z := by
      intro z hz
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [p_min, negMask]
      by_cases hg : g i < 0 <;> cases m i <;> simp [hg] <;>
        nlinarith [ha i]
    have hsup : I.sup' hne (fun z => inner ℝ g z) = inner ℝ g p_max :=
      le_antisymm (Finset.sup'_le _ _ hpt_le) (Finset.le_sup' (fun z => inner ℝ g z) hpmax)
    have hinf : I.inf' hne (fun z => inner ℝ g z) = inner ℝ g p_min :=
      le_antisymm (Finset.inf'_le (fun z => inner ℝ g z) hpmin) (Finset.le_inf' _ _ hpt_ge)
    dsimp [eucDSpan]
    rw [hsup, hinf, ← inner_sub_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [p_max, p_min, posMask, negMask]
    by_cases hg : 0 ≤ g i
    · have hnot : ¬ (g i < 0) := by linarith
      simp [hg, hnot, abs_of_nonneg hg]
    · have hlt : g i < 0 := by linarith
      simp [hg, hlt, abs_of_neg hlt]
  have hcroft : @croftonWidth (Euc D) (gaussianCroftonSpace D) I =
      (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi) *
      (∫ g : Euc D, (∑ i : Fin D, a i * |g i|) * gaussDensity D g) := by
    rw [eucD_croftonWidth_eq_lintegral I hne]
    congr 1
    rw [lintegral_eucDGaussian_eq (continuous_eucDSpan I hne).measurable (eucDSpan_nonneg I hne)]
    simp_rw [hspan_box]
    have hint_sum : Integrable (fun g : Euc D => (∑ i : Fin D, a i * |g i|) * gaussDensity D g) volume := by
      simp_rw [Finset.sum_mul, mul_assoc]
      exact integrable_finsetSum Finset.univ fun i _ => (integrable_coord_mul_gaussDensity D i).const_mul (a i)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ fun g =>
      mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (abs_nonneg _)) (gaussDensity_nonneg D g)),
      ENNReal.toReal_ofReal (integral_nonneg fun g =>
        mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (abs_nonneg _)) (gaussDensity_nonneg D g))]
  change @croftonWidth (Euc D) (gaussianCroftonSpace D) I = _
  rw [hcroft]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun i _ => by
    simp_rw [mul_assoc]
    exact (integrable_coord_mul_gaussDensity D i).const_mul (a i)]
  have hcoord : ∀ i : Fin D, ∫ g : Euc D, a i * |g i| * gaussDensity D g =
      a i * Real.sqrt (2 / Real.pi) := fun i => by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_coord_mul_gaussDensity D i]
  simp_rw [hcoord, ← Finset.sum_mul]
  have hpi : (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi) * ((∑ i : Fin D, a i) * Real.sqrt (2 / Real.pi)) =
      (∑ i : Fin D, a i) * ((1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 / Real.pi))) := by ring
  rw [hpi, ← Real.sqrt_mul (by positivity)]
  have h4 : (2 * Real.pi) * (2 / Real.pi) = 4 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h4, hsq4]
  ring

/-- **3D Box Perimeter Law (`[0, a] × [0, b] × [0, c]`):**
Under `instCalibratedEuclideanCrofton3`, `croftonWidth (boxCorners3 a b c) = a + b + c`. -/
theorem euc3_box_croftonWidth (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    croftonWidth (boxCorners3 a b c) = a + b + c := by
  have hnonneg : ∀ i : Fin 3, 0 ≤ ![a, b, c] i := by
    intro i; fin_cases i <;> simpa using ‹_›
  have h := eucD_box_croftonWidth 3 ![a, b, c] hnonneg
  change croftonWidth (boxCorners3 a b c) = ∑ i : Fin 3, ![a, b, c] i at h
  rw [h, Fin.sum_univ_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

end ATG.Geometry
