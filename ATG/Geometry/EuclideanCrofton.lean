module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import ATG.Tier3.BoxBoundaryContraction

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ATG.Tier2 ATG.Tier3

namespace ATG.Geometry

/-!
## 1. Universal 3-Point Crofton Perimeter Identity
For any `CroftonSpace X` and three points `x₀, x₁, x₂ : X` whose half-space sets are
measurable, the Crofton width of the triple equals half the sum of the three pairwise
Crofton distances:
  `Δ({x₀, x₁, x₂}) = ½ (d_Δ(x₀, x₁) + d_Δ(x₁, x₂) + d_Δ(x₀, x₂))`.
This holds identically in flat `ℝ²` AND hyperbolic `ℍ²`.
-/

theorem croftonWidth_triple {X : Type*} [CroftonSpace X] (x₀ x₁ x₂ : X)
    (hmeas : ∀ x ∈ (letI := Classical.propDecidable; ({x₀, x₁, x₂} : Finset X)),
      MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false}) :
    letI := Classical.propDecidable
    croftonWidth ({x₀, x₁, x₂} : Finset X) =
      (1 / 2 : ℝ) * (croftonDist x₀ x₁ + croftonDist x₁ x₂ + croftonDist x₀ x₂) := by
  classical
  let U₀ : Set (CroftonSpace.Wall X) :=
    {w | CroftonSpace.side w x₀ ≠ CroftonSpace.side w x₁ ∧
         CroftonSpace.side w x₁ = CroftonSpace.side w x₂}
  let U₁ : Set (CroftonSpace.Wall X) :=
    {w | CroftonSpace.side w x₁ ≠ CroftonSpace.side w x₀ ∧
         CroftonSpace.side w x₀ = CroftonSpace.side w x₂}
  let U₂ : Set (CroftonSpace.Wall X) :=
    {w | CroftonSpace.side w x₂ ≠ CroftonSpace.side w x₀ ∧
         CroftonSpace.side w x₀ = CroftonSpace.side w x₁}
  have hm_false : ∀ x ∈ ({x₀, x₁, x₂} : Finset X),
      MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false} := hmeas
  have hm_true : ∀ x ∈ ({x₀, x₁, x₂} : Finset X),
      MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = true} := by
    intro x hx
    have hcomp : {w : CroftonSpace.Wall X | CroftonSpace.side w x = true} =
        ({w : CroftonSpace.Wall X | CroftonSpace.side w x = false})ᶜ := by
      ext w
      cases h1 : CroftonSpace.side w x <;> simp [h1]
    rw [hcomp]
    exact (hm_false x hx).compl
  have hm_eq : ∀ a b : X, a ∈ ({x₀, x₁, x₂} : Finset X) → b ∈ ({x₀, x₁, x₂} : Finset X) →
      MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w a = CroftonSpace.side w b} := by
    intro a b ha hb
    have hset : {w : CroftonSpace.Wall X | CroftonSpace.side w a = CroftonSpace.side w b} =
        ({w | CroftonSpace.side w a = false} ∩ {w | CroftonSpace.side w b = false}) ∪
        ({w | CroftonSpace.side w a = true} ∩ {w | CroftonSpace.side w b = true}) := by
      ext w
      cases h1 : CroftonSpace.side w a <;> cases h2 : CroftonSpace.side w b <;> simp [h1, h2]
    rw [hset]
    exact ((hm_false a ha).inter (hm_false b hb)).union ((hm_true a ha).inter (hm_true b hb))
  have hmU₀ : MeasurableSet U₀ :=
    (hm_eq x₀ x₁ (by simp) (by simp)).compl.inter (hm_eq x₁ x₂ (by simp) (by simp))
  have hmU₁ : MeasurableSet U₁ :=
    (hm_eq x₁ x₀ (by simp) (by simp)).compl.inter (hm_eq x₀ x₂ (by simp) (by simp))
  have hmU₂ : MeasurableSet U₂ :=
    (hm_eq x₂ x₀ (by simp) (by simp)).compl.inter (hm_eq x₀ x₁ (by simp) (by simp))
  have hdisj01 : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    intro w h0 h1
    cases h0' : CroftonSpace.side w x₀ <;> cases h1' : CroftonSpace.side w x₁ <;>
      cases h2' : CroftonSpace.side w x₂ <;> simp_all [U₀, U₁]
  have hdisj02 : Disjoint U₀ U₂ := by
    rw [Set.disjoint_left]
    intro w h0 h2
    cases h0' : CroftonSpace.side w x₀ <;> cases h1' : CroftonSpace.side w x₁ <;>
      cases h2' : CroftonSpace.side w x₂ <;> simp_all [U₀, U₂]
  have hdisj12 : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro w h1 h2
    cases h0' : CroftonSpace.side w x₀ <;> cases h1' : CroftonSpace.side w x₁ <;>
      cases h2' : CroftonSpace.side w x₂ <;> simp_all [U₁, U₂]
  have hU012 : separatingWalls ({x₀, x₁, x₂} : Finset X) = U₀ ∪ U₁ ∪ U₂ := by
    ext w
    simp only [separatingWalls, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert,
      Finset.mem_singleton, U₀, U₁, U₂]
    cases h0' : CroftonSpace.side w x₀ <;> cases h1' : CroftonSpace.side w x₁ <;>
      cases h2' : CroftonSpace.side w x₂ <;> simp [h0', h1', h2']
  have hU01 : separatingWalls ({x₀, x₁} : Finset X) = U₀ ∪ U₁ := by
    ext w
    simp only [separatingWalls, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert,
      Finset.mem_singleton, U₀, U₁]
    cases h0' : CroftonSpace.side w x₀ <;> cases h1' : CroftonSpace.side w x₁ <;>
      cases h2' : CroftonSpace.side w x₂ <;> simp [h0', h1']
  have hU12 : separatingWalls ({x₁, x₂} : Finset X) = U₁ ∪ U₂ := by
    ext w
    simp only [separatingWalls, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert,
      Finset.mem_singleton, U₁, U₂]
    cases h0' : CroftonSpace.side w x₀ <;> cases h1' : CroftonSpace.side w x₁ <;>
      cases h2' : CroftonSpace.side w x₂ <;> simp [h1', h2']
  have hU02 : separatingWalls ({x₀, x₂} : Finset X) = U₀ ∪ U₂ := by
    ext w
    simp only [separatingWalls, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert,
      Finset.mem_singleton, U₀, U₂]
    cases h0' : CroftonSpace.side w x₀ <;> cases h1' : CroftonSpace.side w x₁ <;>
      cases h2' : CroftonSpace.side w x₂ <;> simp [h0', h2']
  have hμ012 : CroftonSpace.mu (separatingWalls ({x₀, x₁, x₂} : Finset X)) =
      CroftonSpace.mu U₀ + CroftonSpace.mu U₁ + CroftonSpace.mu U₂ := by
    rw [hU012, measure_union (Disjoint.union_left hdisj02 hdisj12) hmU₂,
      measure_union hdisj01 hmU₁]
  have hμ01 : CroftonSpace.mu (separatingWalls ({x₀, x₁} : Finset X)) =
      CroftonSpace.mu U₀ + CroftonSpace.mu U₁ := by
    rw [hU01, measure_union hdisj01 hmU₁]
  have hμ12 : CroftonSpace.mu (separatingWalls ({x₁, x₂} : Finset X)) =
      CroftonSpace.mu U₁ + CroftonSpace.mu U₂ := by
    rw [hU12, measure_union hdisj12 hmU₂]
  have hμ02 : CroftonSpace.mu (separatingWalls ({x₀, x₂} : Finset X)) =
      CroftonSpace.mu U₀ + CroftonSpace.mu U₂ := by
    rw [hU02, measure_union hdisj02 hmU₂]
  have hfin012 : CroftonSpace.mu (separatingWalls ({x₀, x₁, x₂} : Finset X)) ≠ ⊤ :=
    (CroftonSpace.cut_finite ({x₀, x₁, x₂} : Finset X)).ne
  have hfinU₀ : CroftonSpace.mu U₀ ≠ ⊤ := by
    intro htop
    apply hfin012
    rw [hμ012, htop]
    simp
  have hfinU₁ : CroftonSpace.mu U₁ ≠ ⊤ := by
    intro htop
    apply hfin012
    rw [hμ012, htop]
    simp
  have hfinU₂ : CroftonSpace.mu U₂ ≠ ⊤ := by
    intro htop
    apply hfin012
    rw [hμ012, htop]
    simp
  have htr012 : (CroftonSpace.mu (separatingWalls ({x₀, x₁, x₂} : Finset X))).toReal =
      (CroftonSpace.mu U₀).toReal + (CroftonSpace.mu U₁).toReal + (CroftonSpace.mu U₂).toReal := by
    rw [hμ012, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfinU₀, hfinU₁⟩) hfinU₂,
      ENNReal.toReal_add hfinU₀ hfinU₁]
  have htr01 : (CroftonSpace.mu (separatingWalls ({x₀, x₁} : Finset X))).toReal =
      (CroftonSpace.mu U₀).toReal + (CroftonSpace.mu U₁).toReal := by
    rw [hμ01, ENNReal.toReal_add hfinU₀ hfinU₁]
  have htr12 : (CroftonSpace.mu (separatingWalls ({x₁, x₂} : Finset X))).toReal =
      (CroftonSpace.mu U₁).toReal + (CroftonSpace.mu U₂).toReal := by
    rw [hμ12, ENNReal.toReal_add hfinU₁ hfinU₂]
  have htr02 : (CroftonSpace.mu (separatingWalls ({x₀, x₂} : Finset X))).toReal =
      (CroftonSpace.mu U₀).toReal + (CroftonSpace.mu U₂).toReal := by
    rw [hμ02, ENNReal.toReal_add hfinU₀ hfinU₂]
  have hd01 : croftonDist x₀ x₁ =
      (1 / 2 : ℝ) * (CroftonSpace.mu (separatingWalls ({x₀, x₁} : Finset X))).toReal := rfl
  have hd12 : croftonDist x₁ x₂ =
      (1 / 2 : ℝ) * (CroftonSpace.mu (separatingWalls ({x₁, x₂} : Finset X))).toReal := rfl
  have hd02 : croftonDist x₀ x₂ =
      (1 / 2 : ℝ) * (CroftonSpace.mu (separatingWalls ({x₀, x₂} : Finset X))).toReal := rfl
  unfold croftonWidth
  rw [htr012, hd01, hd12, hd02, htr01, htr12, htr02]
  ring

/-!
## 2. Planar Kinematic Line Measure on `Euc 2 = EuclideanSpace ℝ (Fin 2)`
Walls are `(θ, t) ∈ [0, 2π) × ℝ`, with half-space `proj2 θ x ≤ t` where
`proj2 θ x = x 0 * cos θ + x 1 * sin θ`, and Crofton measure `½ dθ dt`.
-/

/-- Orthogonal projection of `x ∈ ℝ²` onto the unit direction `(cos θ, sin θ)`. -/
def proj2 (θ : ℝ) (x : Euc 2) : ℝ :=
  x 0 * Real.cos θ + x 1 * Real.sin θ

lemma proj2_add (θ : ℝ) (x v : Euc 2) :
    proj2 θ (x + v) = proj2 θ x + proj2 θ v := by
  simp only [proj2, PiLp.add_apply]
  ring

lemma proj2_sub (θ : ℝ) (x y : Euc 2) :
    proj2 θ (x - y) = proj2 θ x - proj2 θ y := by
  simp only [proj2, PiLp.sub_apply]
  ring

lemma proj2_smul (θ c : ℝ) (x : Euc 2) :
    proj2 θ (c • x) = c * proj2 θ x := by
  simp only [proj2, PiLp.smul_apply, smul_eq_mul]
  ring

lemma abs_proj2_le (θ : ℝ) (x : Euc 2) :
    |proj2 θ x| ≤ |x 0| + |x 1| := by
  unfold proj2
  calc
    |x 0 * Real.cos θ + x 1 * Real.sin θ|
        ≤ |x 0 * Real.cos θ| + |x 1 * Real.sin θ| := abs_add_le _ _
    _ = |x 0| * |Real.cos θ| + |x 1| * |Real.sin θ| := by rw [abs_mul, abs_mul]
    _ ≤ |x 0| * 1 + |x 1| * 1 := by
      gcongr
      · exact Real.abs_cos_le_one θ
      · exact Real.abs_sin_le_one θ
    _ = |x 0| + |x 1| := by ring

/-- Kinematic measure `½ dθ dt` on `ℝ × ℝ` restricted to `θ ∈ [0, 2π)`. -/
def euc2WallMu : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))).prod volume

/-- Side classification for wall `(θ, t)` and point `x ∈ ℝ²`: `true` iff `⟨u_θ, x⟩ ≤ t`. -/
def euc2Side (w : ℝ × ℝ) (x : Euc 2) : Bool :=
  decide (proj2 w.1 x ≤ w.2)

lemma continuous_proj2 (x : Euc 2) : Continuous (fun θ : ℝ => proj2 θ x) := by
  unfold proj2
  continuity

lemma measurableSet_euc2Side_false (x : Euc 2) :
    MeasurableSet {w : ℝ × ℝ | euc2Side w x = false} := by
  have hset : {w : ℝ × ℝ | euc2Side w x = false} = {w : ℝ × ℝ | w.2 < proj2 w.1 x} := by
    ext w
    simp [euc2Side]
  rw [hset]
  exact isOpen_lt continuous_snd ((continuous_proj2 x).comp continuous_fst) |>.measurableSet

lemma measurableSet_euc2Side_true (x : Euc 2) :
    MeasurableSet {w : ℝ × ℝ | euc2Side w x = true} := by
  have hset : {w : ℝ × ℝ | euc2Side w x = true} = {w : ℝ × ℝ | proj2 w.1 x ≤ w.2} := by
    ext w
    simp [euc2Side]
  rw [hset]
  exact isClosed_le ((continuous_proj2 x).comp continuous_fst) continuous_snd |>.measurableSet

lemma measurableSet_euc2_separatingWalls (I : Finset (Euc 2)) :
    MeasurableSet {w : ℝ × ℝ | (∃ x ∈ I, euc2Side w x = false) ∧ (∃ y ∈ I, euc2Side w y = true)} := by
  have hset :
      {w : ℝ × ℝ | (∃ x ∈ I, euc2Side w x = false) ∧ (∃ y ∈ I, euc2Side w y = true)} =
        (⋃ x ∈ I, {w : ℝ × ℝ | euc2Side w x = false}) ∩
        (⋃ y ∈ I, {w : ℝ × ℝ | euc2Side w y = true}) := by
    ext w
    simp
  rw [hset]
  exact (I.measurableSet_biUnion fun x _ => measurableSet_euc2Side_false x).inter
    (I.measurableSet_biUnion fun y _ => measurableSet_euc2Side_true y)

lemma euc2_cut_finite (I : Finset (Euc 2)) :
    euc2WallMu {w : ℝ × ℝ | (∃ x ∈ I, euc2Side w x = false) ∧ (∃ y ∈ I, euc2Side w y = true)} < ⊤ := by
  let R : ℝ := ∑ x ∈ I, (|x 0| + |x 1|)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun x _ => by positivity
  have hsub :
      {w : ℝ × ℝ | (∃ x ∈ I, euc2Side w x = false) ∧ (∃ y ∈ I, euc2Side w y = true)} ⊆
        Set.univ ×ˢ Set.Icc (-R) R := by
    rintro ⟨θ, t⟩ ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
    refine ⟨Set.mem_univ θ, ?_⟩
    have hx' : t < proj2 θ x := by simpa [euc2Side] using hxf
    have hy' : proj2 θ y ≤ t := by simpa [euc2Side] using hyt
    have hbx : |proj2 θ x| ≤ R :=
      (abs_proj2_le θ x).trans (Finset.single_le_sum (f := fun z : Euc 2 => |z 0| + |z 1|)
        (fun z _ => by positivity) hx)
    have hby : |proj2 θ y| ≤ R :=
      (abs_proj2_le θ y).trans (Finset.single_le_sum (f := fun z : Euc 2 => |z 0| + |z 1|)
        (fun z _ => by positivity) hy)
    have h1 := (abs_le.mp hbx).2
    have h2 := (abs_le.mp hby).1
    exact ⟨by linarith, by linarith⟩
  calc
    euc2WallMu {w : ℝ × ℝ | (∃ x ∈ I, euc2Side w x = false) ∧ (∃ y ∈ I, euc2Side w y = true)}
        ≤ euc2WallMu (Set.univ ×ˢ Set.Icc (-R) R) := measure_mono hsub
    _ = (1 / 2 : ℝ≥0∞) *
          ((volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) Set.univ * volume (Set.Icc (-R) R)) := by
      simp only [euc2WallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.prod_prod]
    _ < ⊤ := by
      rw [Measure.restrict_apply_univ, Real.volume_Ico, Real.volume_Icc]
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Key integral identity: `∫_{0}^{2π} |cos (θ - φ)| dθ = 4`. -/
lemma integral_abs_cos_sub (φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - φ)| = 4 := by
  have hper : Function.Periodic (fun θ => |Real.cos θ|) (2 * Real.pi) := by
    intro θ
    simp [Real.cos_add_two_pi]
  have hshift :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - φ)|) =
        ∫ θ in (0 - φ)..(2 * Real.pi - φ), |Real.cos θ| :=
    intervalIntegral.integral_comp_sub_right (fun θ => |Real.cos θ|) φ
  have hper_clean :
      (∫ θ in (-φ)..(-φ + 2 * Real.pi), |Real.cos θ|) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| := by
    simpa [zero_add] using hper.intervalIntegral_add_eq (-φ) 0
  rw [hshift, show 0 - φ = -φ by ring, show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring, hper_clean]
  have hint_cont : Continuous (fun θ : ℝ => |Real.cos θ|) := Real.continuous_cos.abs
  have hsplit1 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) +
        (∫ θ in (Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable _ _) (hint_cont.intervalIntegrable _ _)).symm
  have hsplit2 :
      (∫ θ in (Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) =
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) +
        (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable _ _) (hint_cont.intervalIntegrable _ _)).symm
  rw [hsplit1, hsplit2]
  have hI1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) = 1 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos]
    simp
  have hI2 : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) = 2 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) (fun θ => -Real.cos θ)
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hneg : Real.cos θ ≤ 0 := by
        have hmem : θ - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hc := Real.cos_nonneg_of_mem_Icc hmem
        rw [Real.cos_sub_pi] at hc
        linarith
      exact abs_of_nonpos hneg
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3, Real.sin_pi_div_two]
    ring
  have hI3 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) = 1 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos
        (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnn : 0 ≤ Real.cos θ := by
        have hmem : θ - 2 * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
        have hc := Real.cos_nonneg_of_mem_Icc hmem
        simpa [Real.cos_sub_two_pi] using hc
      exact abs_of_nonneg hnn
    rw [intervalIntegral.integral_congr heq, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3, Real.sin_two_pi]
    ring
  rw [hI1, hI2, hI3]
  norm_num

private lemma continuous_sup'_proj2 :
    ∀ (J : Finset (Euc 2)) (hJ : J.Nonempty), Continuous (fun θ : ℝ => J.sup' hJ (fun x => proj2 θ x)) := by
  intro J
  induction J using Finset.induction_on with
  | empty => intro hJ; exact absurd hJ Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro hJ
    by_cases hs : s.Nonempty
    · have heq : (fun θ : ℝ => (insert a s).sup' hJ (fun x => proj2 θ x)) =
          fun θ => max (proj2 θ a) (s.sup' hs (fun x => proj2 θ x)) := by
        ext θ
        exact Finset.sup'_insert hs (fun x => proj2 θ x)
      rw [heq]
      exact (continuous_proj2 a).sup (ih hs)
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hse
      simpa using continuous_proj2 a

private lemma continuous_inf'_proj2 :
    ∀ (J : Finset (Euc 2)) (hJ : J.Nonempty), Continuous (fun θ : ℝ => J.inf' hJ (fun x => proj2 θ x)) := by
  intro J
  induction J using Finset.induction_on with
  | empty => intro hJ; exact absurd hJ Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro hJ
    by_cases hs : s.Nonempty
    · have heq : (fun θ : ℝ => (insert a s).inf' hJ (fun x => proj2 θ x)) =
          fun θ => min (proj2 θ a) (s.inf' hs (fun x => proj2 θ x)) := by
        ext θ
        exact Finset.inf'_insert hs (fun x => proj2 θ x)
      rw [heq]
      exact (continuous_proj2 a).inf (ih hs)
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hse
      simpa using continuous_proj2 a

/-- Helper evaluating `euc2WallMu` on `separatingWalls I` as an interval integral over `θ ∈ [0, 2π]`. -/
private lemma euc2_measure_eq_integral (I : Finset (Euc 2)) (hne : I.Nonempty) :
    (euc2WallMu {w : ℝ × ℝ | (∃ x ∈ I, euc2Side w x = false) ∧ (∃ y ∈ I, euc2Side w y = true)}).toReal =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (I.sup' hne (fun x => proj2 θ x) - I.inf' hne (fun x => proj2 θ x)) := by
  let S_sep : Set (ℝ × ℝ) :=
    {w : ℝ × ℝ | (∃ x ∈ I, euc2Side w x = false) ∧ (∃ y ∈ I, euc2Side w y = true)}
  have hmeas : MeasurableSet S_sep := measurableSet_euc2_separatingWalls I
  let μθ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
  have hprod : (μθ.prod volume) S_sep = ∫⁻ θ, volume (Prod.mk θ ⁻¹' S_sep) ∂μθ :=
    Measure.prod_apply hmeas
  let span : ℝ → ℝ := fun θ =>
    I.sup' hne (fun x => proj2 θ x) - I.inf' hne (fun x => proj2 θ x)
  have hslice : ∀ θ : ℝ,
      volume (Prod.mk θ ⁻¹' S_sep) = ENNReal.ofReal (span θ) := by
    intro θ
    have hset : Prod.mk θ ⁻¹' S_sep =
        Set.Ico (I.inf' hne (fun x => proj2 θ x)) (I.sup' hne (fun x => proj2 θ x)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico, S_sep, euc2Side,
        decide_eq_false_iff_not, decide_eq_true_eq, not_le]
      constructor
      · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
        exact ⟨(Finset.inf'_le (fun z => proj2 θ z) hy).trans hle,
          hlt.trans_le (Finset.le_sup' (fun z => proj2 θ z) hx)⟩
      · rintro ⟨hinf, hsup⟩
        obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hne (fun z => proj2 θ z)
        obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hne (fun z => proj2 θ z)
        exact ⟨⟨x, hx, hxmax ▸ hsup⟩, ⟨y, hy, hymin ▸ hinf⟩⟩
    rw [hset, Real.volume_Ico]
  simp_rw [hslice] at hprod
  have hspan_cont : Continuous span :=
    (continuous_sup'_proj2 I hne).sub (continuous_inf'_proj2 I hne)
  have hspan_nn : ∀ θ, 0 ≤ span θ := by
    intro θ
    obtain ⟨x, hx⟩ := hne
    have h1 := Finset.inf'_le (fun z => proj2 θ z) hx
    have h2 := Finset.le_sup' (fun z => proj2 θ z) hx
    dsimp [span]
    linarith
  have hint_able : Integrable span μθ := by
    rw [show μθ = volume.restrict (Set.Ioc 0 (2 * Real.pi)) from
      Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Ioc]
    exact (hspan_cont.intervalIntegrable 0 (2 * Real.pi)).1
  have hlint : ∫⁻ θ, ENNReal.ofReal (span θ) ∂μθ = ENNReal.ofReal (∫ θ, span θ ∂μθ) :=
    (ofReal_integral_eq_lintegral_ofReal hint_able (ae_of_all _ hspan_nn)).symm
  have hint_eq : ∫ θ, span θ ∂μθ = ∫ θ in (0 : ℝ)..(2 * Real.pi), span θ := by
    rw [show μθ = volume.restrict (Set.Ioc 0 (2 * Real.pi)) from
      Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity)]
  rw [euc2WallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hprod, hlint, hint_eq]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
    rw [← hint_eq]
    exact integral_nonneg hspan_nn)]
  simp [span]

instance instCroftonSpaceEuc2 : CroftonSpace (Euc 2) where
  Wall := ℝ × ℝ
  instMeas := inferInstance
  mu := euc2WallMu
  side := euc2Side
  cut_finite := euc2_cut_finite

@[simp] private lemma euc2_side_eq (w : ℝ × ℝ) (x : Euc 2) :
    CroftonSpace.side w x = euc2Side w x := rfl

@[simp] private lemma euc2_mu_eq (s : Set (ℝ × ℝ)) :
    CroftonSpace.mu (X := Euc 2) s = euc2WallMu s := rfl

/-- **Euclidean Crofton Distance Calibration:**
`croftonDist x y = dist x y` for all `x, y ∈ ℝ²`. -/
theorem euc2_dist_calib (x y : Euc 2) :
    croftonDist x y = dist x y := by
  classical
  let I : Finset (Euc 2) := {x, y}
  have hne : I.Nonempty := ⟨x, by simp [I]⟩
  have hspan_pair : ∀ θ : ℝ,
      (I.sup' hne (fun z => proj2 θ z) - I.inf' hne (fun z => proj2 θ z)) = |proj2 θ (x - y)| := by
    intro θ
    rw [proj2_sub]
    have hsup : I.sup' hne (fun z => proj2 θ z) = max (proj2 θ x) (proj2 θ y) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z hz => ?_
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le (Finset.le_sup' (fun z => proj2 θ z) (by simp [I]))
          (Finset.le_sup' (fun z => proj2 θ z) (by simp [I]))
    have hinf : I.inf' hne (fun z => proj2 θ z) = min (proj2 θ x) (proj2 θ y) := by
      apply le_antisymm
      · exact le_min (Finset.inf'_le (fun z => proj2 θ z) (by simp [I]))
          (Finset.inf'_le (fun z => proj2 θ z) (by simp [I]))
      · refine Finset.le_inf' _ _ fun z hz => ?_
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
    rw [hsup, hinf, max_sub_min_eq_abs]
    exact abs_sub_comm _ _
  unfold croftonDist croftonWidth
  have hS_eq :
      separatingWalls (letI := Classical.propDecidable; ({x, y} : Finset (Euc 2))) =
        {w : ℝ × ℝ | (∃ z ∈ I, euc2Side w z = false) ∧ (∃ z ∈ I, euc2Side w z = true)} := by
    ext w
    simp [separatingWalls, I]
    rfl
  rw [hS_eq, euc2_mu_eq, euc2_measure_eq_integral I hne]
  simp_rw [hspan_pair]
  let dx : ℝ := x 0 - y 0
  let dy : ℝ := x 1 - y 1
  let r : ℝ := dist x y
  have hr_eq : r = Real.sqrt (dx ^ 2 + dy ^ 2) := by
    dsimp [r]
    rw [EuclideanSpace.dist_eq]
    simp [dx, dy, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hr0 | hr_pos
  · have hxy : x = y := dist_eq_zero.mp hr0.symm
    subst hxy
    simp [proj2]
  · have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsq : dx ^ 2 + dy ^ 2 = r ^ 2 := by
      rw [hr_eq, Real.sq_sqrt (by positivity)]
    have hc_abs : |dx / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      have : dx ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg dy]
      exact abs_le.mpr (by simpa [r] using abs_le_of_sq_le_sq' this hr_pos.le)
    let c : ℝ := dx / r
    let φ : ℝ := if 0 ≤ dy then Real.arccos c else -Real.arccos c
    have hcos_φ : r * Real.cos φ = dx := by
      have hc : Real.cos φ = c := by
        by_cases hdy : 0 ≤ dy
        · simp [φ, hdy]; exact Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
        · simp [φ, hdy]; exact Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
      rw [hc]
      dsimp [c]
      field_simp [hr_ne]
    have hsin_φ : r * Real.sin φ = dy := by
      have hsin_arc : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) :=
        Real.sin_arccos c
      have hsqrt_c : Real.sqrt (1 - c ^ 2) = |dy| / r := by
        have h1c : 1 - c ^ 2 = (dy / r) ^ 2 := by
          dsimp [c]
          field_simp [hr_ne]
          linarith [hsq]
        rw [h1c, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
      by_cases hdy : 0 ≤ dy
      · simp only [φ, hdy, ↓reduceIte, hsin_arc, hsqrt_c, abs_of_nonneg hdy]
        field_simp [hr_ne]
      · have hdy' : dy < 0 := lt_of_not_ge hdy
        simp only [φ, hdy, ↓reduceIte, Real.sin_neg, hsin_arc, hsqrt_c, abs_of_neg hdy']
        field_simp [hr_ne]
    have hproj_rw : ∀ θ : ℝ, |proj2 θ (x - y)| = r * |Real.cos (θ - φ)| := by
      intro θ
      have hp : proj2 θ (x - y) = r * Real.cos (θ - φ) := by
        simp only [proj2, PiLp.sub_apply]
        change dx * Real.cos θ + dy * Real.sin θ = r * Real.cos (θ - φ)
        rw [Real.cos_sub, ← hcos_φ, ← hsin_φ]
        ring
      rw [hp, abs_mul, abs_of_pos hr_pos]
    simp_rw [hproj_rw, intervalIntegral.integral_const_mul, integral_abs_cos_sub φ]
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (r * 4)) = r
    ring

/-- Canonical `CalibratedEuclideanCrofton 2` instance on `ℝ²` via planar kinematic line measure. -/
instance instCalibratedEuclideanCrofton2 : CalibratedEuclideanCrofton 2 where
  toCroftonSpace := instCroftonSpaceEuc2
  dist_calib := euc2_dist_calib
  translate_inv := by
    intro v I
    unfold croftonWidth
    congr 1
    let S_I : Set (ℝ × ℝ) := separatingWalls I
    let S_Iv : Set (ℝ × ℝ) := separatingWalls (I.image (· + v))
    have hmI : MeasurableSet S_I := measurableSet_euc2_separatingWalls I
    have hmIv : MeasurableSet S_Iv := measurableSet_euc2_separatingWalls (I.image (· + v))
    change (euc2WallMu S_Iv).toReal = (euc2WallMu S_I).toReal
    congr 1
    simp only [euc2WallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Measure.prod_apply hmIv, Measure.prod_apply hmI]
    refine lintegral_congr_ae (ae_of_all _ fun θ => ?_)
    have hslice : Prod.mk θ ⁻¹' S_Iv = (fun t => t + (-proj2 θ v)) ⁻¹' (Prod.mk θ ⁻¹' S_I) := by
      ext t
      simp only [Set.mem_preimage, S_Iv, S_I, separatingWalls, euc2_side_eq,
        Finset.mem_image, euc2Side, decide_eq_false_iff_not,
        decide_eq_true_eq, not_le]
      constructor
      · rintro ⟨⟨x', ⟨x, hx, rfl⟩, hlt⟩, ⟨y', ⟨y, hy, rfl⟩, hle⟩⟩
        rw [proj2_add] at hlt hle
        exact ⟨⟨x, hx, by linarith⟩, ⟨y, hy, by linarith⟩⟩
      · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
        refine ⟨⟨x + v, ⟨x, hx, rfl⟩, ?_⟩, ⟨y + v, ⟨y, hy, rfl⟩, ?_⟩⟩ <;> rw [proj2_add] <;> linarith
    dsimp only
    rw [hslice, measure_preimage_add_right]
  dilate_homog := by
    intro c hc I
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hsub : I.image ((0 : ℝ) • ·) ⊆ ({0} : Finset (Euc 2)) := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        simp
      have hle := croftonWidth_mono hsub
      rw [croftonWidth_singleton] at hle
      have hge := croftonWidth_nonneg (I.image ((0 : ℝ) • ·))
      linarith
    · unfold croftonWidth
      let S_I : Set (ℝ × ℝ) := separatingWalls I
      let S_Ic : Set (ℝ × ℝ) := separatingWalls (I.image (c • ·))
      have hmI : MeasurableSet S_I := measurableSet_euc2_separatingWalls I
      have hmIc : MeasurableSet S_Ic := measurableSet_euc2_separatingWalls (I.image (c • ·))
      have hmeas_eq : euc2WallMu S_Ic = ENNReal.ofReal c * euc2WallMu S_I := by
        simp only [euc2WallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm (ENNReal.ofReal c) (1 / 2 : ℝ≥0∞) _]
        congr 1
        rw [Measure.prod_apply hmIc, Measure.prod_apply hmI]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
        refine lintegral_congr_ae (ae_of_all _ fun θ => ?_)
        have hslice : Prod.mk θ ⁻¹' S_Ic = (fun t => c⁻¹ * t) ⁻¹' (Prod.mk θ ⁻¹' S_I) := by
          ext t
          simp only [Set.mem_preimage, S_Ic, S_I, separatingWalls, euc2_side_eq,
            Finset.mem_image, euc2Side, decide_eq_false_iff_not,
            decide_eq_true_eq, not_le]
          constructor
          · rintro ⟨⟨x', ⟨x, hx, rfl⟩, hlt⟩, ⟨y', ⟨y, hy, rfl⟩, hle⟩⟩
            rw [proj2_smul] at hlt hle
            refine ⟨⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
            · rw [inv_mul_eq_div, div_lt_iff₀ hc_pos]; linarith
            · rw [inv_mul_eq_div, le_div_iff₀ hc_pos]; linarith
          · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
            refine ⟨⟨c • x, ⟨x, hx, rfl⟩, ?_⟩, ⟨c • y, ⟨y, hy, rfl⟩, ?_⟩⟩ <;> rw [proj2_smul]
            · rw [inv_mul_eq_div, div_lt_iff₀ hc_pos] at hlt; linarith
            · rw [inv_mul_eq_div, le_div_iff₀ hc_pos] at hle; linarith
        dsimp only
        rw [hslice, Real.volume_preimage_mul_left (inv_ne_zero hc_pos.ne'),
          inv_inv, abs_of_pos hc_pos]
      change (1 / 2 : ℝ) * (euc2WallMu S_Ic).toReal = c * ((1 / 2 : ℝ) * (euc2WallMu S_I).toReal)
      rw [hmeas_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
      ring

/-!
## 3. Concrete Geometric Corollaries on `ℝ²`
-/

/-- On `ℝ²`, any equilateral triangle of side `L` has Crofton width `(3 / 2) * L`. -/
theorem euc2_equilateral_croftonWidth (p₀ p₁ p₂ : Euc 2) (L : ℝ)
    (hequil : dist p₀ p₁ = L ∧ dist p₁ p₂ = L ∧ dist p₀ p₂ = L) :
    letI := Classical.propDecidable
    croftonWidth ({p₀, p₁, p₂} : Finset (Euc 2)) = (3 / 2 : ℝ) * L := by
  classical
  have htriple := croftonWidth_triple (X := Euc 2) p₀ p₁ p₂
    (fun x _ => measurableSet_euc2Side_false x)
  rw [htriple, CalibratedEuclideanCrofton.dist_calib, CalibratedEuclideanCrofton.dist_calib,
    CalibratedEuclideanCrofton.dist_calib, hequil.1, hequil.2.1, hequil.2.2]
  ring

/-- Helper: `∫_{0}^{2π} |sin θ| dθ = 4`. -/
lemma integral_abs_sin :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ| = 4 := by
  have heq : ∀ θ : ℝ, |Real.sin θ| = |Real.cos (θ - Real.pi / 2)| := by
    intro θ
    rw [Real.cos_sub_pi_div_two]
  simp_rw [heq]
  exact integral_abs_cos_sub (Real.pi / 2)

/-- On `ℝ²`, the axis-aligned rectangle `{0, (a,0), (0,b), (a,b)}` (`a, b ≥ 0`)
has Crofton width `a + b` (half its perimeter `2(a + b)`). -/
theorem euc2_rect_croftonWidth (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let p00 : Euc 2 := WithLp.toLp 2 ![0, 0]
    let p10 : Euc 2 := WithLp.toLp 2 ![a, 0]
    let p01 : Euc 2 := WithLp.toLp 2 ![0, b]
    let p11 : Euc 2 := WithLp.toLp 2 ![a, b]
    letI := Classical.propDecidable
    croftonWidth ({p00, p10, p01, p11} : Finset (Euc 2)) = a + b := by
  classical
  let p00 : Euc 2 := WithLp.toLp 2 ![0, 0]
  let p10 : Euc 2 := WithLp.toLp 2 ![a, 0]
  let p01 : Euc 2 := WithLp.toLp 2 ![0, b]
  let p11 : Euc 2 := WithLp.toLp 2 ![a, b]
  let I : Finset (Euc 2) := {p00, p10, p01, p11}
  have hne : I.Nonempty := ⟨p00, by simp [I]⟩
  have hp00 : ∀ θ, proj2 θ p00 = 0 := fun θ => by simp [proj2, p00]
  have hp10 : ∀ θ, proj2 θ p10 = a * Real.cos θ := fun θ => by simp [proj2, p10]
  have hp01 : ∀ θ, proj2 θ p01 = b * Real.sin θ := fun θ => by simp [proj2, p01]
  have hp11 : ∀ θ, proj2 θ p11 = a * Real.cos θ + b * Real.sin θ := fun θ => by simp [proj2, p11]
  have hspan : ∀ θ : ℝ,
      I.sup' hne (fun x => proj2 θ x) - I.inf' hne (fun x => proj2 θ x) =
        a * |Real.cos θ| + b * |Real.sin θ| := by
    intro θ
    have hsup : I.sup' hne (fun x => proj2 θ x) =
        max (proj2 θ p00) (max (proj2 θ p10) (max (proj2 θ p01) (proj2 θ p11))) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z hz => ?_
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact le_max_left _ _
        · exact le_max_of_le_right (le_max_left _ _)
        · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      · exact max_le (Finset.le_sup' (fun x => proj2 θ x) (by simp [I]))
          (max_le (Finset.le_sup' (fun x => proj2 θ x) (by simp [I]))
            (max_le (Finset.le_sup' (fun x => proj2 θ x) (by simp [I]))
              (Finset.le_sup' (fun x => proj2 θ x) (by simp [I]))))
    have hinf : I.inf' hne (fun x => proj2 θ x) =
        min (proj2 θ p00) (min (proj2 θ p10) (min (proj2 θ p01) (proj2 θ p11))) := by
      apply le_antisymm
      · exact le_min (Finset.inf'_le (fun x => proj2 θ x) (by simp [I]))
          (le_min (Finset.inf'_le (fun x => proj2 θ x) (by simp [I]))
            (le_min (Finset.inf'_le (fun x => proj2 θ x) (by simp [I]))
              (Finset.inf'_le (fun x => proj2 θ x) (by simp [I]))))
      · refine Finset.le_inf' _ _ fun z hz => ?_
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hsup, hinf, hp00, hp10, hp01, hp11]
    rcases le_total 0 (Real.cos θ) with hc | hc <;>
      rcases le_total 0 (Real.sin θ) with hs | hs
    · have h1 : 0 ≤ a * Real.cos θ := mul_nonneg ha hc
      have h2 : 0 ≤ b * Real.sin θ := mul_nonneg hb hs
      rw [abs_of_nonneg hc, abs_of_nonneg hs]
      have hmax : max 0 (max (a * Real.cos θ) (max (b * Real.sin θ) (a * Real.cos θ + b * Real.sin θ))) =
          a * Real.cos θ + b * Real.sin θ :=
        le_antisymm (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) le_rfl)))
          (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
      have hmin : min 0 (min (a * Real.cos θ) (min (b * Real.sin θ) (a * Real.cos θ + b * Real.sin θ))) = 0 :=
        le_antisymm (min_le_left _ _) (le_min le_rfl (le_min h1 (le_min h2 (by linarith))))
      rw [hmax, hmin]
      ring
    · have h1 : 0 ≤ a * Real.cos θ := mul_nonneg ha hc
      have h2 : b * Real.sin θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hs
      rw [abs_of_nonneg hc, abs_of_nonpos hs]
      have hmax : max 0 (max (a * Real.cos θ) (max (b * Real.sin θ) (a * Real.cos θ + b * Real.sin θ))) =
          a * Real.cos θ :=
        le_antisymm (max_le h1 (max_le le_rfl (max_le (by linarith) (by linarith))))
          (le_max_of_le_right (le_max_left _ _))
      have hmin : min 0 (min (a * Real.cos θ) (min (b * Real.sin θ) (a * Real.cos θ + b * Real.sin θ))) =
          b * Real.sin θ :=
        le_antisymm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (le_min h2 (le_min (by linarith) (le_min le_rfl (by linarith))))
      rw [hmax, hmin]
      ring
    · have h1 : a * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hc
      have h2 : 0 ≤ b * Real.sin θ := mul_nonneg hb hs
      rw [abs_of_nonpos hc, abs_of_nonneg hs]
      have hmax : max 0 (max (a * Real.cos θ) (max (b * Real.sin θ) (a * Real.cos θ + b * Real.sin θ))) =
          b * Real.sin θ :=
        le_antisymm (max_le h2 (max_le (by linarith) (max_le le_rfl (by linarith))))
          (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      have hmin : min 0 (min (a * Real.cos θ) (min (b * Real.sin θ) (a * Real.cos θ + b * Real.sin θ))) =
          a * Real.cos θ :=
        le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
          (le_min h1 (le_min le_rfl (le_min (by linarith) (by linarith))))
      rw [hmax, hmin]
      ring
    · have h1 : a * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hc
      have h2 : b * Real.sin θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hs
      rw [abs_of_nonpos hc, abs_of_nonpos hs]
      have hmax : max 0 (max (a * Real.cos θ) (max (b * Real.sin θ) (a * Real.cos θ + b * Real.sin θ))) = 0 :=
        le_antisymm (max_le le_rfl (max_le h1 (max_le h2 (by linarith)))) (le_max_left _ _)
      have hmin : min 0 (min (a * Real.cos θ) (min (b * Real.sin θ) (a * Real.cos θ + b * Real.sin θ))) =
          a * Real.cos θ + b * Real.sin θ :=
        le_antisymm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          (le_min (by linarith) (le_min (by linarith) (le_min (by linarith) le_rfl)))
      rw [hmax, hmin]
      ring
  dsimp only
  unfold croftonWidth
  have hS_eq :
      separatingWalls (letI := Classical.propDecidable; ({p00, p10, p01, p11} : Finset (Euc 2))) =
        {w : ℝ × ℝ | (∃ x ∈ I, euc2Side w x = false) ∧ (∃ y ∈ I, euc2Side w y = true)} := by
    ext w
    simp [separatingWalls, I]
    rfl
  rw [hS_eq]
  change (1 / 2 : ℝ) * (euc2WallMu _).toReal = a + b
  rw [euc2_measure_eq_integral I hne]
  simp_rw [hspan]
  have hint_c : IntervalIntegrable (fun θ => a * |Real.cos θ|) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos.abs).intervalIntegrable _ _
  have hint_s : IntervalIntegrable (fun θ => b * |Real.sin θ|) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_sin.abs).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_c hint_s, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_abs_sin]
  have hcos0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
    simpa using integral_abs_cos_sub 0
  rw [hcos0]
  ring

/-!
## 4. Calibrated 1D Euclidean Crofton Space (`D = 1`)
Walls on `ℝ` are thresholds `t : ℝ`, with half-space `x 0 ≤ t` and scaled Lebesgue measure
`euc1WallMu = 2 • volume` so `croftonWidth I = max I - min I` and `croftonDist x y = dist x y`.
-/

/-- 1D kinematic wall measure `2 dt` on `ℝ`. -/
def euc1WallMu : Measure ℝ :=
  (2 : ℝ≥0∞) • volume

/-- Side classification for threshold `t : ℝ` and point `x : Euc 1`: `true` iff `x 0 ≤ t`. -/
def euc1Side (t : ℝ) (x : Euc 1) : Bool :=
  decide (x 0 ≤ t)

lemma measurableSet_euc1Side_false (x : Euc 1) :
    MeasurableSet {t : ℝ | euc1Side t x = false} := by
  have hset : {t : ℝ | euc1Side t x = false} = Set.Iio (x 0) := by
    ext t
    simp [euc1Side, Set.mem_Iio]
  rw [hset]
  exact measurableSet_Iio

lemma measurableSet_euc1Side_true (x : Euc 1) :
    MeasurableSet {t : ℝ | euc1Side t x = true} := by
  have hset : {t : ℝ | euc1Side t x = true} = Set.Ici (x 0) := by
    ext t
    simp [euc1Side, Set.mem_Ici]
  rw [hset]
  exact measurableSet_Ici

lemma euc1_separatingWalls_eq_Ico (I : Finset (Euc 1)) (hne : I.Nonempty) :
    {t : ℝ | (∃ x ∈ I, euc1Side t x = false) ∧ (∃ y ∈ I, euc1Side t y = true)} =
      Set.Ico (I.inf' hne (fun x => x 0)) (I.sup' hne (fun x => x 0)) := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, euc1Side, decide_eq_false_iff_not,
    decide_eq_true_eq, not_le]
  constructor
  · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
    exact ⟨(Finset.inf'_le (fun z => z 0) hy).trans hle,
      hlt.trans_le (Finset.le_sup' (fun z => z 0) hx)⟩
  · rintro ⟨hinf, hsup⟩
    obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hne (fun z => z 0)
    obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hne (fun z => z 0)
    exact ⟨⟨x, hx, hxmax ▸ hsup⟩, ⟨y, hy, hymin ▸ hinf⟩⟩

lemma euc1_cut_finite (I : Finset (Euc 1)) :
    euc1WallMu {t : ℝ | (∃ x ∈ I, euc1Side t x = false) ∧ (∃ y ∈ I, euc1Side t y = true)} < ⊤ := by
  by_cases hne : I.Nonempty
  · rw [euc1_separatingWalls_eq_Ico I hne]
    simp only [euc1WallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.volume_Ico]
    exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst he
    simp [euc1WallMu]

instance instCroftonSpaceEuc1 : CroftonSpace (Euc 1) where
  Wall := ℝ
  instMeas := inferInstance
  mu := euc1WallMu
  side := euc1Side
  cut_finite := euc1_cut_finite

@[simp] private lemma euc1_side_eq (t : ℝ) (x : Euc 1) :
    CroftonSpace.side t x = euc1Side t x := rfl

@[simp] private lemma euc1_mu_eq (s : Set ℝ) :
    CroftonSpace.mu (X := Euc 1) s = euc1WallMu s := rfl

/-- Exact 1D Crofton span: `croftonWidth I = max I - min I` for any nonempty `I : Finset (Euc 1)`. -/
theorem euc1_croftonWidth_eq_span (I : Finset (Euc 1)) (hne : I.Nonempty) :
    croftonWidth I = I.sup' hne (fun x => x 0) - I.inf' hne (fun x => x 0) := by
  unfold croftonWidth
  have hS_eq :
      separatingWalls I =
        {t : ℝ | (∃ x ∈ I, euc1Side t x = false) ∧ (∃ y ∈ I, euc1Side t y = true)} := rfl
  rw [hS_eq, euc1_mu_eq, euc1_separatingWalls_eq_Ico I hne]
  simp only [euc1WallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.volume_Ico]
  have hle : I.inf' hne (fun x => x 0) ≤ I.sup' hne (fun x => x 0) := by
    obtain ⟨x, hx⟩ := hne
    exact (Finset.inf'_le (fun z => z 0) hx).trans (Finset.le_sup' (fun z => z 0) hx)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  norm_num
  ring

/-- **1D Euclidean Crofton Distance Calibration:** `croftonDist x y = dist x y` for all `x, y ∈ ℝ¹`. -/
theorem euc1_dist_calib (x y : Euc 1) :
    croftonDist x y = dist x y := by
  classical
  let I : Finset (Euc 1) := {x, y}
  have hne : I.Nonempty := ⟨x, by simp [I]⟩
  have hspan_I := euc1_croftonWidth_eq_span I hne
  have hI_eq : (letI := Classical.propDecidable; ({x, y} : Finset (Euc 1))) = I := by
    ext z; simp [I]
  unfold croftonDist
  rw [hI_eq, hspan_I]
  have hsup : I.sup' hne (fun z => z 0) = max (x 0) (y 0) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun z hz => ?_
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have hxI : x ∈ I := Finset.mem_insert_self x {y}
      have hyI : y ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      exact max_le (Finset.le_sup' (fun z : Euc 1 => z 0) hxI)
        (Finset.le_sup' (fun z : Euc 1 => z 0) hyI)
  have hinf : I.inf' hne (fun z => z 0) = min (x 0) (y 0) := by
    apply le_antisymm
    · have hxI : x ∈ I := Finset.mem_insert_self x {y}
      have hyI : y ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      exact le_min (Finset.inf'_le (fun z : Euc 1 => z 0) hxI)
        (Finset.inf'_le (fun z : Euc 1 => z 0) hyI)
    · refine Finset.le_inf' _ _ fun z hz => ?_
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  have hdist : dist x y = |x 0 - y 0| := by
    rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hsup, hinf, hdist, max_sub_min_eq_abs]
  exact abs_sub_comm _ _

/-- Canonical `CalibratedEuclideanCrofton 1` instance on `ℝ¹`. -/
instance instCalibratedEuclideanCrofton1 : CalibratedEuclideanCrofton 1 where
  toCroftonSpace := instCroftonSpaceEuc1
  dist_calib := euc1_dist_calib
  translate_inv := by
    intro v I
    unfold croftonWidth
    congr 1
    let S_I : Set ℝ := separatingWalls I
    let S_Iv : Set ℝ := separatingWalls (I.image (· + v))
    have hpre : S_Iv = (fun t => t + (-v 0)) ⁻¹' S_I := by
      ext t
      simp only [Set.mem_preimage, S_Iv, S_I, separatingWalls, euc1_side_eq,
        Finset.mem_image, euc1Side, decide_eq_false_iff_not, decide_eq_true_eq, not_le]
      constructor
      · rintro ⟨⟨x', ⟨x, hx, rfl⟩, hlt⟩, ⟨y', ⟨y, hy, rfl⟩, hle⟩⟩
        simp only [PiLp.add_apply] at hlt hle
        exact ⟨⟨x, hx, by linarith⟩, ⟨y, hy, by linarith⟩⟩
      · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
        refine ⟨⟨x + v, ⟨x, hx, rfl⟩, ?_⟩, ⟨y + v, ⟨y, hy, rfl⟩, ?_⟩⟩ <;>
          simp only [PiLp.add_apply] <;> linarith
    change (euc1WallMu S_Iv).toReal = (euc1WallMu S_I).toReal
    rw [hpre]
    simp only [euc1WallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_preimage_add_right]
  dilate_homog := by
    intro c hc I
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hsub : I.image ((0 : ℝ) • ·) ⊆ ({0} : Finset (Euc 1)) := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        simp
      have hle := croftonWidth_mono hsub
      rw [croftonWidth_singleton] at hle
      have hge := croftonWidth_nonneg (I.image ((0 : ℝ) • ·))
      linarith
    · unfold croftonWidth
      let S_I : Set ℝ := separatingWalls I
      let S_Ic : Set ℝ := separatingWalls (I.image (c • ·))
      have hpre : S_Ic = (fun t => c⁻¹ * t) ⁻¹' S_I := by
        ext t
        simp only [Set.mem_preimage, S_Ic, S_I, separatingWalls, euc1_side_eq,
          Finset.mem_image, euc1Side, decide_eq_false_iff_not, decide_eq_true_eq, not_le]
        constructor
        · rintro ⟨⟨x', ⟨x, hx, rfl⟩, hlt⟩, ⟨y', ⟨y, hy, rfl⟩, hle⟩⟩
          simp only [PiLp.smul_apply, smul_eq_mul] at hlt hle
          refine ⟨⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
          · rw [inv_mul_eq_div, div_lt_iff₀ hc_pos]; linarith
          · rw [inv_mul_eq_div, le_div_iff₀ hc_pos]; linarith
        · rintro ⟨⟨x, hx, hlt⟩, ⟨y, hy, hle⟩⟩
          refine ⟨⟨c • x, ⟨x, hx, rfl⟩, ?_⟩, ⟨c • y, ⟨y, hy, rfl⟩, ?_⟩⟩ <;>
            simp only [PiLp.smul_apply, smul_eq_mul]
          · rw [inv_mul_eq_div, div_lt_iff₀ hc_pos] at hlt; linarith
          · rw [inv_mul_eq_div, le_div_iff₀ hc_pos] at hle; linarith
      have hmeas_eq : euc1WallMu S_Ic = ENNReal.ofReal c * euc1WallMu S_I := by
        rw [hpre]
        simp only [euc1WallMu, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Real.volume_preimage_mul_left (inv_ne_zero hc_pos.ne'), inv_inv, abs_of_pos hc_pos]
        ring
      change (1 / 2 : ℝ) * (euc1WallMu S_Ic).toReal = c * ((1 / 2 : ℝ) * (euc1WallMu S_I).toReal)
      rw [hmeas_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
      ring

end ATG.Geometry
