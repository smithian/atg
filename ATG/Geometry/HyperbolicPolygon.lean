import ATG.Geometry.HyperbolicCrofton
import ATG.Geometry.HyperbolicQuad
import ATG.Tier2.CroftonPlacedTensors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Convex `k`-Gon Crofton Perimeter Law & `k`-Party Hyperbolic Curvature Gap

This module generalizes `ATG.Geometry.HyperbolicQuad` (`k = 4`) to arbitrary `k`-gons (`k ≥ 3`):
1. `croftonWidth_convex_polygon`: On ANY `CroftonSpace X`, whenever the measure of walls cutting
   `≠ 2` cyclic boundary edges of `p : Fin k → X` is zero,
   `Δ(image p) = ½ ∑_{i=0}^{k-1} d_C(p i, p (i + 1 mod k))`.
2. `hyp_horocycle_polygon_nonConvexWalls_empty` & `hyp_horocycle_polygon_croftonWidth`:
   On `UpperHalfPlane` (`ℍ`), any sorted horocyclic `k`-gon has `nonConvexPolygonWalls = ∅`.
3. `littleCWK` & `cwk_softRank_le`: `k`-party Coppersmith–Winograd spectral upper bound vs. `k`-GHZ.
4. `flat_vs_hyp_kgon_steiner_ratio`, `γ_hyp_ideal_sub_one_eq`, `γ_flat_sub_one_le`, and
   `cw5_hyperbolic_ideal_at_3121`: cubic `O(k⁻³)` vs. linear `O(k⁻¹)` Steiner excess scaling and
   exact pentagon crossover certification at `k = 5, d* = 3121`.
-/

noncomputable section
open scoped BigOperators ENNReal
open Classical MeasureTheory ATG.Tier2 UpperHalfPlane

namespace ATG.Geometry

/-!
## 1. Universal Convex `k`-Gon Crofton Perimeter Law
-/

/-- Cyclic successor `i + 1 (mod k)` on `Fin k`. -/
def cyclicNext (k : ℕ) (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic edges `i → (i + 1) mod k` separated by wall `w`. -/
def cutCycleEdges {X : Type*} [CroftonSpace X] {k : ℕ} (hk : 0 < k)
    (p : Fin k → X) (w : CroftonSpace.Wall X) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k =>
    CroftonSpace.side w (p i) ≠ CroftonSpace.side w (p (cyclicNext k hk i))

/-- Separating walls of `Finset.univ.image p` that cut a number of cyclic edges different from `2`
(i.e. non-convex / multi-crossing walls cutting `≥ 4` cyclic edges). -/
def nonConvexPolygonWalls {X : Type*} [CroftonSpace X] {k : ℕ} (hk : 0 < k)
    (p : Fin k → X) : Set (CroftonSpace.Wall X) :=
  {w | w ∈ separatingWalls (Finset.univ.image p) ∧ (cutCycleEdges hk p w).card ≠ 2}

private lemma measurableSet_separatingWalls_fin {X : Type*} [CroftonSpace X]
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

/-- **Universal Convex `k`-Gon Perimeter Theorem (`k ≥ 3`):**
On any `CroftonSpace X`, whenever `mu (nonConvexPolygonWalls hk p) = 0`, the Crofton width
of `Finset.univ.image p` equals half the cyclic perimeter around `p`. -/
theorem croftonWidth_convex_polygon {X : Type*} [CroftonSpace X]
    {k : ℕ} (hk : 3 ≤ k) (p : Fin k → X)
    (hmeas : ∀ i : Fin k, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (p i) = false})
    (hconv : CroftonSpace.mu (nonConvexPolygonWalls (by omega) p) = 0) :
    croftonWidth (Finset.univ.image p) =
      (1 / 2 : ℝ) * ∑ i : Fin k, croftonDist (p i) (p (cyclicNext k (by omega) i)) := by
  have hk_pos : 0 < k := by omega
  let μ : Measure (CroftonSpace.Wall X) := CroftonSpace.mu
  let S : Set (CroftonSpace.Wall X) := separatingWalls (Finset.univ.image p)
  let E : Fin k → Set (CroftonSpace.Wall X) := fun i =>
    separatingWalls ({p i, p (cyclicNext k hk_pos i)} : Finset X)
  have hm_img : ∀ x ∈ Finset.univ.image p,
      MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false} := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hmeas i
  have hmS : MeasurableSet S := measurableSet_separatingWalls_fin _ hm_img
  have hmE : ∀ i : Fin k, MeasurableSet (E i) := fun i =>
    measurableSet_separatingWalls_fin _ fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hmeas _
  have hmem_E : ∀ (i : Fin k) (w : CroftonSpace.Wall X),
      w ∈ E i ↔ i ∈ cutCycleEdges hk_pos p w := by
    intro i w
    simp only [E, cutCycleEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      separatingWalls, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · intro hne
      cases h1 : CroftonSpace.side w (p i) <;>
        cases h2 : CroftonSpace.side w (p (cyclicNext k hk_pos i))
      · rw [h1, h2] at hne; exact absurd rfl hne
      · exact ⟨⟨p i, Or.inl rfl, h1⟩, ⟨p (cyclicNext k hk_pos i), Or.inr rfl, h2⟩⟩
      · exact ⟨⟨p (cyclicNext k hk_pos i), Or.inr rfl, h2⟩, ⟨p i, Or.inl rfl, h1⟩⟩
      · rw [h1, h2] at hne; exact absurd rfl hne
  have hpt : ∀ w ∉ nonConvexPolygonWalls hk_pos p,
      (2 : ℝ≥0∞) * S.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w =
        ∑ i : Fin k, (E i).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w := by
    intro w hw
    have hsum_card : (∑ i : Fin k, (E i).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w) =
        ((cutCycleEdges hk_pos p w).card : ℝ≥0∞) := by
      have hterm : ∀ i : Fin k, (E i).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w =
          if i ∈ cutCycleEdges hk_pos p w then 1 else 0 := fun i => by
        by_cases hi : i ∈ cutCycleEdges hk_pos p w
        · rw [Set.indicator_of_mem ((hmem_E i w).mpr hi), if_pos hi]; rfl
        · rw [Set.indicator_of_notMem (fun hc => hi ((hmem_E i w).mp hc)), if_neg hi]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_card]
    by_cases hwS : w ∈ S
    · have hcard : (cutCycleEdges hk_pos p w).card = 2 := by
        by_contra hne
        exact hw ⟨hwS, hne⟩
      rw [Set.indicator_of_mem hwS, Pi.one_apply, mul_one, hcard]
      norm_num
    · have hzero : ∀ i : Fin k, i ∉ cutCycleEdges hk_pos p w := fun i hi => by
        have hE : w ∈ E i := (hmem_E i w).mpr hi
        apply hwS
        rcases hE with ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        refine ⟨⟨x, ?_, hxf⟩, ⟨y, ?_, hyt⟩⟩
        · rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem p (Finset.mem_univ _)
        · rcases hy with rfl | rfl <;> exact Finset.mem_image_of_mem p (Finset.mem_univ _)
      have hcard0 : (cutCycleEdges hk_pos p w).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => by
          simpa [cutCycleEdges] using hzero i)
      rw [Set.indicator_of_notMem hwS, mul_zero, hcard0]
      simp
  have hae : (fun w => (2 : ℝ≥0∞) * S.indicator 1 w) =ᵐ[μ]
      (fun w => ∑ i : Fin k, (E i).indicator 1 w) := by
    change ∀ᵐ w ∂μ, (2 : ℝ≥0∞) * S.indicator 1 w = ∑ i : Fin k, (E i).indicator 1 w
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) hconv
    by_contra hc
    exact hw (hpt w hc)
  have hint := lintegral_congr_ae hae
  have hL : ∫⁻ w, (2 : ℝ≥0∞) * S.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w ∂μ =
      (2 : ℝ≥0∞) * μ S := by
    rw [lintegral_const_mul _ (measurable_one.indicator hmS), lintegral_indicator_one hmS]
  have hlint_sum : ∀ s : Finset (Fin k),
      ∫⁻ w, (∑ i ∈ s, (E i).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w) ∂μ =
        ∑ i ∈ s, ∫⁻ w, (E i).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      simp_rw [Finset.sum_insert has]
      have hma : Measurable (fun w => (E a).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w) :=
        measurable_one.indicator (hmE a)
      rw [lintegral_add_left hma, ih]
  have hR : ∫⁻ w, (∑ i : Fin k, (E i).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w) ∂μ =
      ∑ i : Fin k, μ (E i) := by
    rw [hlint_sum]
    exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hmE i)
  rw [hL, hR] at hint
  have hfinS : μ S ≠ ⊤ := (CroftonSpace.cut_finite (Finset.univ.image p)).ne
  have hfinE : ∀ i ∈ (Finset.univ : Finset (Fin k)), μ (E i) ≠ ⊤ := fun i _ =>
    (CroftonSpace.cut_finite ({p i, p (cyclicNext k hk_pos i)} : Finset X)).ne
  have hreal := congrArg ENNReal.toReal hint
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum hfinE] at hreal
  norm_num at hreal
  unfold croftonDist croftonWidth
  change (1 / 2 : ℝ) * (μ S).toReal =
    (1 / 2 : ℝ) * ∑ i : Fin k, (1 / 2 : ℝ) * (μ (E i)).toReal
  rw [← Finset.mul_sum]
  linarith

/-!
## 2. Hyperbolic Horocyclic `k`-Gon Non-Crossing Witness on `UpperHalfPlane`
-/

/-- On `UpperHalfPlane` (`ℍ`), any `k`-gon (`3 ≤ k`) ordered strictly along a horocycle
`(p i).im = y` with `StrictMono (fun i => (p i).re)` has NO multi-crossing walls
(`nonConvexPolygonWalls hk p = ∅`). -/
theorem hyp_horocycle_polygon_nonConvexWalls_empty
    {k : ℕ} (hk : 3 ≤ k) (p : Fin k → UpperHalfPlane) (y : ℝ)
    (him : ∀ i : Fin k, (p i).im = y)
    (hre : StrictMono (fun i : Fin k => (p i).re)) :
    nonConvexPolygonWalls (by omega) p = ∅ := by
  have hk_pos : 0 < k := by omega
  ext w
  simp only [nonConvexPolygonWalls, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hwS
  rcases w with ⟨u, v⟩
  let T : Finset (Fin k) := Finset.univ.filter fun i : Fin k => hypSide (u, v) (p i) = true
  have hTne : T.Nonempty := by
    rcases hwS with ⟨_, ⟨_, hi, hyt⟩⟩
    rcases Finset.mem_image.mp hi with ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt⟩⟩
  have hTnu : T ≠ Finset.univ := by
    intro hTu
    rcases hwS with ⟨⟨_, hi, hxf⟩, _⟩
    rcases Finset.mem_image.mp hi with ⟨i, _, rfl⟩
    have hiT : i ∈ T := hTu.symm ▸ Finset.mem_univ i
    have hxt : hypSide (u, v) (p i) = true := (Finset.mem_filter.mp hiT).2
    change hypSide (u, v) (p i) = false at hxf
    rw [hxf] at hxt
    exact Bool.false_ne_true hxt
  have hconv_idx : ∀ i j l : Fin k, i ≤ j → j ≤ l → i ∈ T → l ∈ T → j ∈ T := by
    intro i j l hij hjl hiT hlT
    have hi_in : inSemicircle (u, v) (p i) := (hypSide_eq_true _ _).mp (Finset.mem_filter.mp hiT).2
    have hl_in : inSemicircle (u, v) (p l) := (hypSide_eq_true _ _).mp (Finset.mem_filter.mp hlT).2
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact hiT
    rcases eq_or_lt_of_le hjl with rfl | hjl_lt
    · exact hlT
    have hxi_lt_j : (p i).re < (p j).re := hre hij_lt
    have hxj_lt_l : (p j).re < (p l).re := hre hjl_lt
    have hxi_lt_l : (p i).re < (p l).re := hxi_lt_j.trans hxj_lt_l
    have hpoly : ((p l).re - (p i).re) *
          (((p j).re - u) * ((p j).re - v) + y ^ 2) =
        ((p l).re - (p j).re) * (((p i).re - u) * ((p i).re - v) + y ^ 2) +
        ((p j).re - (p i).re) * (((p l).re - u) * ((p l).re - v) + y ^ 2) -
        ((p l).re - (p j).re) * ((p j).re - (p i).re) * ((p l).re - (p i).re) := by
      ring
    have hQi : ((p i).re - u) * ((p i).re - v) + y ^ 2 < 0 := by rw [← him i]; exact hi_in.2
    have hQl : ((p l).re - u) * ((p l).re - v) + y ^ 2 < 0 := by rw [← him l]; exact hl_in.2
    have h1 : 0 < (p l).re - (p j).re := sub_pos.mpr hxj_lt_l
    have h2 : 0 < (p j).re - (p i).re := sub_pos.mpr hxi_lt_j
    have h3 : 0 < (p l).re - (p i).re := sub_pos.mpr hxi_lt_l
    have hprod_pos : 0 < ((p l).re - (p j).re) * ((p j).re - (p i).re) * ((p l).re - (p i).re) :=
      mul_pos (mul_pos h1 h2) h3
    have t1 : ((p l).re - (p j).re) * (((p i).re - u) * ((p i).re - v) + y ^ 2) < 0 :=
      mul_neg_of_pos_of_neg h1 hQi
    have t2 : ((p j).re - (p i).re) * (((p l).re - u) * ((p l).re - v) + y ^ 2) < 0 :=
      mul_neg_of_pos_of_neg h2 hQl
    have hrhs_neg : ((p l).re - (p i).re) * (((p j).re - u) * ((p j).re - v) + y ^ 2) < 0 := by
      linarith [hpoly, t1, t2, hprod_pos]
    have hQj : ((p j).re - u) * ((p j).re - v) + y ^ 2 < 0 := by
      by_contra h
      push_neg at h
      linarith [mul_nonneg h3.le h]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hypSide_eq_true _ _).mpr ⟨hi_in.1, ?_⟩⟩
    rw [him j]
    exact hQj
  let a : Fin k := T.min' hTne
  let b : Fin k := T.max' hTne
  have haT : a ∈ T := T.min'_mem hTne
  have hbT : b ∈ T := T.max'_mem hTne
  have hT_iff : ∀ i : Fin k, i ∈ T ↔ a.val ≤ i.val ∧ i.val ≤ b.val := by
    intro i
    constructor
    · intro hiT
      exact ⟨T.min'_le i hiT, T.le_max' i hiT⟩
    · rintro ⟨hai, hib⟩
      exact hconv_idx a i b hai hib haT hbT
  have hmem_T_iff : ∀ i : Fin k,
      (CroftonSpace.side (X := UpperHalfPlane) (u, v) (p i) = true) ↔
        (a.val ≤ i.val ∧ i.val ≤ b.val) := fun i => by
    change hypSide (u, v) (p i) = true ↔ _
    rw [← hT_iff i, Finset.mem_filter]
    simp
  have hnot_full : ¬ (a.val = 0 ∧ b.val = k - 1) := by
    rintro ⟨ha0, hbk⟩
    apply hTnu
    ext i
    simp only [Finset.mem_univ, iff_true, hT_iff]
    omega
  have hside_ne_iff : ∀ i j : Fin k,
      (CroftonSpace.side (X := UpperHalfPlane) (u, v) (p i) ≠
        CroftonSpace.side (X := UpperHalfPlane) (u, v) (p j)) ↔ (i ∈ T ↔ j ∉ T) := by
    intro i j
    have hi : i ∈ T ↔ CroftonSpace.side (X := UpperHalfPlane) (u, v) (p i) = true := by
      simp [T]
    have hj : j ∈ T ↔ CroftonSpace.side (X := UpperHalfPlane) (u, v) (p j) = true := by
      simp [T]
    rw [hi, hj]
    cases CroftonSpace.side (X := UpperHalfPlane) (u, v) (p i) <;>
      cases CroftonSpace.side (X := UpperHalfPlane) (u, v) (p j) <;> decide
  by_cases ha0 : a.val = 0
  · have hbk : b.val < k - 1 := by omega
    let endK : Fin k := ⟨k - 1, by omega⟩
    have hne_end : endK ≠ b := fun h => by
      have hv := congrArg Fin.val h
      dsimp [endK] at hv
      omega
    have hset : cutCycleEdges hk_pos p (u, v) = {endK, b} := by
      ext i
      simp only [cutCycleEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, hside_ne_iff, hT_iff]
      dsimp only [cyclicNext, endK]
      by_cases hi_last : i.val = k - 1
      · have hmod : (i.val + 1) % k = 0 := by
          rw [hi_last, show k - 1 + 1 = k by omega, Nat.mod_self]
        rw [hmod]
        have hi_eq : i = endK := Fin.ext hi_last
        simp [hi_eq, ha0, hbk]
        omega
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hi_ne_end : i ≠ endK := fun h => hi_last (congrArg Fin.val h)
        constructor
        · intro h
          have hib : i.val = b.val := by omega
          exact Or.inr (Fin.ext hib)
        · rintro (rfl | rfl)
          · exact absurd rfl hi_ne_end
          · omega
    rw [hset, Finset.card_pair hne_end]
    simp
  · let aPred : Fin k := ⟨a.val - 1, by omega⟩
    have ha_le_b : a.val ≤ b.val := T.min'_le b hbT
    have hne_ab : aPred ≠ b := fun h => by
      have hv := congrArg Fin.val h
      dsimp [aPred] at hv
      omega
    have hset : cutCycleEdges hk_pos p (u, v) = {aPred, b} := by
      ext i
      simp only [cutCycleEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, hside_ne_iff, hT_iff]
      dsimp only [cyclicNext, aPred]
      by_cases hi_last : i.val = k - 1
      · have hmod : (i.val + 1) % k = 0 := by
          rw [hi_last, show k - 1 + 1 = k by omega, Nat.mod_self]
        rw [hmod]
        have hi_ne_a : i ≠ aPred := fun h => by
          have hv := congrArg Fin.val h
          dsimp [aPred] at hv
          omega
        by_cases hbk : b.val = k - 1
        · have hi_eq_b : i = b := Fin.ext (hi_last.trans hbk.symm)
          simp [hi_eq_b, hi_last, hbk, ha0, ha_le_b]
          omega
        · have hi_ne_b : i ≠ b := fun h => hbk ((congrArg Fin.val h).symm.trans hi_last)
          simp [hi_ne_a, hi_ne_b, hi_last, ha0]
          omega
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        constructor
        · intro h
          by_cases hia : i.val = a.val - 1
          · exact Or.inl (Fin.ext hia)
          · have hib : i.val = b.val := by omega
            exact Or.inr (Fin.ext hib)
        · rintro (rfl | rfl)
          · dsimp [aPred]; omega
          · omega
    rw [hset, Finset.card_pair hne_ab]
    simp

/-- Concrete hyperbolic horocyclic `k`-gon perimeter identity (`3 ≤ k`). -/
theorem hyp_horocycle_polygon_croftonWidth
    {k : ℕ} (hk : 3 ≤ k) (p : Fin k → UpperHalfPlane) (y : ℝ)
    (him : ∀ i : Fin k, (p i).im = y)
    (hre : StrictMono (fun i : Fin k => (p i).re)) :
    croftonWidth (Finset.univ.image p) =
      (1 / 2 : ℝ) * ∑ i : Fin k, croftonDist (p i) (p (cyclicNext k (by omega) i)) :=
  croftonWidth_convex_polygon hk p (fun i => measurableSet_hypSide_false (p i))
    (by rw [hyp_horocycle_polygon_nonConvexWalls_empty hk p y him hre]; simp)

/-!
## 3. `k`-Party Coppersmith–Winograd Tensor & General `O(k⁻³)` vs. `O(k⁻¹)` Scaling
-/

/-- Single vertex-pinned `(k - 1)`-way shared-index block of `littleCWK k d` on `Fin k`. -/
def cwkBlock (k d : ℕ) (m : Fin k) : PlacedTensor ℂ (Fin k) (fun _ => d) :=
  fun idx =>
    if (idx m).val = 0 ∧ ∃ v : ℕ, 0 < v ∧ ∀ s : Fin k, s ≠ m → (idx s).val = v
    then 1 else 0

/-- The `k`-party little Coppersmith–Winograd tensor `U_{k, d}` on `Fin k`:
sum over all `m : Fin k` of `(k - 1)`-way shared indices of dimension `d - 1` pinned to `0` at `m`. -/
def littleCWK (k d : ℕ) : PlacedTensor ℂ (Fin k) (fun _ => d) :=
  fun idx => ∑ m : Fin k, cwkBlock k d m idx

private abbrev singleBlockProfile (k d : ℕ) (m : Fin k) : BondProfile (Fin k) :=
  fun x => if x ∈ Finset.univ.erase m then d - 1 else 1

private def singleBlockMatrix {k : ℕ} (d : ℕ) (_hd : 2 ≤ d) (m : Fin k) (x : Fin k) :
    Matrix (Fin d) (Fin (singleBlockProfile k d m x)) ℂ :=
  if _hx : x = m then
    Matrix.of fun r _ => if r.val = 0 then 1 else 0
  else
    Matrix.of fun r c => if r.val = c.val + 1 then 1 else 0

private lemma restrict_singleBlockMatrix {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (hd : 2 ≤ d) (m : Fin k) :
    PlacedTensor.restrict (singleBlockMatrix d hd m)
        (PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1)) =
      cwkBlock k d m := by
  classical
  ext idx
  simp only [PlacedTensor.restrict, PlacedTensor.sharedIndex, cwkBlock]
  have hn_m : singleBlockProfile k d m m = 1 := by simp [singleBlockProfile]
  have hn_ne : ∀ x : Fin k, x ≠ m → singleBlockProfile k d m x = d - 1 := fun x hx => by
    simp [singleBlockProfile, hx]
  by_cases hm0 : (idx m).val = 0 ∧ ∃ v : ℕ, 0 < v ∧ ∀ s : Fin k, s ≠ m → (idx s).val = v
  · rw [if_pos hm0]
    rcases hm0 with ⟨hm_zero, v, hv_pos, hv_all⟩
    have hv_lt : v < d := by
      have hne0 : (⟨0, by omega⟩ : Fin k) ≠ m ∨ (⟨1, by omega⟩ : Fin k) ≠ m := by
        by_cases h0m : (⟨0, by omega⟩ : Fin k) = m
        · right; intro h; have hv := congrArg Fin.val (h.trans h0m.symm); norm_num at hv
        · left; exact h0m
      rcases hne0 with h | h
      · have hlt : (idx ⟨0, by omega⟩).val < d := (idx ⟨0, by omega⟩).isLt
        rw [hv_all _ h] at hlt
        exact hlt
      · have hlt : (idx ⟨1, by omega⟩).val < d := (idx ⟨1, by omega⟩).isLt
        rw [hv_all _ h] at hlt
        exact hlt
    have hvd1 : v - 1 < d - 1 := by omega
    let i₀ : (x : Fin k) → Fin (singleBlockProfile k d m x) := fun x =>
      if hx : x = m then ⟨0, by simp only [hx, hn_m]; exact zero_lt_one⟩
      else ⟨v - 1, by simp only [hn_ne x hx]; exact hvd1⟩
    have hi0_val : ∀ x : Fin k, x ≠ m → (i₀ x).val = v - 1 := fun x hx => by
      simp [i₀, hx]
    rw [Finset.sum_eq_single i₀]
    · have hprod1 : (∏ x : Fin k, singleBlockMatrix d hd m x (idx x) (i₀ x)) = 1 := by
        refine Finset.prod_eq_one fun x _ => ?_
        by_cases hxm : x = m
        · subst hxm
          simp [singleBlockMatrix, hm_zero]
        · simp only [singleBlockMatrix, dif_neg hxm, Matrix.of_apply, hi0_val x hxm]
          rw [if_pos (by rw [hv_all x hxm]; omega)]
      have hsi1 : (∑ t : Fin (d - 1),
          if ∀ x : Fin k, x ∈ Finset.univ.erase m → (i₀ x).val = t.val then (1 : ℂ) else 0) = 1 := by
        let t₀ : Fin (d - 1) := ⟨v - 1, hvd1⟩
        rw [Finset.sum_eq_single t₀]
        · rw [if_pos]
          intro x hx
          exact hi0_val x (Finset.mem_erase.mp hx).1
        · intro t _ ht
          rw [if_neg]
          intro hall
          apply ht
          have hex : ∃ x : Fin k, x ≠ m := by
            by_cases hm0' : m = ⟨0, by omega⟩
            · exact ⟨⟨1, by omega⟩, by intro h; have hv := congrArg Fin.val (h.trans hm0'); norm_num at hv⟩
            · exact ⟨⟨0, by omega⟩, Ne.symm hm0'⟩
          obtain ⟨x₀, hx₀⟩ := hex
          have hxv := hall x₀ (Finset.mem_erase.mpr ⟨hx₀, Finset.mem_univ _⟩)
          rw [hi0_val x₀ hx₀] at hxv
          exact Fin.ext hxv.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simpa [hprod1] using hsi1
    · intro i _ hi_ne
      by_cases hsi : (∑ t : Fin (d - 1),
          if ∀ x : Fin k, x ∈ Finset.univ.erase m → (i x).val = t.val then (1 : ℂ) else 0) = 0
      · simpa using Or.inr hsi
      · have hex_t : ∃ t : Fin (d - 1), ∀ x : Fin k, x ≠ m → (i x).val = t.val := by
          by_contra hnone
          apply hsi
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [if_neg]
          intro hall
          exact hnone ⟨t, fun x hx => hall x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)⟩
        obtain ⟨t, ht⟩ := hex_t
        have hdiff : ∃ x₀ : Fin k, x₀ ≠ m ∧ i x₀ ≠ i₀ x₀ := by
          by_contra hno
          apply hi_ne
          ext x
          by_cases hxm : x = m
          · subst hxm
            have h1 := (i x).isLt
            have h2 := (i₀ x).isLt
            simp only [hn_m] at h1 h2
            omega
          · by_contra hne_x
            exact hno ⟨x, hxm, fun heq => hne_x (congrArg Fin.val heq)⟩
        obtain ⟨x₀, hx₀, hx₀_ne⟩ := hdiff
        have hfac0 : singleBlockMatrix d hd m x₀ (idx x₀) (i x₀) = 0 := by
          simp only [singleBlockMatrix, dif_neg hx₀, Matrix.of_apply]
          rw [if_neg]
          intro heq
          apply hx₀_ne
          apply Fin.ext
          rw [hi0_val x₀ hx₀, hv_all x₀ hx₀] at *
          omega
        have hprod0 : (∏ x : Fin k, singleBlockMatrix d hd m x (idx x) (i x)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ x₀) hfac0
        rw [hprod0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg hm0]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hprod : (∏ x : Fin k, singleBlockMatrix d hd m x (idx x) (i x)) = 0
    · rw [hprod, zero_mul]
    · have hall_fac : ∀ x : Fin k, singleBlockMatrix d hd m x (idx x) (i x) ≠ 0 := fun x h =>
        hprod (Finset.prod_eq_zero (Finset.mem_univ x) h)
      have hm_idx0 : (idx m).val = 0 := by
        have hfm := hall_fac m
        simp only [singleBlockMatrix, dif_pos rfl, Matrix.of_apply] at hfm
        by_contra hnz
        exact hfm (if_neg hnz)
      have hall_succ : ∀ x : Fin k, x ≠ m → (idx x).val = (i x).val + 1 := fun x hx => by
        have hfx := hall_fac x
        simp only [singleBlockMatrix, dif_neg hx, Matrix.of_apply] at hfx
        by_contra hne
        exact hfx (if_neg hne)
      have hsi0 : (∑ t : Fin (d - 1),
          if ∀ x : Fin k, x ∈ Finset.univ.erase m → (i x).val = t.val then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [if_neg]
        intro hall_t
        apply hm0
        refine ⟨hm_idx0, t.val + 1, Nat.succ_pos _, fun s hs => ?_⟩
        rw [hall_succ s hs, hall_t s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩)]
      simpa using Or.inr hsi0

private def cwkTowerProfile {k : ℕ} (d : ℕ) : List (Fin k) → BondProfile (Fin k)
  | [] => fun _ => 1
  | [m] => singleBlockProfile k d m
  | m :: m' :: ms => fun x =>
      singleBlockProfile k d m x + cwkTowerProfile d (m' :: ms) x

private def cwkTowerTensor {k : ℕ} (d : ℕ) :
    (L : List (Fin k)) → PlacedTensor ℂ (Fin k) (cwkTowerProfile d L)
  | [] => fun _ => 0
  | [m] => PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1)
  | m :: m' :: ms =>
      PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1))
        (cwkTowerTensor d (m' :: ms))

private lemma exists_restrict_cwkTowerTensor {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (hd : 2 ≤ d) :
    ∀ L : List (Fin k), L ≠ [] →
      ∃ f : ∀ x : Fin k, Matrix (Fin d) (Fin (cwkTowerProfile d L x)) ℂ,
        PlacedTensor.restrict f (cwkTowerTensor d L) =
          fun idx => (L.map (fun m => cwkBlock k d m idx)).sum := by
  have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons m ms ih =>
    intro _
    cases ms with
    | nil =>
      refine ⟨singleBlockMatrix d hd m, ?_⟩
      ext idx
      simp only [cwkTowerTensor, cwkTowerProfile, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      exact congrFun (restrict_singleBlockMatrix hk d hd m) idx
    | cons m' ms' =>
      obtain ⟨f_tail, hf_tail⟩ := ih (List.cons_ne_nil m' ms')
      let f_head := singleBlockMatrix d hd m
      let f_comb : ∀ x : Fin k,
          Matrix (Fin d) (Fin (cwkTowerProfile d (m :: m' :: ms') x)) ℂ := fun x r c =>
        if h : c.val < singleBlockProfile k d m x then
          f_head x r ⟨c.val, h⟩
        else
          f_tail x r ⟨c.val - singleBlockProfile k d m x, by
            have hc := c.isLt
            dsimp [cwkTowerProfile] at hc
            omega⟩
      refine ⟨f_comb, ?_⟩
      ext idx
      let f_comb' : ∀ x : Fin k,
          Matrix (Fin d) (Fin (singleBlockProfile k d m x + cwkTowerProfile d (m' :: ms') x)) ℂ :=
        f_comb
      change PlacedTensor.restrict f_comb'
          (PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1))
            (cwkTowerTensor d (m' :: ms'))) idx = _
      rw [restrict_dsum f_comb' (PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1))
        (cwkTowerTensor d (m' :: ms')) idx]
      have hL_eq : PlacedTensor.restrict
          (fun x r c => f_comb' x r ⟨c.val, Nat.lt_add_right _ c.isLt⟩)
          (PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1)) idx =
          cwkBlock k d m idx := by
        have hfL : (fun x r c => f_comb' x r ⟨c.val, Nat.lt_add_right _ c.isLt⟩) = f_head := by
          ext x r c
          dsimp only [f_comb', f_comb]
          rw [dif_pos c.isLt]
        rw [hfL, restrict_singleBlockMatrix hk d hd m]
      have hR_eq : PlacedTensor.restrict
          (fun x r c => f_comb' x r
            ⟨singleBlockProfile k d m x + c.val, Nat.add_lt_add_left c.isLt _⟩)
          (cwkTowerTensor d (m' :: ms')) idx =
          ((m' :: ms').map (fun x => cwkBlock k d x idx)).sum := by
        have hfR : (fun x r c => f_comb' x r
            ⟨singleBlockProfile k d m x + c.val, Nat.add_lt_add_left c.isLt _⟩) =
            f_tail := by
          ext x r c
          dsimp only [f_comb', f_comb]
          rw [dif_neg (by omega)]
          simp
        rw [hfR, hf_tail]
      rw [hL_eq, hR_eq]
      rfl

private lemma phi_cwkTowerTensor_le {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) {k d : ℕ} (hd : 2 ≤ d)
    (emb : Fin k ↪ X) (Δ_sub : ℝ)
    (hΔk_pos : 0 < croftonWidth (Finset.univ.map emb))
    (hsub : ∀ m : Fin k, croftonWidth ((Finset.univ.erase m).map emb) ≤ Δ_sub) :
    ∀ L : List (Fin k), L ≠ [] →
      sys.phi emb (cwkTowerProfile d L) (cwkTowerTensor d L) ≤
        (L.length : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (Δ_sub / croftonWidth (Finset.univ.map emb)) := by
  intro L
  have hd1_ge : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
  have hsingle : ∀ m : Fin k,
      sys.phi emb _ (PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1)) ≤
        ((d - 1 : ℕ) : ℝ) ^ (Δ_sub / croftonWidth (Finset.univ.map emb)) := by
    intro m
    rw [sys.calib_shared emb (Finset.univ.erase m) (d - 1) (by omega) hΔk_pos]
    exact Real.rpow_le_rpow_of_exponent_le hd1_ge
      (div_le_div_of_nonneg_right (hsub m) hΔk_pos.le)
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons m ms ih =>
    intro _
    cases ms with
    | nil =>
      simpa [cwkTowerTensor, cwkTowerProfile] using hsingle m
    | cons m' ms' =>
      have hih := ih (List.cons_ne_nil m' ms')
      have hhead := hsingle m
      change sys.phi emb _ (PlacedTensor.dsum (PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1))
        (cwkTowerTensor d (m' :: ms'))) ≤ _
      rw [sys.add_dsum _ _ _ hΔk_pos]
      calc
        sys.phi emb _ (PlacedTensor.sharedIndex (Finset.univ.erase m) (d - 1)) +
            sys.phi emb (cwkTowerProfile d (m' :: ms')) (cwkTowerTensor d (m' :: ms'))
            ≤ ((d - 1 : ℕ) : ℝ) ^ (Δ_sub / croftonWidth (Finset.univ.map emb)) +
                ((m' :: ms').length : ℝ) *
                  ((d - 1 : ℕ) : ℝ) ^ (Δ_sub / croftonWidth (Finset.univ.map emb)) :=
              add_le_add hhead hih
        _ = ((m :: m' :: ms').length : ℝ) *
              ((d - 1 : ℕ) : ℝ) ^ (Δ_sub / croftonWidth (Finset.univ.map emb)) := by
              simp only [List.length_cons]
              push_cast
              ring

/-- **General `k`-Party Coppersmith–Winograd vs. GHZ Separation (`k ≥ 3`, `d ≥ 2`):**
On any `CroftonSpace X`, for any `emb : Fin k ↪ X` where every `(k - 1)`-site vertex-deleted
hull has Crofton width `≤ Δ_sub`:
1. `littleCWK k d` has `softRank ≤ Δ_sub · log₂(d - 1) + Δ_k · log₂ k`.
2. `PlacedTensor.sharedIndex Finset.univ d` has exact `softRank = Δ_k · log₂ d`. -/
theorem cwk_softRank_le {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d)
    (emb : Fin k ↪ X) (Δ_sub : ℝ)
    (hΔk_pos : 0 < croftonWidth (Finset.univ.map emb))
    (hsub : ∀ m : Fin k, croftonWidth ((Finset.univ.erase m).map emb) ≤ Δ_sub) :
    softRank sys emb (littleCWK k d) ≤
      Δ_sub * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
        croftonWidth (Finset.univ.map emb) * Real.logb 2 (k : ℝ) ∧
    softRank sys emb (PlacedTensor.sharedIndex Finset.univ d) =
      croftonWidth (Finset.univ.map emb) * Real.logb 2 (d : ℝ) := by
  have hsecond : softRank sys emb (PlacedTensor.sharedIndex Finset.univ d) =
      croftonWidth (Finset.univ.map emb) * Real.logb 2 (d : ℝ) := by
    unfold softRank
    rw [sys.calib_shared emb Finset.univ d (by omega) hΔk_pos,
        div_self hΔk_pos.ne', Real.rpow_one]
  refine ⟨?_, hsecond⟩
  let L : List (Fin k) := List.finRange k
  have hL_ne : L ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [L] at hlen
    omega
  obtain ⟨f, hf⟩ := exists_restrict_cwkTowerTensor (by omega : 2 ≤ k) d hd L hL_ne
  have hf_cw : PlacedTensor.restrict f (cwkTowerTensor d L) = littleCWK k d := by
    ext idx
    rw [hf]
    dsimp [littleCWK, L]
    rw [Fin.sum_univ_def]
  have hphi_le : sys.phi emb (fun _ => d) (littleCWK k d) ≤
      (k : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (Δ_sub / croftonWidth (Finset.univ.map emb)) := by
    rw [← hf_cw]
    calc
      sys.phi emb (fun _ => d) (PlacedTensor.restrict f (cwkTowerTensor d L))
          ≤ sys.phi emb (cwkTowerProfile d L) (cwkTowerTensor d L) :=
            sys.mono_restrict emb f (cwkTowerTensor d L)
      _ ≤ (L.length : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (Δ_sub / croftonWidth (Finset.univ.map emb)) :=
            phi_cwkTowerTensor_le sys hd emb Δ_sub hΔk_pos hsub L hL_ne
      _ = (k : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (Δ_sub / croftonWidth (Finset.univ.map emb)) := by
            simp [L]
  have hphi_nn : 0 ≤ sys.phi emb (fun _ => d) (littleCWK k d) :=
    sys.phi_nonneg emb (fun _ => d) (littleCWK k d)
  rcases eq_or_lt_of_le hphi_nn with hzero | hpos
  · unfold softRank
    rw [← hzero, Real.logb_zero, mul_zero]
    have hΔ_sub_nn : 0 ≤ Δ_sub := by
      have h0 := hsub ⟨0, by omega⟩
      have hw : 0 ≤ croftonWidth ((Finset.univ.erase ⟨0, by omega⟩).map emb) := by
        unfold croftonWidth
        positivity
      exact hw.trans h0
    have hd1_ge : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hlog_d1 : 0 ≤ Real.logb 2 ((d - 1 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) hd1_ge
    have hlog_k : 0 ≤ Real.logb 2 (k : ℝ) := Real.logb_nonneg (by norm_num) hk_ge
    positivity
  · have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hphi_le
    rw [Real.logb_mul hk_pos.ne' (Real.rpow_pos_of_pos hd1_pos _).ne',
        Real.logb_rpow_eq_mul_logb_of_pos hd1_pos] at hlog_le
    unfold softRank
    calc
      croftonWidth (Finset.univ.map emb) * Real.logb 2 (sys.phi emb (fun _ => d) (littleCWK k d))
          ≤ croftonWidth (Finset.univ.map emb) *
              (Real.logb 2 (k : ℝ) +
                (Δ_sub / croftonWidth (Finset.univ.map emb)) * Real.logb 2 ((d - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le hΔk_pos.le
      _ = Δ_sub * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
            croftonWidth (Finset.univ.map emb) * Real.logb 2 (k : ℝ) := by
            field_simp [hΔk_pos.ne']
            ring

/-!
## 4. Curvature-Driven Cubic `O(k⁻³)` vs. Linear `O(k⁻¹)` Scaling & Pentagon Threshold `d*_ℍ(5) = 3124`
-/

/-- Flat regular `k`-gon Steiner ratio `γ_flat(k) = k / (k - 2 + 2 cos(π/k))`. -/
def γ_flat (k : ℕ) : ℝ :=
  (k : ℝ) / ((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ)))

/-- Ideal hyperbolic `k`-gon Steiner ratio `γ_hyp_ideal(k) = k / (k - 1)`. -/
def γ_hyp_ideal (k : ℕ) : ℝ :=
  (k : ℝ) / ((k : ℝ) - 1)

/-- For all `k ≥ 4`, the flat `k`-gon Steiner ratio is strictly between `1` and `γ_hyp_ideal k`. -/
theorem flat_vs_hyp_kgon_steiner_ratio {k : ℕ} (hk : 4 ≤ k) :
    1 < γ_flat k ∧ γ_flat k < γ_hyp_ideal k := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < Real.pi / (k : ℝ) := div_pos hpi_pos (by linarith)
  have hθ_lt_pi3 : Real.pi / (k : ℝ) < Real.pi / 3 :=
    div_lt_div_of_pos_left hpi_pos (by norm_num) (by linarith)
  have hθ_le_pi : Real.pi / (k : ℝ) ≤ Real.pi := by
    have : Real.pi / (k : ℝ) ≤ Real.pi / 1 :=
      div_le_div_of_nonneg_left hpi_pos.le zero_lt_one (by linarith)
    linarith
  have hpi3_le_pi : Real.pi / 3 ≤ Real.pi := by linarith
  have hcos_lt_one : Real.cos (Real.pi / (k : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le_pi⟩ hθ_pos
  have hcos_gt_half : (1 / 2 : ℝ) < Real.cos (Real.pi / (k : ℝ)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_le_pi⟩ ⟨by positivity, hpi3_le_pi⟩ hθ_lt_pi3
  have hden_pos : 0 < (k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ)) := by linarith
  have hden_lt_k : (k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ)) < (k : ℝ) := by linarith
  have hden_gt : (k : ℝ) - 1 < (k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ)) := by linarith
  unfold γ_flat γ_hyp_ideal
  constructor
  · exact (one_lt_div hden_pos).mpr hden_lt_k
  · exact div_lt_div_of_pos_left (by linarith) (by linarith) hden_gt

/-- Ideal hyperbolic Steiner excess decays linearly as `1 / (k - 1)`. -/
theorem γ_hyp_ideal_sub_one_eq {k : ℕ} (hk : 2 ≤ k) :
    γ_hyp_ideal k - 1 = 1 / ((k : ℝ) - 1) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  unfold γ_hyp_ideal
  field_simp [hk1]
  ring

/-- Flat Euclidean Steiner excess decays cubically as `≤ π² / (k³ - π²)` (and `≤ π² / (k(k - 2))`)
for all `k ≥ 4`. -/
theorem γ_flat_sub_one_le {k : ℕ} (hk : 4 ≤ k) :
    γ_flat k - 1 ≤ Real.pi ^ 2 / ((k : ℝ) ^ 3 - Real.pi ^ 2) ∧
    γ_flat k - 1 ≤ Real.pi ^ 2 / ((k : ℝ) * ((k : ℝ) - 2)) := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcos_lb : 1 - (Real.pi / (k : ℝ)) ^ 2 / 2 ≤ Real.cos (Real.pi / (k : ℝ)) :=
    Real.one_sub_sq_div_two_le_cos (x := Real.pi / (k : ℝ))
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_sq_lt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
  have hk2_ge : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk_cube_ge : (64 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have hnum_bnd : 2 - 2 * Real.cos (Real.pi / (k : ℝ)) ≤ Real.pi ^ 2 / (k : ℝ) ^ 2 := by
    have heq : (Real.pi / (k : ℝ)) ^ 2 = Real.pi ^ 2 / (k : ℝ) ^ 2 := by ring
    linarith
  have hden_lb : (k : ℝ) - Real.pi ^ 2 / (k : ℝ) ^ 2 ≤
      (k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ)) := by linarith
  have hden_lb_pos : 0 < (k : ℝ) - Real.pi ^ 2 / (k : ℝ) ^ 2 := by
    have : Real.pi ^ 2 / (k : ℝ) ^ 2 ≤ 16 / 16 := div_le_div₀ (by positivity) hpi_sq_lt.le (by norm_num) (by nlinarith)
    linarith
  have hden_pos : 0 < (k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ)) := by linarith
  have hsub_eq : γ_flat k - 1 =
      (2 - 2 * Real.cos (Real.pi / (k : ℝ))) /
        ((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ))) := by
    unfold γ_flat
    field_simp [hden_pos.ne']
    ring
  have hstep1 : γ_flat k - 1 ≤
      (Real.pi ^ 2 / (k : ℝ) ^ 2) / ((k : ℝ) - Real.pi ^ 2 / (k : ℝ) ^ 2) := by
    rw [hsub_eq]
    exact div_le_div₀ (by positivity) hnum_bnd hden_lb_pos hden_lb
  have heq_cube : (Real.pi ^ 2 / (k : ℝ) ^ 2) / ((k : ℝ) - Real.pi ^ 2 / (k : ℝ) ^ 2) =
      Real.pi ^ 2 / ((k : ℝ) ^ 3 - Real.pi ^ 2) := by
    have hk2 : (k : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hk2]
  have h1 : γ_flat k - 1 ≤ Real.pi ^ 2 / ((k : ℝ) ^ 3 - Real.pi ^ 2) := by
    rwa [heq_cube] at hstep1
  have hquad_le : (k : ℝ) * ((k : ℝ) - 2) ≤ (k : ℝ) ^ 3 - Real.pi ^ 2 := by
    nlinarith [hpi_sq_lt]
  have hquad_pos : 0 < (k : ℝ) * ((k : ℝ) - 2) := by nlinarith
  have h2 : γ_flat k - 1 ≤ Real.pi ^ 2 / ((k : ℝ) * ((k : ℝ) - 2)) :=
    h1.trans (div_le_div_of_nonneg_left (sq_nonneg _) hquad_pos hquad_le)
  exact ⟨h1, h2⟩

/-- **Exact Hyperbolic Pentagon Crossover at `d*_ℍ(5) = 3121` (`k = 5`):**
In the ideal hyperbolic pentagon limit (`Δ_5 = (5/2) L`, `Δ_4 = 2 L`, `γ_5 = 5/4`),
4-party CW sub-quads fail to mimic 5-party GHZ strictly from `d = 3121`. -/
theorem cw5_hyperbolic_ideal_at_3121 (L : ℝ) (hL : 0 < L) :
    (2 * L) * Real.logb 2 (3120 : ℝ) + ((5 / 2 : ℝ) * L) * Real.logb 2 (5 : ℝ) <
      ((5 / 2 : ℝ) * L) * Real.logb 2 (3121 : ℝ) := by
  have hlog : (2 : ℝ) * Real.logb 2 (3120 : ℝ) + (5 / 2 : ℝ) * Real.logb 2 (5 : ℝ) <
      (5 / 2 : ℝ) * Real.logb 2 (3121 : ℝ) := by
    have h4 : 4 * Real.logb 2 (3120 : ℝ) + 5 * Real.logb 2 (5 : ℝ) <
        5 * Real.logb 2 (3121 : ℝ) := by
      have hpow : ((3120 : ℝ) ^ 4 * (5 : ℝ) ^ 5) < (3121 : ℝ) ^ 5 := by norm_num
      have hlog_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hpow
      rw [Real.logb_mul (by norm_num) (by norm_num),
        Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog_pow
      norm_num at hlog_pow ⊢
      linarith
    linarith
  nlinarith

/-- Non-separation check at `d = 3120` (`3120^5 < 5^5 * 3119^4`):
`d*_ℍ(5) = 3121` is sharp for the ideal hyperbolic pentagon. -/
theorem cw5_hyperbolic_ideal_no_sep_at_3120 (L : ℝ) (hL : 0 < L) :
    ((5 / 2 : ℝ) * L) * Real.logb 2 (3120 : ℝ) <
      (2 * L) * Real.logb 2 (3119 : ℝ) + ((5 / 2 : ℝ) * L) * Real.logb 2 (5 : ℝ) := by
  have hlog : (5 / 2 : ℝ) * Real.logb 2 (3120 : ℝ) <
      (2 : ℝ) * Real.logb 2 (3119 : ℝ) + (5 / 2 : ℝ) * Real.logb 2 (5 : ℝ) := by
    have h4 : 5 * Real.logb 2 (3120 : ℝ) <
        4 * Real.logb 2 (3119 : ℝ) + 5 * Real.logb 2 (5 : ℝ) := by
      have hpow : (3120 : ℝ) ^ 5 < (3119 : ℝ) ^ 4 * (5 : ℝ) ^ 5 := by norm_num
      have hlog_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hpow
      rw [Real.logb_mul (by norm_num) (by norm_num),
        Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog_pow
      norm_num at hlog_pow ⊢
      linarith
    linarith
  nlinarith

end ATG.Geometry
