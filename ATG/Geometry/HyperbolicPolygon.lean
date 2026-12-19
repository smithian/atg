module

public import ATG.Geometry.HyperbolicCrofton
public import ATG.Geometry.HyperbolicQuad
public import ATG.Tier2.CroftonPlacedTensors
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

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

@[expose] public section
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
        · rw [Set.indicator_of_mem ((hmem_E i w).mpr hi), ite_eq_left hi]; rfl
        · rw [Set.indicator_of_notMem (fun hc => hi ((hmem_E i w).mp hc)), ite_eq_right hi]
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
  simp only [nonConvexPolygonWalls, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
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
      push Not at h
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
    have hi : i ∈ T ↔ CroftonSpace.side (X := UpperHalfPlane) (u, v) (p i) = true :=
      ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hj : j ∈ T ↔ CroftonSpace.side (X := UpperHalfPlane) (u, v) (p j) = true :=
      ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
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
        simp [hi_eq, ha0]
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
          simp [hi_eq_b, hbk, ha0]
          omega
        · have hi_ne_b : i ≠ b := fun h => hbk ((congrArg Fin.val h).symm.trans hi_last)
          simp [hi_ne_b, hi_last, ha0]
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
  · rw [ite_eq_left hm0]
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
        · simp only [singleBlockMatrix, dite_eq_right hxm, Matrix.of_apply, hi0_val x hxm]
          rw [ite_eq_left (by rw [hv_all x hxm]; omega)]
      have hsi1 : (∑ t : Fin (d - 1),
          if ∀ x : Fin k, x ∈ Finset.univ.erase m → (i₀ x).val = t.val then (1 : ℂ) else 0) = 1 := by
        let t₀ : Fin (d - 1) := ⟨v - 1, hvd1⟩
        rw [Finset.sum_eq_single t₀]
        · rw [ite_eq_left]
          intro x hx
          exact hi0_val x (Finset.mem_erase.mp hx).1
        · intro t _ ht
          rw [ite_eq_right]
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
          rw [ite_eq_right]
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
          simp only [singleBlockMatrix, dite_eq_right hx₀, Matrix.of_apply]
          rw [ite_eq_right]
          intro heq
          apply hx₀_ne
          apply Fin.ext
          rw [hi0_val x₀ hx₀, hv_all x₀ hx₀] at *
          omega
        have hprod0 : (∏ x : Fin k, singleBlockMatrix d hd m x (idx x) (i x)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ x₀) hfac0
        rw [hprod0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hm0]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hprod : (∏ x : Fin k, singleBlockMatrix d hd m x (idx x) (i x)) = 0
    · rw [hprod, zero_mul]
    · have hall_fac : ∀ x : Fin k, singleBlockMatrix d hd m x (idx x) (i x) ≠ 0 := fun x h =>
        hprod (Finset.prod_eq_zero (Finset.mem_univ x) h)
      have hm_idx0 : (idx m).val = 0 := by
        have hfm := hall_fac m
        simp only [singleBlockMatrix] at hfm
        by_contra hnz
        exact hfm (ite_eq_right hnz)
      have hall_succ : ∀ x : Fin k, x ≠ m → (idx x).val = (i x).val + 1 := fun x hx => by
        have hfx := hall_fac x
        simp only [singleBlockMatrix, dite_eq_right hx, Matrix.of_apply] at hfx
        by_contra hne
        exact hfx (ite_eq_right hne)
      have hsi0 : (∑ t : Fin (d - 1),
          if ∀ x : Fin k, x ∈ Finset.univ.erase m → (i x).val = t.val then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [ite_eq_right]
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
          rw [dite_eq_left c.isLt]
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
          rw [dite_eq_right (by omega)]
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

/-!
## 5. Concrete Finite-`ℍ` Regular `k`-Gon & Pentagon Separation (`d = 5000`)
-/

/-- Vertex on the Poincaré circle of radius `r ∈ (0, 1)` at angle `θ`, mapped into
`UpperHalfPlane` via the Cayley isometry `z(w) = i * (1 + w) / (1 - w)`. -/
def hypCirclePt (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : UpperHalfPlane :=
  ⟨⟨(-2 * r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2),
    (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)⟩, by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hD : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
    have hnum : 0 < 1 - r ^ 2 := by nlinarith
    exact div_pos hnum hD⟩

lemma hypCirclePt_denom_pos (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]

lemma hypCirclePt_re (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hypCirclePt r θ hr0 hr1).re = (-2 * r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2) := rfl

lemma hypCirclePt_im (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hypCirclePt r θ hr0 hr1).im = (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := rfl

private lemma hypCirclePt_re_sq_add_im_sq (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hypCirclePt r θ hr0 hr1).re ^ 2 + (hypCirclePt r θ hr0 hr1).im ^ 2 =
      (1 + 2 * r * Real.cos θ + r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
  have hD := hypCirclePt_denom_pos r θ hr0 hr1
  rw [hypCirclePt_re, hypCirclePt_im]
  field_simp [hD.ne']
  rw [Real.sin_sq]
  ring

private lemma hypCirclePt_injOn (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Set.InjOn (fun θ => hypCirclePt r θ hr0 hr1) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hpt
  have him : (hypCirclePt r θ₁ hr0 hr1).im = (hypCirclePt r θ₂ hr0 hr1).im := congrArg UpperHalfPlane.im hpt
  have hre : (hypCirclePt r θ₁ hr0 hr1).re = (hypCirclePt r θ₂ hr0 hr1).re := congrArg UpperHalfPlane.re hpt
  rw [hypCirclePt_im, hypCirclePt_im] at him
  have hnum : (1 - r ^ 2) ≠ 0 := by nlinarith
  have hD₁ := hypCirclePt_denom_pos r θ₁ hr0 hr1
  have hD₂ := hypCirclePt_denom_pos r θ₂ hr0 hr1
  have hD_eq : 1 - 2 * r * Real.cos θ₁ + r ^ 2 = 1 - 2 * r * Real.cos θ₂ + r ^ 2 := by
    have him' := (div_eq_div_iff hD₁.ne' hD₂.ne').mp him
    exact (mul_left_cancel₀ hnum him').symm
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by nlinarith
  rw [hypCirclePt_re, hypCirclePt_re, hD_eq] at hre
  have hsin_eq : -2 * r * Real.sin θ₁ = -2 * r * Real.sin θ₂ :=
    (div_left_inj₀ hD₂.ne').mp hre
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by nlinarith
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_im := congrArg Complex.im hk
  simp [Complex.mul_im] at hk_im
  have hkR : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by linarith
  have hk_lt1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hk_gt : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
    linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk1 : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hk_lt1 h2pi.le
  have hk2 : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right hk_gt h2pi.le
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul] at hkR
  linarith

private lemma hypCirclePt_side_eq_true (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (u v : ℝ) :
    (CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r θ hr0 hr1) = true) ↔
      u < v ∧
        ((1 + r ^ 2) * (1 + u * v) + 2 * r * (1 - u * v) * Real.cos θ +
          2 * r * (u + v) * Real.sin θ < 0) := by
  change (hypSide (u, v) (hypCirclePt r θ hr0 hr1) = true) ↔ _
  rw [hypSide_eq_true]
  refine and_congr_right fun _ => ?_
  have hD := hypCirclePt_denom_pos r θ hr0 hr1
  have hval : ((hypCirclePt r θ hr0 hr1).re - u) * ((hypCirclePt r θ hr0 hr1).re - v) +
      (hypCirclePt r θ hr0 hr1).im ^ 2 =
      ((1 + r ^ 2) * (1 + u * v) + 2 * r * (1 - u * v) * Real.cos θ +
        2 * r * (u + v) * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    have hsq := hypCirclePt_re_sq_add_im_sq r θ hr0 hr1
    have h1 : ((hypCirclePt r θ hr0 hr1).re - u) * ((hypCirclePt r θ hr0 hr1).re - v) +
        (hypCirclePt r θ hr0 hr1).im ^ 2 =
        ((hypCirclePt r θ hr0 hr1).re ^ 2 + (hypCirclePt r θ hr0 hr1).im ^ 2) -
          (u + v) * (hypCirclePt r θ hr0 hr1).re + u * v := by ring
    rw [h1, hsq, hypCirclePt_re]
    field_simp [hD.ne']
    ring
  rw [hval, div_lt_iff₀ hD, zero_mul]

private def cyclicPrev (k : ℕ) (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩

private def cyclicNext_equiv (k : ℕ) (hk : 0 < k) :
    Equiv (Fin k) (Fin k) where
  toFun := cyclicNext k hk
  invFun := cyclicPrev k hk
  left_inv i := by
    ext
    dsimp [cyclicNext, cyclicPrev]
    by_cases hlast : i.val + 1 = k
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
      omega
    · have hlt : i.val + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + k - 1 = i.val + k by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp [cyclicNext, cyclicPrev]
    by_cases h0 : i.val = 0
    · have hm1 : (0 + k - 1) % k = k - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h0, hm1, show k - 1 + 1 = k by omega, Nat.mod_self]
    · have hlt : (i.val + k - 1) % k = i.val - 1 := by
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hlt, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

private lemma alternating_four_of_bool_cycle {k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (hsep : ∃ i j : Fin k, b i ≠ b j)
    (hne2 : (Finset.univ.filter fun i : Fin k => b i ≠ b (cyclicNext k (by omega) i)).card ≠ 2) :
    ∃ i₀ i₁ i₂ i₃ : Fin k,
      i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ b i₀ = b i₂ ∧ b i₁ = b i₃ ∧ b i₀ ≠ b i₁ := by
  have hk_pos : 0 < k := by omega
  let F := Finset.univ.filter fun i : Fin k => b i ≠ b (cyclicNext k hk_pos i)
  have hF_ne : F.Nonempty := by
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hconst : ∀ n : ℕ, ∀ hn : n < k, b ⟨n, hn⟩ = b ⟨0, hk_pos⟩ := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' : m < k := by omega
        have hmem : ⟨m, hm'⟩ ∉ F := by rw [hF_empty]; simp
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hmem
        have hnxt : cyclicNext k hk_pos ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
          ext; dsimp [cyclicNext]; exact Nat.mod_eq_of_lt hm
        rw [hnxt] at hmem
        exact hmem.symm.trans (ih hm')
    obtain ⟨i, j, hij⟩ := hsep
    exact hij ((hconst i.val i.isLt).trans (hconst j.val j.isLt).symm)
  have hF_even : 2 ∣ F.card := by
    have hz : ((F.card : ℕ) : ZMod 2) = 0 := by
      have hcard_eq : F.card = ∑ i : Fin k, if b i ≠ b (cyclicNext k hk_pos i) then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      rw [hcard_eq, Nat.cast_sum]
      have hterm : ∀ i : Fin k,
          ((if b i ≠ b (cyclicNext k hk_pos i) then (1 : ℕ) else 0 : ℕ) : ZMod 2) =
            (if b i = true then (1 : ZMod 2) else 0) +
              (if b (cyclicNext k hk_pos i) = true then (1 : ZMod 2) else 0) := fun i => by
        cases b i <;> cases b (cyclicNext k hk_pos i) <;> decide
      simp_rw [hterm, Finset.sum_add_distrib]
      have hbij : ∑ i : Fin k, (if b (cyclicNext k hk_pos i) = true then (1 : ZMod 2) else 0) =
          ∑ i : Fin k, (if b i = true then (1 : ZMod 2) else 0) :=
        Fintype.sum_equiv (cyclicNext_equiv k hk_pos) _ _ fun _ => rfl
      rw [hbij]
      exact CharTwo.add_self_eq_zero _
    exact (ZMod.natCast_eq_zero_iff F.card 2).mp hz
  have hF_ge4 : 4 ≤ F.card := by
    obtain ⟨m, hm⟩ := hF_even
    have hpos := hF_ne.card_pos
    have hne2' : F.card ≠ 2 := hne2
    omega
  let G := Finset.univ.filter fun j : Fin k =>
    ∃ hj : j.val + 1 < k, b j ≠ b ⟨j.val + 1, hj⟩
  have hFG : F ⊆ insert ⟨k - 1, by omega⟩ G := by
    intro i hi
    by_cases hlast : i.val = k - 1
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hlast))
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have hlt : i.val + 1 < k := by omega
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnxt : cyclicNext k hk_pos i = ⟨i.val + 1, hlt⟩ := by
        ext; dsimp [cyclicNext]; exact Nat.mod_eq_of_lt hlt
      exact ⟨hlt, hnxt ▸ hi⟩
  have hG_ge3 : 3 ≤ G.card := by
    have hle := (Finset.card_le_card hFG).trans (Finset.card_insert_le _ _)
    omega
  let g : Fin G.card ↪o Fin k := G.orderEmbOfFin rfl
  let m0 : Fin G.card := ⟨0, by omega⟩
  let m1 : Fin G.card := ⟨1, by omega⟩
  let m2 : Fin G.card := ⟨2, by omega⟩
  have hg_mem : ∀ m : Fin G.card, g m ∈ G := fun m => Finset.orderEmbOfFin_mem G rfl m
  have hg2_mem := hg_mem m2
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hg2_mem
  obtain ⟨hi2_lt, hi2_flip⟩ := hg2_mem
  let i0 : Fin k := g m0
  let i1 : Fin k := g m1
  let i2 : Fin k := g m2
  let i3 : Fin k := ⟨i2.val + 1, hi2_lt⟩
  have hi01 : i0 < i1 := g.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hi12 : i1 < i2 := g.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hi23 : i2 < i3 := Nat.lt_succ_self i2.val
  have hbetween_const : ∀ m a : Fin G.card, (hma : m.val + 1 = a.val) →
      b ⟨(g m).val + 1, by
        have hm_lt : (g m).val < (g a).val := g.strictMono (Fin.mk_lt_mk.mpr (by omega))
        omega⟩ = b (g a) := by
    intro m a hma
    have hlt_ga : (g m).val < (g a).val := g.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hconst_up : ∀ n : ℕ, (g m).val + 1 ≤ n → n ≤ (g a).val → ∀ hn : n < k,
        b ⟨(g m).val + 1, by omega⟩ = b ⟨n, hn⟩ := by
      intro n hlo
      induction n, hlo using Nat.le_induction with
      | base => intro _ _; rfl
      | succ t ht ih =>
        intro ht_le htk
        have hprev := ih (by omega) (by omega)
        have hnotG : ⟨t, by omega⟩ ∉ G := by
          intro htG
          have hex : ∃ u : Fin G.card, g u = ⟨t, by omega⟩ := by
            have hrg : (⟨t, by omega⟩ : Fin k) ∈ Set.range g := by
              rw [Finset.range_orderEmbOfFin G rfl]
              exact htG
            simpa [Set.mem_range] using hrg
          obtain ⟨u, hu⟩ := hex
          have hmu : g m < g u := by
            rw [hu]
            exact Fin.lt_def.mpr (by dsimp; omega)
          have hua : g u < g a := by
            rw [hu]
            exact Fin.lt_def.mpr (by dsimp; omega)
          have hm_u : m.val < u.val := Fin.lt_def.mp (g.strictMono.lt_iff_lt.mp hmu)
          have hu_a : u.val < a.val := Fin.lt_def.mp (g.strictMono.lt_iff_lt.mp hua)
          omega
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hnotG
        have heq := not_not.mp (hnotG htk)
        exact hprev.trans heq
    exact hconst_up (g a).val (by omega) le_rfl (g a).isLt
  have hb01 : b i0 ≠ b i1 := by
    have hm0_mem := hg_mem m0
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hm0_mem
    obtain ⟨hm0_lt, hm0_flip⟩ := hm0_mem
    have hcb := hbetween_const m0 m1 rfl
    rwa [hcb] at hm0_flip
  have hb12 : b i1 ≠ b i2 := by
    have hm1_mem := hg_mem m1
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hm1_mem
    obtain ⟨hm1_lt, hm1_flip⟩ := hm1_mem
    have hcb := hbetween_const m1 m2 rfl
    rwa [hcb] at hm1_flip
  have hb23 : b i2 ≠ b i3 := hi2_flip
  have hb02 : b i0 = b i2 := by
    cases h0 : b i0 <;> cases h1 : b i1 <;> cases h2 : b i2 <;> simp_all
  have hb13 : b i1 = b i3 := by
    cases h1 : b i1 <;> cases h2 : b i2 <;> cases h3 : b i3 <;> simp_all
  exact ⟨i0, i1, i2, i3, hi01, hi12, hi23, hb02, hb13, hb01⟩

private lemma sin_diff_sum_eq (x y z : ℝ) :
    Real.sin (x - y) + Real.sin (z - x) - Real.sin (z - y) =
      4 * Real.sin ((x - y) / 2) * Real.sin ((z - x) / 2) * Real.sin ((z - y) / 2) := by
  let a := (x - y) / 2
  let b := (z - x) / 2
  have hx : x - y = 2 * a := by dsimp [a]; ring
  have hz : z - x = 2 * b := by dsimp [b]; ring
  have hy : z - y = 2 * (a + b) := by dsimp [a, b]; ring
  have hy2 : (z - y) / 2 = a + b := by dsimp [a, b]; ring
  rw [hy2]
  conv_lhs => rw [hx, hz, hy]
  change Real.sin (2 * a) + Real.sin (2 * b) - Real.sin (2 * (a + b)) =
    4 * Real.sin a * Real.sin b * Real.sin (a + b)
  rw [Real.sin_two_mul a, Real.sin_two_mul b, Real.sin_two_mul (a + b),
      Real.sin_add a b, Real.cos_add a b]
  have hca : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq a)
  have hcb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq b)
  ring_nf
  rw [hca, hcb]
  ring

private lemma unitCircle_chord_intersection_contra
    (A B C α₀ α₁ α₂ α₃ : ℝ)
    (h0 : 0 ≤ α₀) (h01 : α₀ < α₁) (h12 : α₁ < α₂) (h23 : α₂ < α₃) (h3 : α₃ < 2 * Real.pi)
    (halt :
      (A + B * Real.cos α₀ + C * Real.sin α₀ < 0 ∧
       A + B * Real.cos α₂ + C * Real.sin α₂ < 0 ∧
       0 ≤ A + B * Real.cos α₁ + C * Real.sin α₁ ∧
       0 ≤ A + B * Real.cos α₃ + C * Real.sin α₃) ∨
      (0 ≤ A + B * Real.cos α₀ + C * Real.sin α₀ ∧
       0 ≤ A + B * Real.cos α₂ + C * Real.sin α₂ ∧
       A + B * Real.cos α₁ + C * Real.sin α₁ < 0 ∧
       A + B * Real.cos α₃ + C * Real.sin α₃ < 0)) : False := by
  let d : ℝ → ℝ → ℝ → ℝ := fun x y z =>
    Real.sin (x - y) + Real.sin (z - x) - Real.sin (z - y)
  let u : ℝ := -d α₀ α₁ α₃
  let v : ℝ := d α₂ α₁ α₃
  let p : ℝ := -d α₃ α₀ α₂
  let q : ℝ := d α₁ α₀ α₂
  have hu_pos : 0 < u := by
    have hd := sin_diff_sum_eq α₀ α₁ α₃
    have hneg_sin : Real.sin ((α₀ - α₁) / 2) = -Real.sin ((α₁ - α₀) / 2) := by
      rw [show (α₀ - α₁) / 2 = -((α₁ - α₀) / 2) by ring, Real.sin_neg]
    have hs1 : 0 < Real.sin ((α₁ - α₀) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin ((α₃ - α₀) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : 0 < Real.sin ((α₃ - α₁) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    change 0 < -d α₀ α₁ α₃
    dsimp [d]
    rw [hd, hneg_sin]
    have : -(4 * -Real.sin ((α₁ - α₀) / 2) * Real.sin ((α₃ - α₀) / 2) *
        Real.sin ((α₃ - α₁) / 2)) =
        4 * Real.sin ((α₁ - α₀) / 2) * Real.sin ((α₃ - α₀) / 2) * Real.sin ((α₃ - α₁) / 2) := by
      ring
    rw [this]
    positivity
  have hv_pos : 0 < v := by
    have hd := sin_diff_sum_eq α₂ α₁ α₃
    have hs1 : 0 < Real.sin ((α₂ - α₁) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin ((α₃ - α₂) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : 0 < Real.sin ((α₃ - α₁) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    change 0 < d α₂ α₁ α₃
    dsimp [d]
    rw [hd]
    positivity
  have hp_pos : 0 < p := by
    have hd := sin_diff_sum_eq α₃ α₀ α₂
    have hneg_sin : Real.sin ((α₂ - α₃) / 2) = -Real.sin ((α₃ - α₂) / 2) := by
      rw [show (α₂ - α₃) / 2 = -((α₃ - α₂) / 2) by ring, Real.sin_neg]
    have hs1 : 0 < Real.sin ((α₃ - α₀) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin ((α₃ - α₂) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : 0 < Real.sin ((α₂ - α₀) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    change 0 < -d α₃ α₀ α₂
    dsimp [d]
    rw [hd, hneg_sin]
    have : -(4 * Real.sin ((α₃ - α₀) / 2) * -Real.sin ((α₃ - α₂) / 2) *
        Real.sin ((α₂ - α₀) / 2)) =
        4 * Real.sin ((α₃ - α₀) / 2) * Real.sin ((α₃ - α₂) / 2) * Real.sin ((α₂ - α₀) / 2) := by
      ring
    rw [this]
    positivity
  have hq_pos : 0 < q := by
    have hd := sin_diff_sum_eq α₁ α₀ α₂
    have hs1 : 0 < Real.sin ((α₁ - α₀) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin ((α₂ - α₁) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : 0 < Real.sin ((α₂ - α₀) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    change 0 < d α₁ α₀ α₂
    dsimp [d]
    rw [hd]
    positivity
  have hsum : u + v = p + q := by
    dsimp [u, v, p, q, d]
    simp only [Real.sin_sub]
    ring
  have hcos : u * Real.cos α₂ + v * Real.cos α₀ = p * Real.cos α₁ + q * Real.cos α₃ := by
    dsimp [u, v, p, q, d]
    simp only [Real.sin_sub]
    ring
  have hsin : u * Real.sin α₂ + v * Real.sin α₀ = p * Real.sin α₁ + q * Real.sin α₃ := by
    dsimp [u, v, p, q, d]
    simp only [Real.sin_sub]
    ring
  have hL_eq : u * (A + B * Real.cos α₂ + C * Real.sin α₂) +
      v * (A + B * Real.cos α₀ + C * Real.sin α₀) =
      p * (A + B * Real.cos α₁ + C * Real.sin α₁) +
        q * (A + B * Real.cos α₃ + C * Real.sin α₃) := by
    linear_combination A * hsum + B * hcos + C * hsin
  rcases halt with ⟨hneg0, hneg2, hpos1, hpos3⟩ | ⟨hpos0, hpos2, hneg1, hneg3⟩
  · have hLHS_neg : u * (A + B * Real.cos α₂ + C * Real.sin α₂) +
        v * (A + B * Real.cos α₀ + C * Real.sin α₀) < 0 :=
      add_neg (mul_neg_of_pos_of_neg hu_pos hneg2) (mul_neg_of_pos_of_neg hv_pos hneg0)
    have hRHS_nn : 0 ≤ p * (A + B * Real.cos α₁ + C * Real.sin α₁) +
        q * (A + B * Real.cos α₃ + C * Real.sin α₃) :=
      add_nonneg (mul_nonneg hp_pos.le hpos1) (mul_nonneg hq_pos.le hpos3)
    linarith
  · have hLHS_nn : 0 ≤ u * (A + B * Real.cos α₂ + C * Real.sin α₂) +
        v * (A + B * Real.cos α₀ + C * Real.sin α₀) :=
      add_nonneg (mul_nonneg hu_pos.le hpos2) (mul_nonneg hv_pos.le hpos0)
    have hRHS_neg : p * (A + B * Real.cos α₁ + C * Real.sin α₁) +
        q * (A + B * Real.cos α₃ + C * Real.sin α₃) < 0 :=
      add_neg (mul_neg_of_pos_of_neg hp_pos hneg1) (mul_neg_of_pos_of_neg hq_pos hneg3)
    linarith

/-- **Circle-Arc Convexity on `UpperHalfPlane` (`nonConvexPolygonWalls = ∅`):**
For ANY strictly increasing angles `0 ≤ θ₀ < θ₁ < ⋯ < θ_{k-1} < 2π` (`k ≥ 3`) on the
Poincaré circle of radius `r ∈ (0, 1)`, no hyperbolic geodesic cuts more than `2` cyclic
boundary edges. -/
theorem hypCircle_sorted_nonConvexWalls_empty
    {k : ℕ} (hk : 3 ≤ k) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (θ : Fin k → ℝ) (hmono : StrictMono θ) (hrange : ∀ i : Fin k, 0 ≤ θ i ∧ θ i < 2 * Real.pi) :
    nonConvexPolygonWalls (by omega : 0 < k) (fun i => hypCirclePt r (θ i) hr0 hr1) = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  rcases hw with ⟨hw_sep, hw_ne2⟩
  rcases w with ⟨u, v⟩
  have hsep : ∃ i j : Fin k,
      CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i) hr0 hr1) ≠
        CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ j) hr0 hr1) := by
    rcases hw_sep with ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact ⟨i, j, by simp [hxf, hyt]⟩
  obtain ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hs02, hs13, hs01⟩ :=
    alternating_four_of_bool_cycle hk
      (fun i => CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i) hr0 hr1))
      hsep hw_ne2
  let A : ℝ := (1 + r ^ 2) * (1 + u * v)
  let B : ℝ := 2 * r * (1 - u * v)
  let C : ℝ := 2 * r * (u + v)
  have hside := fun i => hypCirclePt_side_eq_true r (θ i) hr0 hr1 u v
  cases hsi0 : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₀) hr0 hr1)
  · have hsi1 : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₁) hr0 hr1) = true := by
      cases hc : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₁) hr0 hr1)
      · exact absurd (hsi0.trans hc.symm) hs01
      · rfl
    have hsi2 : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₂) hr0 hr1) = false :=
      hs02.symm.trans hsi0
    have hsi3 : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₃) hr0 hr1) = true :=
      hs13.symm.trans hsi1
    obtain ⟨huv, hneg1⟩ := (hside i₁).mp hsi1
    obtain ⟨_, hneg3⟩ := (hside i₃).mp hsi3
    have hnn0 : 0 ≤ A + B * Real.cos (θ i₀) + C * Real.sin (θ i₀) := by
      by_contra hlt
      exact absurd ((hside i₀).mpr ⟨huv, not_le.mp hlt⟩) (by simp [hsi0])
    have hnn2 : 0 ≤ A + B * Real.cos (θ i₂) + C * Real.sin (θ i₂) := by
      by_contra hlt
      exact absurd ((hside i₂).mpr ⟨huv, not_le.mp hlt⟩) (by simp [hsi2])
    exact unitCircle_chord_intersection_contra A B C (θ i₀) (θ i₁) (θ i₂) (θ i₃)
      (hrange i₀).1 (hmono h01) (hmono h12) (hmono h23) (hrange i₃).2
      (Or.inr ⟨hnn0, hnn2, hneg1, hneg3⟩)
  · have hsi1 : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₁) hr0 hr1) = false := by
      cases hc : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₁) hr0 hr1)
      · rfl
      · exact absurd (hsi0.trans hc.symm) hs01
    have hsi2 : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₂) hr0 hr1) = true :=
      hs02.symm.trans hsi0
    have hsi3 : CroftonSpace.side (X := UpperHalfPlane) (u, v) (hypCirclePt r (θ i₃) hr0 hr1) = false :=
      hs13.symm.trans hsi1
    obtain ⟨huv, hneg0⟩ := (hside i₀).mp hsi0
    obtain ⟨_, hneg2⟩ := (hside i₂).mp hsi2
    have hnn1 : 0 ≤ A + B * Real.cos (θ i₁) + C * Real.sin (θ i₁) := by
      by_contra hlt
      exact absurd ((hside i₁).mpr ⟨huv, not_le.mp hlt⟩) (by simp [hsi1])
    have hnn3 : 0 ≤ A + B * Real.cos (θ i₃) + C * Real.sin (θ i₃) := by
      by_contra hlt
      exact absurd ((hside i₃).mpr ⟨huv, not_le.mp hlt⟩) (by simp [hsi3])
    exact unitCircle_chord_intersection_contra A B C (θ i₀) (θ i₁) (θ i₂) (θ i₃)
      (hrange i₀).1 (hmono h01) (hmono h12) (hmono h23) (hrange i₃).2
      (Or.inl ⟨hneg0, hneg2, hnn1, hnn3⟩)

/-- Regular hyperbolic `k`-gon (`k ≥ 3`) at Poincaré disk radius `r ∈ (0, 1)` embedded
in `UpperHalfPlane`. -/
def hypRegularPolygon (k : ℕ) (hk : 3 ≤ k) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Fin k ↪ UpperHalfPlane where
  toFun m := hypCirclePt r (2 * Real.pi * (m : ℝ) / (k : ℝ)) hr0 hr1
  inj' m₁ m₂ h := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hrng : ∀ m : Fin k, 2 * Real.pi * (m : ℝ) / (k : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := by
      intro m
      constructor
      · positivity
      · have hm_lt : (m : ℝ) < (k : ℝ) := by exact_mod_cast m.isLt
        rw [div_lt_iff₀ hk_pos]
        nlinarith [Real.pi_pos]
    have heq := hypCirclePt_injOn r hr0 hr1 (hrng m₁) (hrng m₂) h
    have hmul := (div_left_inj₀ hk_pos.ne').mp heq
    have hm_eq : (m₁ : ℝ) = (m₂ : ℝ) := mul_left_cancel₀ (mul_pos (by norm_num) Real.pi_pos).ne' hmul
    ext
    exact_mod_cast hm_eq

theorem hypRegularPolygon_nonConvexWalls_empty (k : ℕ) (hk : 3 ≤ k) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    nonConvexPolygonWalls (by omega : 0 < k) (hypRegularPolygon k hk r hr0 hr1) = ∅ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine hypCircle_sorted_nonConvexWalls_empty hk r hr0 hr1 _ ?_ ?_
  · intro i j hij
    have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hijR (by positivity)) hk_pos
  · intro m
    have hm_lt : (m : ℝ) < (k : ℝ) := by exact_mod_cast m.isLt
    exact ⟨by positivity, (div_lt_iff₀ hk_pos).mpr (by nlinarith [Real.pi_pos])⟩

/-- Exact hyperbolic Crofton distance between any two points on `hypCirclePt r`. -/
theorem hypCirclePt_croftonDist (r θ₁ θ₂ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    croftonDist (hypCirclePt r θ₁ hr0 hr1) (hypCirclePt r θ₂ hr0 hr1) =
      Real.arcosh (1 + 8 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 / (1 - r ^ 2) ^ 2) := by
  rw [hyp_croftonDist_eq_dist]
  have hrhs_ge1 : 1 ≤ 1 + 8 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 / (1 - r ^ 2) ^ 2 := by
    have hden_pos : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    have hnn : 0 ≤ 8 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 / (1 - r ^ 2) ^ 2 := by positivity
    linarith
  have har_nn : 0 ≤ Real.arcosh (1 + 8 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 / (1 - r ^ 2) ^ 2) :=
    Real.arcosh_nonneg hrhs_ge1
  apply Real.cosh_injOn dist_nonneg har_nn
  rw [UpperHalfPlane.cosh_dist, Real.cosh_arcosh hrhs_ge1]
  have hc_sq : ∀ u v : ℂ, dist u v ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := fun u v => by
    rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im]
    ring
  rw [hc_sq]
  have hD₁ := hypCirclePt_denom_pos r θ₁ hr0 hr1
  have hD₂ := hypCirclePt_denom_pos r θ₂ hr0 hr1
  have h1mr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hsq₁ := hypCirclePt_re_sq_add_im_sq r θ₁ hr0 hr1
  have hsq₂ := hypCirclePt_re_sq_add_im_sq r θ₂ hr0 hr1
  have hsub_cos : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    conv_lhs => rw [show θ₂ - θ₁ = 2 * ((θ₂ - θ₁) / 2) by ring]
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  have hcos_sub : Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ = Real.cos (θ₂ - θ₁) :=
    (Real.cos_sub θ₂ θ₁).symm
  have hdiff : ((hypCirclePt r θ₁ hr0 hr1).re - (hypCirclePt r θ₂ hr0 hr1).re) ^ 2 +
      ((hypCirclePt r θ₁ hr0 hr1).im - (hypCirclePt r θ₂ hr0 hr1).im) ^ 2 =
      ((hypCirclePt r θ₁ hr0 hr1).re ^ 2 + (hypCirclePt r θ₁ hr0 hr1).im ^ 2) +
        ((hypCirclePt r θ₂ hr0 hr1).re ^ 2 + (hypCirclePt r θ₂ hr0 hr1).im ^ 2) -
        2 * ((hypCirclePt r θ₁ hr0 hr1).re * (hypCirclePt r θ₂ hr0 hr1).re +
          (hypCirclePt r θ₁ hr0 hr1).im * (hypCirclePt r θ₂ hr0 hr1).im) := by
    ring
  change 1 + (((hypCirclePt r θ₁ hr0 hr1).re - (hypCirclePt r θ₂ hr0 hr1).re) ^ 2 +
      ((hypCirclePt r θ₁ hr0 hr1).im - (hypCirclePt r θ₂ hr0 hr1).im) ^ 2) /
      (2 * (hypCirclePt r θ₁ hr0 hr1).im * (hypCirclePt r θ₂ hr0 hr1).im) =
    1 + 8 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 / (1 - r ^ 2) ^ 2
  rw [hdiff, hsq₁, hsq₂, hypCirclePt_re, hypCirclePt_re, hypCirclePt_im, hypCirclePt_im]
  congr 1
  let D₁ := 1 - 2 * r * Real.cos θ₁ + r ^ 2
  let D₂ := 1 - 2 * r * Real.cos θ₂ + r ^ 2
  have hD₁' : D₁ ≠ 0 := hD₁.ne'
  have hD₂' : D₂ ≠ 0 := hD₂.ne'
  have hnum : (1 + 2 * r * Real.cos θ₁ + r ^ 2) * D₂ +
      (1 + 2 * r * Real.cos θ₂ + r ^ 2) * D₁ -
      2 * ((-2 * r * Real.sin θ₁) * (-2 * r * Real.sin θ₂) + (1 - r ^ 2) * (1 - r ^ 2)) =
      16 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    calc
      (1 + 2 * r * Real.cos θ₁ + r ^ 2) * D₂ +
          (1 + 2 * r * Real.cos θ₂ + r ^ 2) * D₁ -
          2 * ((-2 * r * Real.sin θ₁) * (-2 * r * Real.sin θ₂) + (1 - r ^ 2) * (1 - r ^ 2))
          = 8 * r ^ 2 * (1 - (Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁)) := by
            dsimp [D₁, D₂]; ring
      _ = 8 * r ^ 2 * (1 - Real.cos (θ₂ - θ₁)) := by rw [hcos_sub]
      _ = 16 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by rw [hsub_cos]; ring
  change ((1 + 2 * r * Real.cos θ₁ + r ^ 2) / D₁ +
      (1 + 2 * r * Real.cos θ₂ + r ^ 2) / D₂ -
      2 * ((-2 * r * Real.sin θ₁ / D₁) * (-2 * r * Real.sin θ₂ / D₂) +
        ((1 - r ^ 2) / D₁) * ((1 - r ^ 2) / D₂))) /
      (2 * ((1 - r ^ 2) / D₁) * ((1 - r ^ 2) / D₂)) =
    8 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 / (1 - r ^ 2) ^ 2
  have hLHS_eq : ((1 + 2 * r * Real.cos θ₁ + r ^ 2) / D₁ +
      (1 + 2 * r * Real.cos θ₂ + r ^ 2) / D₂ -
      2 * ((-2 * r * Real.sin θ₁ / D₁) * (-2 * r * Real.sin θ₂ / D₂) +
        ((1 - r ^ 2) / D₁) * ((1 - r ^ 2) / D₂))) /
      (2 * ((1 - r ^ 2) / D₁) * ((1 - r ^ 2) / D₂)) =
      ((1 + 2 * r * Real.cos θ₁ + r ^ 2) * D₂ + (1 + 2 * r * Real.cos θ₂ + r ^ 2) * D₁ -
        2 * ((-2 * r * Real.sin θ₁) * (-2 * r * Real.sin θ₂) + (1 - r ^ 2) * (1 - r ^ 2))) /
        (2 * (1 - r ^ 2) ^ 2) := by
    field_simp [hD₁', hD₂', h1mr2]
  rw [hLHS_eq, hnum]
  field_simp [h1mr2]
  ring

private lemma hypCirclePt_croftonDist_step (k : ℕ) (_hk : 0 < k) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (a b : Fin k) :
    croftonDist (hypCirclePt r (2 * Real.pi * (a : ℝ) / (k : ℝ)) hr0 hr1)
        (hypCirclePt r (2 * Real.pi * (b : ℝ) / (k : ℝ)) hr0 hr1) =
      Real.arcosh (1 + 8 * r ^ 2 *
        Real.sin (Real.pi * (((b : ℝ) - (a : ℝ)) / (k : ℝ))) ^ 2 / (1 - r ^ 2) ^ 2) := by
  have harg : (2 * Real.pi * (b : ℝ) / (k : ℝ) - 2 * Real.pi * (a : ℝ) / (k : ℝ)) / 2 =
      Real.pi * (((b : ℝ) - (a : ℝ)) / (k : ℝ)) := by ring
  rw [hypCirclePt_croftonDist, harg]

private lemma sin_pi_div_k_periodic (k : ℕ) (hk : 0 < k) (d : ℝ) :
    Real.sin (Real.pi * ((d - (k : ℝ)) / (k : ℝ))) ^ 2 =
      Real.sin (Real.pi * (d / (k : ℝ))) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show Real.pi * ((d - (k : ℝ)) / (k : ℝ)) = Real.pi * (d / (k : ℝ)) - Real.pi by
    field_simp [hk0], Real.sin_sub_pi]
  ring

private lemma sin_pi_div_k_neg (d : ℝ) :
    Real.sin (Real.pi * (-d)) ^ 2 = Real.sin (Real.pi * d) ^ 2 := by
  rw [mul_neg, Real.sin_neg]
  ring

theorem hypRegularPolygon_croftonWidth (k : ℕ) (hk : 3 ≤ k) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    let emb := hypRegularPolygon k hk r hr0 hr1
    let L := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
    croftonWidth (Finset.univ.map emb) = ((k : ℝ) / 2) * L := by
  intro emb L
  have hk_pos : 0 < k := by omega
  have hemb : ∀ j : Fin k, emb j = hypCirclePt r (2 * Real.pi * (j : ℝ) / (k : ℝ)) hr0 hr1 :=
    fun _ => rfl
  have himg : Finset.univ.map emb = Finset.univ.image (fun i : Fin k => emb i) := by
    ext z; simp [emb]
  rw [himg, croftonWidth_convex_polygon hk (fun i => emb i)
    (fun i => measurableSet_hypSide_false _)
    (by rw [hypRegularPolygon_nonConvexWalls_empty k hk r hr0 hr1, measure_empty])]
  have hstep : ∀ i : Fin k,
      croftonDist (emb i) (emb (cyclicNext k hk_pos i)) = L := by
    intro i
    rw [hemb i, hemb (cyclicNext k hk_pos i)]
    rw [hypCirclePt_croftonDist_step k hk_pos r hr0 hr1]
    dsimp [cyclicNext, L]
    by_cases hlast : i.val + 1 = k
    · rw [hlast, Nat.mod_self, Nat.cast_zero]
      have hid : (0 - (i : ℝ)) / (k : ℝ) = ((1 : ℝ) - (k : ℝ)) / (k : ℝ) := by
        have hsum : (i.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hlast
        have hi : (i : ℝ) = (k : ℝ) - 1 := by linarith
        rw [hi]; ring
      rw [hid, sin_pi_div_k_periodic k hk_pos 1, mul_one_div]
    · have hlt : i.val + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
      have harg : Real.pi * (((i : ℝ) + 1 - (i : ℝ)) / (k : ℝ)) = Real.pi / (k : ℝ) := by ring
      rw [harg]
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private def delIdx (k : ℕ) (m : Fin k) (i : Fin (k - 1)) : Fin k :=
  ⟨if i.val < m.val then i.val else i.val + 1, by split_ifs <;> omega⟩

theorem hypRegularPolygon_erase_croftonWidth (k : ℕ) (hk : 4 ≤ k) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (m : Fin k) :
    let emb := hypRegularPolygon k (by omega) r hr0 hr1
    let L := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
    let D := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
    croftonWidth ((Finset.univ.erase m).map emb) = (1 / 2 : ℝ) * (((k : ℝ) - 2) * L + D) := by
  intro emb L D
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have hemb : ∀ j : Fin k, emb j = hypCirclePt r (2 * Real.pi * (j : ℝ) / (k : ℝ)) hr0 hr1 :=
    fun _ => rfl
  let dI := delIdx k m
  have hdI_mono : StrictMono dI := by
    intro i j hij
    simp only [dI, delIdx, Fin.lt_def] at hij ⊢
    split_ifs <;> omega
  have hdI_ne : ∀ i : Fin (k - 1), dI i ≠ m := by
    intro i h
    have := congrArg Fin.val h
    dsimp [dI, delIdx] at this
    split_ifs at this <;> omega
  have himg : (Finset.univ.erase m).map emb =
      Finset.univ.image (fun i : Fin (k - 1) => hypCirclePt r (2 * Real.pi * (dI i : ℝ) / (k : ℝ)) hr0 hr1) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and, Finset.mem_image]
    constructor
    · rintro ⟨x, hxm, rfl⟩
      by_cases hlt : x.val < m.val
      · refine ⟨⟨x.val, by omega⟩, ?_⟩
        rw [hemb x]
        exact congrArg (fun a : Fin k => hypCirclePt r (2 * Real.pi * (a : ℝ) / (k : ℝ)) hr0 hr1)
          (Fin.ext (by dsimp [dI, delIdx]; rw [ite_eq_left hlt]))
      · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
        rw [hemb x]
        have hxgt : m.val < x.val := by
          have : x.val ≠ m.val := fun h => hxm.1 (Fin.ext h)
          omega
        exact congrArg (fun a : Fin k => hypCirclePt r (2 * Real.pi * (a : ℝ) / (k : ℝ)) hr0 hr1)
          (Fin.ext (by dsimp [dI, delIdx]; rw [ite_eq_right (by omega)]; omega))
    · rintro ⟨i, rfl⟩
      exact ⟨dI i, ⟨hdI_ne i, trivial⟩, rfl⟩
  rw [himg, croftonWidth_convex_polygon (by omega : 3 ≤ k - 1)
    (fun i => hypCirclePt r (2 * Real.pi * (dI i : ℝ) / (k : ℝ)) hr0 hr1)
    (fun i => measurableSet_hypSide_false _)
    (by
      rw [hypCircle_sorted_nonConvexWalls_empty (by omega) r hr0 hr1 _
        (by
          intro i j hij
          have hs : (dI i : ℝ) < (dI j : ℝ) := by exact_mod_cast hdI_mono hij
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs (by positivity)) hkR)
        (by
          intro i
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
          have hm_lt : (dI i : ℝ) < (k : ℝ) := by exact_mod_cast (dI i).isLt
          exact ⟨by positivity, (div_lt_iff₀ hkR).mpr (by nlinarith [Real.pi_pos])⟩), measure_empty])]
  let iJump : Fin (k - 1) := if hm0 : m.val = 0 then ⟨k - 2, by omega⟩ else ⟨m.val - 1, by omega⟩
  have hterm : ∀ i : Fin (k - 1),
      croftonDist (hypCirclePt r (2 * Real.pi * (dI i : ℝ) / (k : ℝ)) hr0 hr1)
          (hypCirclePt r (2 * Real.pi * (dI (cyclicNext (k - 1) hk1_pos i) : ℝ) / (k : ℝ)) hr0 hr1) =
        if i = iJump then D else L := by
    intro i
    rw [hypCirclePt_croftonDist_step k hk_pos r hr0 hr1]
    by_cases hiJ : i = iJump
    · rw [ite_eq_left hiJ]
      subst hiJ
      dsimp [D, iJump]
      split_ifs with hm0
      · have hd1 : (dI ⟨k - 2, by omega⟩).val = k - 1 := by
          dsimp [dI, delIdx]; rw [ite_eq_right (by omega)]; omega
        have hnxt : cyclicNext (k - 1) hk1_pos ⟨k - 2, by omega⟩ = ⟨0, hk1_pos⟩ := by
          ext; dsimp [cyclicNext]; rw [show k - 2 + 1 = k - 1 by omega, Nat.mod_self]
        rw [hnxt]
        have hd2 : (dI ⟨0, hk1_pos⟩).val = 1 := by
          dsimp [dI, delIdx]; rw [ite_eq_right (by omega)]
        rw [hd1, hd2, Nat.cast_one]
        have hid : ((1 : ℝ) - ((k - 1 : ℕ) : ℝ)) / (k : ℝ) = ((2 : ℝ) - (k : ℝ)) / (k : ℝ) := by
          have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            have : (k - 1 : ℕ) + 1 = k := by omega
            have hR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
            linarith
          rw [hksub]; ring
        rw [hid, sin_pi_div_k_periodic k hk_pos 2]
        rw [show Real.pi * ((2 : ℝ) / (k : ℝ)) = 2 * Real.pi / (k : ℝ) by ring]
      · have hd1 : (dI ⟨m.val - 1, by omega⟩).val = m.val - 1 := by
          dsimp [dI, delIdx]; rw [ite_eq_left (by omega)]
        by_cases hmlast : m.val = k - 1
        · have hnxt : cyclicNext (k - 1) hk1_pos ⟨m.val - 1, by omega⟩ = ⟨0, hk1_pos⟩ := by
            ext; dsimp [cyclicNext]; rw [show m.val - 1 + 1 = k - 1 by omega, Nat.mod_self]
          rw [hnxt]
          have hd2 : (dI ⟨0, hk1_pos⟩).val = 0 := by
            dsimp [dI, delIdx]; rw [ite_eq_left (by omega)]
          rw [hd1, hd2, Nat.cast_zero]
          have hid : ((0 : ℝ) - ((m.val - 1 : ℕ) : ℝ)) / (k : ℝ) =
              -((k : ℝ) - 2) / (k : ℝ) := by
            have h2 : ((m.val - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
              have : (m.val - 1 : ℕ) + 2 = k := by omega
              have hR : ((m.val - 1 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast this
              linarith
            rw [h2]; ring
          rw [hid, show -((k : ℝ) - 2) / (k : ℝ) = -(((k : ℝ) - 2) / (k : ℝ)) by ring,
              sin_pi_div_k_neg]
          have hid2 : ((k : ℝ) - 2) / (k : ℝ) = -(((2 : ℝ) - (k : ℝ)) / (k : ℝ)) := by ring
          rw [hid2, sin_pi_div_k_neg, sin_pi_div_k_periodic k hk_pos 2]
          rw [show Real.pi * ((2 : ℝ) / (k : ℝ)) = 2 * Real.pi / (k : ℝ) by ring]
        · have hnxt : cyclicNext (k - 1) hk1_pos ⟨m.val - 1, by omega⟩ = ⟨m.val, by omega⟩ := by
            ext; dsimp [cyclicNext]; rw [show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hnxt]
          have hd2 : (dI ⟨m.val, by omega⟩).val = m.val + 1 := by
            dsimp [dI, delIdx]; rw [ite_eq_right (by omega)]
          rw [hd1, hd2, Nat.cast_add, Nat.cast_one]
          have hm1 : ((m.val - 1 : ℕ) : ℝ) = (m.val : ℝ) - 1 := by
            have : (m.val - 1 : ℕ) + 1 = m.val := by omega
            have hR : ((m.val - 1 : ℕ) : ℝ) + 1 = (m.val : ℝ) := by exact_mod_cast this
            linarith
          rw [hm1]
          rw [show Real.pi * (((m : ℝ) + 1 - ((m : ℝ) - 1)) / (k : ℝ)) = 2 * Real.pi / (k : ℝ) by ring]
    · rw [ite_eq_right hiJ]
      dsimp [L]
      by_cases hlast : i.val + 1 = k - 1
      · have hm_ne0 : m.val ≠ 0 := by
          intro hm0
          apply hiJ; apply Fin.ext
          change i.val = (if hm0' : m.val = 0 then (⟨k - 2, by omega⟩ : Fin (k - 1)) else ⟨m.val - 1, by omega⟩).val
          rw [dite_eq_left hm0]; exact (by omega : i.val = k - 2)
        have hm_ne_last : m.val ≠ k - 1 := by
          intro hml
          apply hiJ; apply Fin.ext
          change i.val = (if hm0' : m.val = 0 then (⟨k - 2, by omega⟩ : Fin (k - 1)) else ⟨m.val - 1, by omega⟩).val
          rw [dite_eq_right hm_ne0]; exact (by omega : i.val = m.val - 1)
        have hnxt : cyclicNext (k - 1) hk1_pos i = ⟨0, hk1_pos⟩ := by
          ext; dsimp [cyclicNext]; rw [hlast, Nat.mod_self]
        rw [hnxt]
        have hd1 : (dI i).val = k - 1 := by
          dsimp [dI, delIdx]; rw [ite_eq_right (by omega)]; omega
        have hd2 : (dI ⟨0, hk1_pos⟩).val = 0 := by
          dsimp [dI, delIdx]; rw [ite_eq_left (by omega)]
        rw [hd1, hd2, Nat.cast_zero]
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          have : (k - 1 : ℕ) + 1 = k := by omega
          have hR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
          linarith
        rw [hk1]
        have hid : ((0 : ℝ) - ((k : ℝ) - 1)) / (k : ℝ) = ((1 : ℝ) - (k : ℝ)) / (k : ℝ) := by ring
        rw [hid, sin_pi_div_k_periodic k hk_pos 1]
        rw [show Real.pi * ((1 : ℝ) / (k : ℝ)) = Real.pi / (k : ℝ) by ring]
      · have hi_lt : i.val + 1 < k - 1 := by omega
        have hnxt : cyclicNext (k - 1) hk1_pos i = ⟨i.val + 1, hi_lt⟩ := by
          ext; dsimp [cyclicNext]; exact Nat.mod_eq_of_lt hi_lt
        rw [hnxt]
        have hdiff_one : (dI ⟨i.val + 1, hi_lt⟩).val = (dI i).val + 1 := by
          have hne_jump : i.val + 1 ≠ m.val := by
            intro heq
            apply hiJ; apply Fin.ext
            have hm0 : m.val ≠ 0 := by omega
            change i.val = (if hm0' : m.val = 0 then (⟨k - 2, by omega⟩ : Fin (k - 1)) else ⟨m.val - 1, by omega⟩).val
            rw [dite_eq_right hm0]; exact (by omega : i.val = m.val - 1)
          dsimp [dI, delIdx]
          split_ifs <;> omega
        rw [hdiff_one, Nat.cast_add, Nat.cast_one]
        rw [show Real.pi * ((((dI i : ℕ) : ℝ) + 1 - ((dI i : ℕ) : ℝ)) / (k : ℝ)) = Real.pi / (k : ℝ) by ring]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iJump), ite_eq_left rfl]
  have hsum_er : ∑ x ∈ Finset.univ.erase iJump, (if x = iJump then D else L) =
      ((k : ℝ) - 2) * L := by
    have hcongr : ∑ x ∈ Finset.univ.erase iJump, (if x = iJump then D else L) =
        ∑ _x ∈ Finset.univ.erase iJump, L :=
      Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    have hcard_er : (Finset.univ.erase iJump : Finset (Fin (k - 1))).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      have : (k - 2 : ℕ) + 2 = k := by omega
      have hR : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast this
      linarith
    rw [hcongr, Finset.sum_const, hcard_er, nsmul_eq_mul, hk2]
  rw [hsum_er]
  ring

/-- **Concrete Finite-`ℍ` Regular Pentagon Witness (`k = 5, r = 9999/10000, d = 5000`):**
At concrete finite coordinates on `UpperHalfPlane`, 4-party `littleCWK 5 5000` fails to
mimic 5-party GHZ `D_{0..4}(5000)` strictly for every `sys : CroftonSpectralSystem UpperHalfPlane`.
(The exact finite-`ℍ` crossover for `r = 9999/10000` is `d* = 4827 < 5000`, whereas flat `ℝ²`
requires `d*_𝔼(5) = 1,411,354,586`.) -/
theorem hypRegularPentagon_strict_separation_at_5000
    (sys : CroftonSpectralSystem UpperHalfPlane) :
    let emb := hypRegularPolygon 5 (by norm_num) (9999 / 10000) (by norm_num) (by norm_num)
    softRank sys emb (littleCWK 5 5000) <
      softRank sys emb (PlacedTensor.sharedIndex Finset.univ 5000) := by
  intro emb
  let r : ℝ := 9999 / 10000
  let L : ℝ := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / 5) ^ 2 / (1 - r ^ 2) ^ 2)
  let D : ℝ := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / 5) ^ 2 / (1 - r ^ 2) ^ 2)
  let cL : ℝ := 1 + 8 * r ^ 2 * Real.sin (Real.pi / 5) ^ 2 / (1 - r ^ 2) ^ 2
  let cD : ℝ := 1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / 5) ^ 2 / (1 - r ^ 2) ^ 2
  have hcos5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hsin5_sq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    rw [Real.sin_sq, hcos5]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hcos5_sq : Real.cos (Real.pi / 5) ^ 2 = (3 + Real.sqrt 5) / 8 := by
    rw [hcos5]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsin25_sq : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul, mul_pow, mul_pow,
        hsin5_sq, hcos5_sq]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsqrt5_lt : Real.sqrt 5 < 2.2361 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt5_gt : 2.236 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hcL_gt : 69090000 < cL := by
    have hsin_lb : 0.34548 < Real.sin (Real.pi / 5) ^ 2 := by linarith [hsin5_sq, hsqrt5_lt]
    have hden : (1 - r ^ 2) ^ 2 = (1 - (9999 / 10000 : ℝ) ^ 2) ^ 2 := rfl
    have hterm : 69089999 < 8 * r ^ 2 * Real.sin (Real.pi / 5) ^ 2 / (1 - r ^ 2) ^ 2 := by
      have hr2 : r ^ 2 = (9999 / 10000 : ℝ) ^ 2 := rfl
      have hden_pos : 0 < (1 - r ^ 2) ^ 2 := by dsimp [r]; norm_num
      rw [lt_div_iff₀ hden_pos]
      dsimp [r]
      nlinarith
    linarith [show cL = 1 + 8 * r ^ 2 * Real.sin (Real.pi / 5) ^ 2 / (1 - r ^ 2) ^ 2 from rfl]
  have hcL_gt1 : 1 < cL := by linarith
  have hL_pos : 0 < L := Real.arcosh_pos hcL_gt1
  have hcoshL : Real.cosh L = cL := Real.cosh_arcosh hcL_gt1.le
  have hL_gt_18_5 : (37 / 2 : ℝ) < L := by
    refine (Real.cosh_strictMonoOn.lt_iff_lt (by norm_num) hL_pos.le).mp ?_
    rw [hcoshL]
    have hexp_half : Real.exp (37 / 2) < 138000000 := by
      have hexp37 : Real.exp (37 / 2) ^ 2 = Real.exp 37 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hexp37_lt : Real.exp 37 < (138000000 : ℝ) ^ 2 := by
        rw [show (37 : ℝ) = ((37 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
        calc
          (Real.exp 1) ^ 37 < (2.7182818286 : ℝ) ^ 37 :=
            pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)
          _ < (138000000 : ℝ) ^ 2 := by norm_num
      have hsq : Real.exp (37 / 2) ^ 2 < (138000000 : ℝ) ^ 2 := by linarith
      nlinarith [Real.exp_pos (37 / 2)]
    have hexp_neg : Real.exp (-(37 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hcosh_lt : Real.cosh (37 / 2) = (Real.exp (37 / 2) + Real.exp (-(37 / 2))) / 2 :=
      Real.cosh_eq _
    linarith
  have hcD_gt1 : 1 < cD := by
    have hsin25_pos : 0 < Real.sin (2 * Real.pi / 5) ^ 2 := by linarith [hsin25_sq, hsqrt5_gt]
    have hden_pos : 0 < (1 - r ^ 2) ^ 2 := by dsimp [r]; norm_num
    have hterm_pos : 0 < 8 * r ^ 2 * Real.sin (2 * Real.pi / 5) ^ 2 / (1 - r ^ 2) ^ 2 := by positivity
    linarith [show cD = 1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / 5) ^ 2 / (1 - r ^ 2) ^ 2 from rfl]
  have hD_pos : 0 < D := Real.arcosh_pos hcD_gt1
  have hcoshD : Real.cosh D = cD := Real.cosh_arcosh hcD_gt1.le
  have hD_lt : D < L + 1 := by
    refine (Real.cosh_strictMonoOn.lt_iff_lt hD_pos.le (add_nonneg hL_pos.le zero_le_one)).mp ?_
    rw [hcoshD]
    have hsin_ratio : Real.sin (2 * Real.pi / 5) ^ 2 =
        4 * Real.cos (Real.pi / 5) ^ 2 * Real.sin (Real.pi / 5) ^ 2 := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]
      ring
    have hcD_eq : cD = 1 + 4 * Real.cos (Real.pi / 5) ^ 2 * (cL - 1) := by
      dsimp [cD, cL]
      rw [hsin_ratio]
      ring
    have h4cos_lt : 4 * Real.cos (Real.pi / 5) ^ 2 < 2.62 := by
      rw [hcos5_sq]
      linarith
    have hcD_lt : cD < 2.62 * cL := by
      rw [hcD_eq]
      nlinarith
    have hexp1_lb : (2.71 : ℝ) < Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 6
      have hcalc : (∑ k ∈ Finset.range 6, (1 : ℝ) ^ k / k.factorial) = 163 / 60 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      linarith
    have hexpL_gt : 2 * cL - 1 < Real.exp L := by
      have hsum : Real.exp L + Real.exp (-L) = 2 * cL := by
        rw [← hcoshL, Real.cosh_eq]; ring
      have hexp_neg_lt : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hL_pos])
      linarith
    have hcosh_L1_gt : Real.exp 1 * (cL - 1 / 2) < Real.cosh (L + 1) := by
      have hpos : Real.exp (-L - 1) > 0 := Real.exp_pos _
      have heq : Real.cosh (L + 1) = (Real.exp (L + 1) + Real.exp (-L - 1)) / 2 := by
        rw [Real.cosh_eq]; ring_nf
      rw [Real.exp_add] at heq
      have h1 : Real.exp 1 * (cL - 1 / 2) < Real.exp 1 * (Real.exp L / 2) :=
        mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos 1)
      linarith
    have h262_lt : 2.62 * cL < 2.71 * (cL - 1 / 2) := by linarith
    have h271_lt : 2.71 * (cL - 1 / 2) < Real.exp 1 * (cL - 1 / 2) :=
      mul_lt_mul_of_pos_right hexp1_lb (by linarith)
    linarith
  have hΔ5 : croftonWidth (Finset.univ.map emb) = (5 / 2 : ℝ) * L :=
    hypRegularPolygon_croftonWidth 5 (by norm_num) r (by norm_num) (by norm_num)
  have hΔ5_pos : 0 < croftonWidth (Finset.univ.map emb) := by rw [hΔ5]; positivity
  have hsub : ∀ m : Fin 5, croftonWidth ((Finset.univ.erase m).map emb) ≤ (3 * L + D) / 2 := by
    intro m
    rw [hypRegularPolygon_erase_croftonWidth 5 (by norm_num) r (by norm_num) (by norm_num) m]
    change (1 / 2 : ℝ) * (((5 : ℝ) - 2) * L + D) ≤ (3 * L + D) / 2
    linarith
  obtain ⟨hCW_le, hGHZ_eq⟩ :=
    cwk_softRank_le sys (by norm_num : 3 ≤ 5) (by norm_num : 2 ≤ 5000) emb ((3 * L + D) / 2) hΔ5_pos hsub
  have hΔ4_lt : (3 * L + D) / 2 < (75 / 37 : ℝ) * L := by linarith
  have hlog4999_pos : 0 < Real.logb 2 (4999 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hpow_lt : ((4999 : ℝ) ^ 30 * (5 : ℝ) ^ 37) < (5000 : ℝ) ^ 37 := by norm_num
  have hlog_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hpow_lt
  rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog_pow
  norm_num at hlog_pow
  have hlog_gap : (75 / 37 : ℝ) * Real.logb 2 (4999 : ℝ) + (5 / 2 : ℝ) * Real.logb 2 (5 : ℝ) <
      (5 / 2 : ℝ) * Real.logb 2 (5000 : ℝ) := by
    linarith
  have hmul_gap : ((75 / 37 : ℝ) * L) * Real.logb 2 (4999 : ℝ) +
      ((5 / 2 : ℝ) * L) * Real.logb 2 (5 : ℝ) < ((5 / 2 : ℝ) * L) * Real.logb 2 (5000 : ℝ) := by
    nlinarith
  have hCW_lt : ((3 * L + D) / 2) * Real.logb 2 (4999 : ℝ) +
      ((5 / 2 : ℝ) * L) * Real.logb 2 (5 : ℝ) < ((5 / 2 : ℝ) * L) * Real.logb 2 (5000 : ℝ) := by
    nlinarith
  rw [hΔ5] at hCW_le hGHZ_eq
  norm_num at hCW_le hGHZ_eq
  linarith

/-- **Flat Euclidean Pentagon Non-Separation at `d = 5000` (`k = 5`):**
In flat `ℝ²`, the regular pentagon has `Δ_5 = (5/2) L` and `Δ_4 = (3/2 + cos(π/5)) L`,
so the `littleCWK 5 d` spectral upper bound still exceeds 5-party GHZ `5/2 · L log₂ d`
at `d = 5000` (flat separation requires `d ≥ 1,411,354,586`). -/
theorem cw5_flat_no_separation_at_5000 (L : ℝ) (hL : 0 < L) :
    ((5 / 2 : ℝ) * L) * Real.logb 2 (5000 : ℝ) <
      ((3 / 2 + Real.cos (Real.pi / 5)) * L) * Real.logb 2 (4999 : ℝ) +
        ((5 / 2 : ℝ) * L) * Real.logb 2 (5 : ℝ) := by
  have hcos_gt : (3 / 4 : ℝ) < Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]
    have hsqrt5 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hcoeff_gt : (9 / 4 : ℝ) < 3 / 2 + Real.cos (Real.pi / 5) := by linarith
  have hpow : (5000 : ℝ) ^ 10 < (4999 : ℝ) ^ 9 * (5 : ℝ) ^ 10 := by norm_num
  have hlog_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hpow
  rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog_pow
  norm_num at hlog_pow
  have hlog9 : (5 / 2 : ℝ) * Real.logb 2 (5000 : ℝ) <
      (9 / 4 : ℝ) * Real.logb 2 (4999 : ℝ) + (5 / 2 : ℝ) * Real.logb 2 (5 : ℝ) := by
    linarith
  have hlog4999 : 0 < Real.logb 2 (4999 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hmul1 : (9 / 4 : ℝ) * L * Real.logb 2 (4999 : ℝ) <
      (3 / 2 + Real.cos (Real.pi / 5)) * L * Real.logb 2 (4999 : ℝ) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcoeff_gt hL) hlog4999
  have hmul2 : ((5 / 2 : ℝ) * L) * Real.logb 2 (5000 : ℝ) <
      (9 / 4 : ℝ) * L * Real.logb 2 (4999 : ℝ) + ((5 / 2 : ℝ) * L) * Real.logb 2 (5 : ℝ) := by
    nlinarith
  linarith

/-!
## 6. Universal All-`k ≥ 4` Finite-`ℍ` vs. Flat Separation Window at `d = k ^ (k + 1)`
-/

/-- Universal chord-to-side excess bound: for all `x > 0` and `c > 1`,
`arcosh (1 + c * x) < arcosh (1 + x) + log c`. -/
theorem arcosh_one_add_mul_lt {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Real.arcosh (1 + c * x) < Real.arcosh (1 + x) + Real.log c := by
  let a : ℝ := Real.arcosh (1 + x)
  have h1x_gt : 1 < 1 + x := by linarith
  have ha_pos : 0 < a := Real.arcosh_pos h1x_gt
  have hcosha : Real.cosh a = 1 + x := Real.cosh_arcosh h1x_gt.le
  have h1cx_gt : 1 < 1 + c * x := by nlinarith
  have hL_nn : 0 ≤ Real.arcosh (1 + c * x) := Real.arcosh_nonneg h1cx_gt.le
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  have hR_nn : 0 ≤ a + Real.log c := by linarith
  refine (Real.cosh_strictMonoOn.lt_iff_lt hL_nn hR_nn).mp ?_
  rw [Real.cosh_arcosh h1cx_gt.le]
  let E : ℝ := Real.exp a
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr ha_pos
  have hE_pos : 0 < E := by linarith
  have hc_pos : 0 < c := by linarith
  have hExp_neg : Real.exp (-a) = E⁻¹ := Real.exp_neg a
  have hx_eq : x = (E + E⁻¹) / 2 - 1 := by
    have hce := Real.cosh_eq a
    rw [hcosha, hExp_neg] at hce
    linarith
  have hcosh_sum : Real.cosh (a + Real.log c) = (c * E + c⁻¹ * E⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_add, Real.exp_log hc_pos,
      show -(a + Real.log c) = -a + -Real.log c by ring, Real.exp_add,
      Real.exp_neg, Real.exp_neg, Real.exp_log hc_pos]
    ring
  rw [hcosh_sum, hx_eq]
  have hdiff_num : 0 < (c - 1) * (2 * c * E - (c + 1)) := by
    have h1 : 0 < c - 1 := by linarith
    have h2 : 0 < 2 * c * E - (c + 1) := by nlinarith
    exact mul_pos h1 h2
  have hgap : (c * E + c⁻¹ * E⁻¹) / 2 - (1 + c * ((E + E⁻¹) / 2 - 1)) =
      ((c - 1) * (2 * c * E - (c + 1))) / (2 * c * E) := by
    field_simp [hE_pos.ne', hc_pos.ne']
    ring
  have hgap_pos : 0 < (c * E + c⁻¹ * E⁻¹) / 2 - (1 + c * ((E + E⁻¹) / 2 - 1)) := by
    rw [hgap]
    exact div_pos hdiff_num (by positivity)
  linarith

/-- For every `k ≥ 4` and any Poincaré radius `r ∈ (0, 1)`, the finite chord distance `D(k, r)`
obeys `D(k, r) < L(k, r) + 2 * log 2` identically. -/
theorem hypRegularPolygon_chord_lt_side_add_two_log_two {k : ℕ} (hk : 4 ≤ k)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.arcosh (1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2) <
      Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2) +
        2 * Real.log 2 := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hθ_pos : 0 < Real.pi / (k : ℝ) := div_pos Real.pi_pos (by linarith)
  have hθ_le_pi4 : Real.pi / (k : ℝ) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hkR
  have hθ_lt_pi : Real.pi / (k : ℝ) < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / (k : ℝ)) := by
    rw [← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hθ_pos.le, hθ_lt_pi.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le_pi4
  have hcos_lt_one : Real.cos (Real.pi / (k : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (k : ℝ)) := by linarith [Real.sqrt_nonneg 2]
  have hc_gt1 : 1 < 4 * Real.cos (Real.pi / (k : ℝ)) ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmul : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos (Real.pi / (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcos_ge 2
    nlinarith
  have hc_lt4 : 4 * Real.cos (Real.pi / (k : ℝ)) ^ 2 < 4 := by
    nlinarith
  have hx_pos : 0 < 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 := by
    have hden_pos : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    positivity
  have hmul_eq :
      8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 =
        (4 * Real.cos (Real.pi / (k : ℝ)) ^ 2) *
          (8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2) := by
    rw [show 2 * Real.pi / (k : ℝ) = 2 * (Real.pi / (k : ℝ)) by ring, Real.sin_two_mul]
    ring
  rw [hmul_eq]
  have hlt := arcosh_one_add_mul_lt hx_pos hc_gt1
  have hlog_lt : Real.log (4 * Real.cos (Real.pi / (k : ℝ)) ^ 2) < 2 * Real.log 2 := by
    have h1 : Real.log (4 * Real.cos (Real.pi / (k : ℝ)) ^ 2) < Real.log 4 :=
      Real.log_lt_log (by linarith) hc_lt4
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  linarith

/-- Explicit closed-form Poincaré disk radius `1 - 1 / (k * 2^(k + 2))` guaranteeing
finite hyperbolic Steiner ratio `γ_hyp(k, r) > (k + 1) / k` for every `k ≥ 4`. -/
def hypSepRadius (k : ℕ) : ℝ :=
  1 - 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 2))

lemma hypSepRadius_pos {k : ℕ} (hk : 4 ≤ k) : 0 < hypSepRadius k := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    have h1 : (2 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (k + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hden : (2 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (k + 2) := by nlinarith
  dsimp [hypSepRadius]
  have : 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 2)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith

lemma hypSepRadius_lt_one {k : ℕ} (hk : 4 ≤ k) : hypSepRadius k < 1 := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < (k : ℝ) * (2 : ℝ) ^ (k + 2) := by positivity
  dsimp [hypSepRadius]
  have : 0 < 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 2)) := div_pos zero_lt_one hden_pos
  linarith

/-- For every `k ≥ 4`, at radius `r = hypSepRadius k`, the finite hyperbolic `k`-gon satisfies
`((k - 2) * L + D) < (k^2 / (k + 1)) * L`, i.e., `γ_hyp(k, r) > (k + 1) / k`. -/
theorem exists_finite_hypRegularPolygon_gamma_ge {k : ℕ} (hk : 4 ≤ k) :
    let r := hypSepRadius k
    let L := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
    let D := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
    ((k : ℝ) - 2) * L + D < ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * L := by
  intro r L D
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hr0 : 0 < r := hypSepRadius_pos hk
  have hr1 : r < 1 := hypSepRadius_lt_one hk
  have hr_half : (1 / 2 : ℝ) ≤ r := by
    have h1 : (16 : ℝ) ≤ (2 : ℝ) ^ (k + 2) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 6 ≤ k + 2))
    have hden : (2 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (k + 2) := by nlinarith
    have : 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 2)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hden
    dsimp [r, hypSepRadius]
    linarith
  have hD_lt := hypRegularPolygon_chord_lt_side_add_two_log_two hk hr0 hr1
  have hsin_lb : 2 / (k : ℝ) ≤ Real.sin (Real.pi / (k : ℝ)) := by
    have hle : Real.pi / (k : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hj := Real.mul_le_sin (div_nonneg Real.pi_pos.le hk_pos.le) hle
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmul : 2 / Real.pi * (Real.pi / (k : ℝ)) = 2 / (k : ℝ) := by field_simp [hpi_ne]
    linarith
  have hsin_sq : 4 / (k : ℝ) ^ 2 ≤ Real.sin (Real.pi / (k : ℝ)) ^ 2 := by
    have : (2 / (k : ℝ)) ^ 2 ≤ Real.sin (Real.pi / (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_lb 2
    linarith [show (2 / (k : ℝ)) ^ 2 = 4 / (k : ℝ) ^ 2 by ring]
  have h1mr : 1 - r = 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 2)) := by
    dsimp [r, hypSepRadius]
    ring
  have h1pr_lt : 1 + r < 2 := by linarith
  have hden_lt : (1 - r ^ 2) ^ 2 < 4 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 4)) := by
    have hfact : (1 - r ^ 2) ^ 2 = (1 - r) ^ 2 * (1 + r) ^ 2 := by ring
    have h1pr_sq : (1 + r) ^ 2 < 4 := by nlinarith
    have h1mr_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
    have h1mr_eq : (1 - r) ^ 2 = 1 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 4)) := by
      rw [h1mr, one_div, inv_pow, mul_pow, ← pow_mul, show (k + 2) * 2 = 2 * k + 4 by ring]
      ring
    have hmul := mul_lt_mul_of_pos_left h1pr_sq h1mr_pos
    have h4eq : 1 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 4)) * 4 =
        4 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 4)) := by ring
    rw [h1mr_eq, h4eq] at hmul
    rw [hfact, h1mr_eq]
    exact hmul
  have hden_pos : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
  have hnum_ge : 8 / (k : ℝ) ^ 2 ≤ 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 := by
    have hr_sq : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
    have hmul_le : 8 * (1 / 4 : ℝ) * (4 / (k : ℝ) ^ 2) ≤ 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 := by
      gcongr
    have heq : 8 * (1 / 4 : ℝ) * (4 / (k : ℝ) ^ 2) = 8 / (k : ℝ) ^ 2 := by ring
    linarith
  have hx_gt : (2 : ℝ) ^ (2 * k + 5) <
      8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 := by
    have hquot : (8 / (k : ℝ) ^ 2) / (4 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 4))) =
        (2 : ℝ) ^ (2 * k + 5) := by
      have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := by positivity
      rw [show 2 * k + 5 = (2 * k + 4) + 1 by ring, pow_succ]
      field_simp [hk2_ne]
      ring
    have hstep1 : (8 / (k : ℝ) ^ 2) / (4 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 4))) <
        (8 / (k : ℝ) ^ 2) / (1 - r ^ 2) ^ 2 :=
      div_lt_div_of_pos_left (by positivity) hden_pos hden_lt
    have hstep2 : (8 / (k : ℝ) ^ 2) / (1 - r ^ 2) ^ 2 ≤
        8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right hnum_ge hden_pos.le
    linarith
  have hcL_gt1 : 1 < 1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 5) := by positivity
    linarith
  have hL_pos : 0 < L := Real.arcosh_pos hcL_gt1
  have hcosha : Real.cosh L =
      1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 :=
    Real.cosh_arcosh hcL_gt1.le
  have hL_gt_bound : ((k : ℝ) + 1) * (2 * Real.log 2) < L := by
    have hR_nn : 0 ≤ ((k : ℝ) + 1) * (2 * Real.log 2) := by
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      positivity
    refine (Real.cosh_strictMonoOn.lt_iff_lt hR_nn hL_pos.le).mp ?_
    rw [hcosha]
    have hexp_eq : Real.exp (((k : ℝ) + 1) * (2 * Real.log 2)) = (2 : ℝ) ^ (2 * k + 2) := by
      rw [show ((k : ℝ) + 1) * (2 * Real.log 2) = (((2 * k + 2 : ℕ) : ℝ) * Real.log 2) by
        push_cast; ring, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have hcosh_le : Real.cosh (((k : ℝ) + 1) * (2 * Real.log 2)) ≤ (2 : ℝ) ^ (2 * k + 2) := by
      rw [Real.cosh_eq, Real.exp_neg, hexp_eq]
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 2) := one_le_pow₀ (by norm_num)
      have hinv : ((2 : ℝ) ^ (2 * k + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    have hpow_le : (2 : ℝ) ^ (2 * k + 2) ≤ (2 : ℝ) ^ (2 * k + 5) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
  have hstep : ((k : ℝ) + 1) * D < ((k : ℝ) + 2) * L := by
    have h1 : D - L < 2 * Real.log 2 := by linarith
    have h2 : ((k : ℝ) + 1) * (D - L) < ((k : ℝ) + 1) * (2 * Real.log 2) :=
      mul_lt_mul_of_pos_left h1 hk1_pos
    linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hk1_pos]
  nlinarith

/-- **Universal All-`k ≥ 4` Finite-`ℍ` Separation Window at `d = k ^ (k + 1)`:**
For every `k ≥ 4` and any `sys : CroftonSpectralSystem UpperHalfPlane`, on the explicit finite
hyperbolic regular `k`-gon `hypRegularPolygon k _ (hypSepRadius k)`, `littleCWK k (k ^ (k + 1))`
has strictly smaller `softRank` than `PlacedTensor.sharedIndex Finset.univ (k ^ (k + 1))`. -/
theorem all_k_finite_hyperbolic_separation_at_pow {k : ℕ} (hk : 4 ≤ k)
    (sys : CroftonSpectralSystem UpperHalfPlane) :
    let r := hypSepRadius k
    let emb := hypRegularPolygon k (by omega) r (hypSepRadius_pos hk) (hypSepRadius_lt_one hk)
    softRank sys emb (littleCWK k (k ^ (k + 1))) <
      softRank sys emb (PlacedTensor.sharedIndex Finset.univ (k ^ (k + 1))) := by
  intro r emb
  let d : ℕ := k ^ (k + 1)
  have hd_ge : 2 ≤ d := by
    have h1 : 4 ^ 5 ≤ k ^ (k + 1) :=
      Nat.le_trans (Nat.pow_le_pow_left hk 5) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  let L := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
  let D := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcL_gt1 : 1 < 1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 := by
    have hr0 := hypSepRadius_pos hk
    have hr1 := hypSepRadius_lt_one hk
    have hθ_pos : 0 < Real.pi / (k : ℝ) := div_pos Real.pi_pos (by linarith)
    have hθ_lt_pi : Real.pi / (k : ℝ) < Real.pi := by
      have : Real.pi / (k : ℝ) ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hkR
      linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have hden_pos : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    have hterm_pos : 0 < 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 := by positivity
    linarith
  have hL_pos : 0 < L := Real.arcosh_pos hcL_gt1
  have hΔk : croftonWidth (Finset.univ.map emb) = ((k : ℝ) / 2) * L :=
    hypRegularPolygon_croftonWidth k (by omega) r (hypSepRadius_pos hk) (hypSepRadius_lt_one hk)
  have hΔk_pos : 0 < croftonWidth (Finset.univ.map emb) := by rw [hΔk]; positivity
  have hsub : ∀ m : Fin k, croftonWidth ((Finset.univ.erase m).map emb) ≤ (((k : ℝ) - 2) * L + D) / 2 := by
    intro m
    rw [hypRegularPolygon_erase_croftonWidth k hk r (hypSepRadius_pos hk) (hypSepRadius_lt_one hk) m]
    linarith
  obtain ⟨hCW_le, hGHZ_eq⟩ :=
    cwk_softRank_le sys (by omega : 3 ≤ k) hd_ge emb ((((k : ℝ) - 2) * L + D) / 2) hΔk_pos hsub
  have hgamma := exists_finite_hypRegularPolygon_gamma_ge hk
  change ((k : ℝ) - 2) * L + D < ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * L at hgamma
  have hΔsub_lt : (((k : ℝ) - 2) * L + D) / 2 < ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * L := by
    calc (((k : ℝ) - 2) * L + D) / 2
        < (((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * L) / 2 := div_lt_div_of_pos_right hgamma zero_lt_two
      _ = ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * L := by
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hd1_lt_d : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
  have hlog_d1_lt : Real.logb 2 ((d - 1 : ℕ) : ℝ) < Real.logb 2 (d : ℝ) :=
    Real.logb_lt_logb (by norm_num) hd1_pos hd1_lt_d
  have hlog_d_eq : Real.logb 2 (d : ℝ) = ((k : ℝ) + 1) * Real.logb 2 (k : ℝ) := by
    dsimp [d]
    rw [Nat.cast_pow, Real.logb_pow]
    push_cast
    ring
  have hlog_k_pos : 0 < Real.logb 2 (k : ℝ) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hlog_d1_pos : 0 ≤ Real.logb 2 ((d - 1 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d - 1))
  have h1 : ((((k : ℝ) - 2) * L + D) / 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) ≤
      (((k : ℝ) - 2) * L + D) / 2 * Real.logb 2 (d : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_d1_lt.le (by
      have h0 := hsub ⟨0, by omega⟩
      have hw : 0 ≤ croftonWidth ((Finset.univ.erase ⟨0, by omega⟩).map emb) := by
        unfold croftonWidth; positivity
      exact hw.trans h0)
  have h2 : (((k : ℝ) - 2) * L + D) / 2 * Real.logb 2 (d : ℝ) <
      ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * L * Real.logb 2 (d : ℝ) :=
    mul_lt_mul_of_pos_right hΔsub_lt (by rw [hlog_d_eq]; positivity)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
  have hsimp : ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * L * (((k : ℝ) + 1) * Real.logb 2 (k : ℝ)) +
      ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ) =
      ((k : ℝ) / 2 * L) * (((k : ℝ) + 1) * Real.logb 2 (k : ℝ)) := by
    field_simp [hk1_ne]
  rw [hΔk] at hCW_le hGHZ_eq
  rw [← hlog_d_eq] at hsimp
  linarith

/-- **Universal All-`k ≥ 4` Flat Euclidean Non-Separation at `d = k ^ (k + 1)`:**
In flat `ℝ²`, at the exact same bond dimension `d = k ^ (k + 1)` where finite `ℍ` achieves strict
separation, the flat regular `k`-gon CW upper bound still strictly exceeds `k`-GHZ for every `k ≥ 4`. -/
theorem all_k_flat_no_separation_at_pow {k : ℕ} (hk : 4 ≤ k) {L : ℝ} (hL : 0 < L) :
    let d := k ^ (k + 1)
    ((k : ℝ) / 2 * L) * Real.logb 2 (d : ℝ) <
      (((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ))) / 2 * L) *
        Real.logb 2 ((d - 1 : ℕ) : ℝ) +
      ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ) := by
  intro d
  rcases eq_or_lt_of_le hk with rfl | hk5
  · have hflat := cw4_flat_upper_exceeds_ghz_of_le_12910 L hL (4 ^ 5) (by norm_num) (by norm_num)
    have hcos4 : Real.cos (Real.pi / ((4 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
      norm_num [Real.cos_pi_div_four]
    rw [hcos4]
    dsimp [d]
    norm_num at hflat ⊢
    linarith
  · have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    have hd_ge : 5 ^ 6 ≤ d :=
      Nat.le_trans (Nat.pow_le_pow_left hk5 6) (Nat.pow_le_pow_right (by omega) (by omega))
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hd_lt_2d1 : (d : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
      have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hd_gt2 : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 < d)
      linarith
    have hlog_d_lt : Real.logb 2 (d : ℝ) < 1 + Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 0 < d)) hd_lt_2d1
      rw [Real.logb_mul (by norm_num) hd1_pos.ne', Real.logb_self_eq_one (by norm_num)] at h
      exact h
    have hlog_k_gt2 : 2 < Real.logb 2 (k : ℝ) := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) < (k : ℝ))
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
        simp [Real.logb_self_eq_one]
      linarith
    have hlog_d_eq : Real.logb 2 (d : ℝ) = ((k : ℝ) + 1) * Real.logb 2 (k : ℝ) := by
      dsimp [d]
      rw [Nat.cast_pow, Real.logb_pow]
      push_cast
      ring
    have hlog_d1_gt : ((k : ℝ) + 1 / 2) * Real.logb 2 (k : ℝ) < Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
      linarith
    have hcos_lb : 1 - (Real.pi / (k : ℝ)) ^ 2 / 2 ≤ Real.cos (Real.pi / (k : ℝ)) :=
      Real.one_sub_sq_div_two_le_cos (x := Real.pi / (k : ℝ))
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    have hcoeff_lb : (k : ℝ) - 10 / (k : ℝ) ^ 2 <
        (k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ)) := by
      have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
      have hsq_lt : (Real.pi / (k : ℝ)) ^ 2 < 10 / (k : ℝ) ^ 2 := by
        rw [div_pow]
        exact div_lt_div_of_pos_right hpi_sq_lt hk2_pos
      linarith
    have hcoeff_pos : 0 < (k : ℝ) - 10 / (k : ℝ) ^ 2 := by
      have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
      rw [sub_pos, div_lt_iff₀ hk2_pos]
      nlinarith
    have halg : (k : ℝ) ^ 2 < ((k : ℝ) - 10 / (k : ℝ) ^ 2) * ((k : ℝ) + 1 / 2) := by
      have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
      have hpoly : 0 < (k : ℝ) ^ 3 - 20 * (k : ℝ) - 10 := by nlinarith
      have hid : ((k : ℝ) - 10 / (k : ℝ) ^ 2) * ((k : ℝ) + 1 / 2) - (k : ℝ) ^ 2 =
          ((k : ℝ) ^ 3 - 20 * (k : ℝ) - 10) / (2 * (k : ℝ) ^ 2) := by
        field_simp [hk2_pos.ne']
        ring
      have hpos : 0 < ((k : ℝ) - 10 / (k : ℝ) ^ 2) * ((k : ℝ) + 1 / 2) - (k : ℝ) ^ 2 := by
        rw [hid]
        exact div_pos hpoly (by positivity)
      linarith
    have hmul_log : (k : ℝ) ^ 2 * Real.logb 2 (k : ℝ) <
        ((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ))) * Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
      calc (k : ℝ) ^ 2 * Real.logb 2 (k : ℝ)
          < (((k : ℝ) - 10 / (k : ℝ) ^ 2) * ((k : ℝ) + 1 / 2)) * Real.logb 2 (k : ℝ) :=
            mul_lt_mul_of_pos_right halg (by linarith)
        _ = ((k : ℝ) - 10 / (k : ℝ) ^ 2) * (((k : ℝ) + 1 / 2) * Real.logb 2 (k : ℝ)) := by ring
        _ ≤ ((k : ℝ) - 10 / (k : ℝ) ^ 2) * Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
            have hc_nn : 0 ≤ (k : ℝ) - 10 / (k : ℝ) ^ 2 := hcoeff_pos.le
            exact mul_le_mul_of_nonneg_left hlog_d1_gt.le hc_nn
        _ < ((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ))) * Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
            have ha1 : 0 < Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
              have : 0 < ((k : ℝ) + 1 / 2) * Real.logb 2 (k : ℝ) := by positivity
              linarith
            exact mul_lt_mul_of_pos_right hcoeff_lb ha1
    have hcore : (k : ℝ) * Real.logb 2 (d : ℝ) <
        ((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ))) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
          (k : ℝ) * Real.logb 2 (k : ℝ) := by
      rw [hlog_d_eq]
      linarith
    have hL2 : 0 < L / 2 := by linarith
    nlinarith [mul_lt_mul_of_pos_left hcore hL2]

/-!
## 6. Universal Closed-Form Ideal Threshold `d*(k) = k^k - k + 1` (`k ≥ 3`)
-/

/-- Exact closed-form ideal hyperbolic `k`-gon Coppersmith–Winograd separation threshold
`d*(k) = k^k - k + 1` (`25` at `k = 3`, `253` at `k = 4`, `3121` at `k = 5`, ...). -/
def idealCWThreshold (k : ℕ) : ℕ := k ^ k - k + 1

private lemma nat_add_one_pow_ge (A : ℕ) : ∀ n : ℕ, A ^ n + n * A ^ (n - 1) ≤ (A + 1) ^ n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := nat_add_one_pow_ge A (n + 1)
    have hmul : (A ^ (n + 1) + (n + 1) * A ^ n) * (A + 1) ≤ (A + 1) ^ (n + 1) * (A + 1) :=
      Nat.mul_le_mul_right (A + 1) ih
    rw [← pow_succ] at hmul
    calc A ^ (n + 2) + (n + 2) * A ^ (n + 1)
        ≤ (A ^ (n + 1) + (n + 1) * A ^ n) * (A + 1) := by
          have hle : A ^ (n + 2) + (n + 2) * A ^ (n + 1) + (n + 1) * A ^ n =
              (A ^ (n + 1) + (n + 1) * A ^ n) * (A + 1) := by
            rw [pow_succ A (n + 1), pow_succ A n]; ring
          exact le_trans (Nat.le_add_right _ _) hle.le
      _ ≤ (A + 1) ^ (n + 2) := hmul

private lemma nat_pow_le_sub_pow_add (a : ℕ) (ha : 1 ≤ a) :
    ∀ n : ℕ, a ^ n ≤ (a - 1) ^ n + n * a ^ (n - 1)
  | 0 => by simp
  | n + 1 => by
    have ih := nat_pow_le_sub_pow_add a ha n
    have hmul : (a - 1) * a ^ n ≤ (a - 1) * ((a - 1) ^ n + n * a ^ (n - 1)) :=
      Nat.mul_le_mul_left (a - 1) ih
    have hstep : (a - 1) * (n * a ^ (n - 1)) ≤ a * (n * a ^ (n - 1)) :=
      Nat.mul_le_mul_right _ (Nat.sub_le a 1)
    have hpow_n : a * (n * a ^ (n - 1)) = n * a ^ n := by
      cases n with
      | zero => simp
      | succ m =>
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.succ_pos m)]
    have hsplit : a ^ (n + 1) = (a - 1) * a ^ n + a ^ n := by
      calc a ^ (n + 1) = a * a ^ n := pow_succ' a n
        _ = (a - 1 + 1) * a ^ n := by rw [Nat.sub_add_cancel ha]
        _ = (a - 1) * a ^ n + a ^ n := by ring
    rw [hsplit]
    calc (a - 1) * a ^ n + a ^ n
        ≤ (a - 1) * ((a - 1) ^ n + n * a ^ (n - 1)) + a ^ n := Nat.add_le_add_right hmul _
      _ = (a - 1) ^ (n + 1) + (a - 1) * (n * a ^ (n - 1)) + a ^ n := by
          rw [mul_add, ← pow_succ']
      _ ≤ (a - 1) ^ (n + 1) + a * (n * a ^ (n - 1)) + a ^ n := by
          linarith
      _ = (a - 1) ^ (n + 1) + (n + 1) * a ^ n := by
          rw [hpow_n]; ring

/-- **Upper Sharpness (`d = k^k - k + 1` succeeds for all `k ≥ 2`):**
`k^k * (k^k - k)^(k - 1) < (k^k - k + 1)^k`. -/
theorem cwk_threshold_pow_gt {k : ℕ} (hk : 2 ≤ k) :
    k ^ k * (idealCWThreshold k - 1) ^ (k - 1) < (idealCWThreshold k) ^ k := by
  have hk_lt_pow : k < k ^ k := by
    have h2 : k ^ 2 ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk
    nlinarith
  let M : ℕ := k ^ k
  let A : ℕ := M - k
  have hA_pos : 1 ≤ A := by dsimp [A, M]; omega
  have hAM : A + k = M := Nat.sub_add_cancel hk_lt_pow.le
  have hth_eq : idealCWThreshold k = A + 1 := rfl
  have hprev_eq : idealCWThreshold k - 1 = A := rfl
  rw [hprev_eq, hth_eq]
  have hbern := nat_add_one_pow_ge A (k - 1)
  have hmul := Nat.mul_le_mul_left (A + 1) hbern
  rw [← pow_succ'] at hmul
  have hkpow_eq : k - 1 + 1 = k := by omega
  have hkpow2 : k - 1 - 1 = k - 2 := by omega
  have hA_split : A ^ (k - 1) = A * A ^ (k - 2) := by
    have h : k - 1 = k - 2 + 1 := by omega
    rw [h, pow_succ']
  have hpow_ge1 : 1 ≤ A ^ (k - 2) := Nat.one_le_pow _ _ hA_pos
  have hexp : (A + 1) * (A ^ (k - 1) + (k - 1) * A ^ (k - 2)) =
      (A + k) * A ^ (k - 1) + (k - 1) * A ^ (k - 2) := by
    rw [hA_split]
    have h1 : 1 + (k - 1) = k := by omega
    calc (A + 1) * (A * A ^ (k - 2) + (k - 1) * A ^ (k - 2))
        = (A * A + (1 + (k - 1)) * A + (k - 1)) * A ^ (k - 2) := by ring
      _ = ((A + k) * A + (k - 1)) * A ^ (k - 2) := by rw [h1]; ring
      _ = (A + k) * (A * A ^ (k - 2)) + (k - 1) * A ^ (k - 2) := by ring
  have hrem_pos : 1 ≤ (k - 1) * A ^ (k - 2) :=
    Nat.mul_pos (by omega) hpow_ge1
  calc M * A ^ (k - 1)
      = (A + k) * A ^ (k - 1) := by rw [hAM]
    _ < (A + k) * A ^ (k - 1) + (k - 1) * A ^ (k - 2) := by omega
    _ = (A + 1) * (A ^ (k - 1) + (k - 1) * A ^ (k - 2)) := hexp.symm
    _ ≤ (A + 1) ^ k := by
        rw [hkpow2] at hmul
        simpa [hkpow_eq] using hmul

private lemma geometric_prefix_telescope (k N : ℕ) (hkN : k ≤ N) :
    ∀ t : ℕ, (N - k) * (∑ j ∈ Finset.range t, k ^ (j + 2) * N ^ (t - 1 - j)) + k ^ (t + 2) =
      k ^ 2 * N ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := geometric_prefix_telescope k N hkN t
    rw [Finset.sum_range_succ]
    have hself : t + 1 - 1 - t = 0 := by omega
    rw [hself, pow_zero, mul_one]
    have hprefix : (∑ j ∈ Finset.range t, k ^ (j + 2) * N ^ (t + 1 - 1 - j)) =
        N * ∑ j ∈ Finset.range t, k ^ (j + 2) * N ^ (t - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < t := Finset.mem_range.mp hj
      have htj : t + 1 - 1 - j = t - 1 - j + 1 := by omega
      rw [htj, pow_succ']
      ring
    rw [hprefix, mul_add, mul_left_comm (N - k) N _]
    have hNk : (N - k) * k ^ (t + 2) + k ^ (t + 3) = N * k ^ (t + 2) := by
      have h1 : k ^ (t + 3) = k * k ^ (t + 2) := by rw [pow_succ']
      calc (N - k) * k ^ (t + 2) + k ^ (t + 3)
          = (N - k + k) * k ^ (t + 2) := by rw [h1]; ring
        _ = N * k ^ (t + 2) := by rw [Nat.sub_add_cancel hkN]
    have ht12 : t + 1 + 2 = t + 3 := by omega
    rw [ht12, add_assoc]
    calc N * ((N - k) * ∑ j ∈ Finset.range t, k ^ (j + 2) * N ^ (t - 1 - j)) +
            ((N - k) * k ^ (t + 2) + k ^ (t + 3))
        = N * ((N - k) * ∑ j ∈ Finset.range t, k ^ (j + 2) * N ^ (t - 1 - j)) +
            N * k ^ (t + 2) := by rw [hNk]
      _ = N * ((N - k) * (∑ j ∈ Finset.range t, k ^ (j + 2) * N ^ (t - 1 - j)) + k ^ (t + 2)) := by
          ring
      _ = N * (k ^ 2 * N ^ t) := by rw [ih]
      _ = k ^ 2 * N ^ (t + 1) := by rw [pow_succ']; ring

/-- **Lower Sharpness (`d = k^k - k` fails for all `k ≥ 3`):**
`(k^k - k)^k < k^k * (k^k - k - 1)^(k - 1)`. -/
theorem cwk_threshold_prev_pow_lt {k : ℕ} (hk : 3 ≤ k) :
    (idealCWThreshold k - 1) ^ k < k ^ k * (idealCWThreshold k - 2) ^ (k - 1) := by
  have hk3 : k ^ 3 ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk
  have hk2_ge9 : 9 ≤ k ^ 2 := by nlinarith
  have hpow_big : 2 * k + 1 < k ^ 3 := by nlinarith
  let N : ℕ := k ^ k - k - 1
  have hk_lt_N : k < N := by dsimp [N]; omega
  have hprev1 : idealCWThreshold k - 1 = N + 1 := by
    dsimp [idealCWThreshold, N]; omega
  have hprev2 : idealCWThreshold k - 2 = N := by
    dsimp [idealCWThreshold, N]; omega
  have hM_eq : k ^ k = N + k + 1 := by
    dsimp [N]; omega
  rw [hprev1, hprev2, hM_eq]
  have hbin : (N + 1) ^ k = (N + k) * N ^ (k - 1) +
      ∑ j ∈ Finset.range (k - 1), k.choose (j + 2) * N ^ (k - 2 - j) := by
    rw [add_comm N 1, add_pow]
    have hk_len : k + 1 = (k - 1) + 2 := by omega
    rw [hk_len, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, one_mul, mul_one, Nat.cast_id, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right]
    have htail : (∑ x ∈ Finset.range (k - 1), N ^ (k - (x + 1 + 1)) * k.choose (x + 1 + 1)) =
        ∑ j ∈ Finset.range (k - 1), k.choose (j + 2) * N ^ (k - 2 - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : k - (j + 1 + 1) = k - 2 - j := by omega
      have hidx : j + 1 + 1 = j + 2 := by omega
      rw [hsub, hidx, mul_comm]
    simp only [Nat.sub_zero]
    have hterm01 : N ^ (k - 1) * k + N ^ k = (N + k) * N ^ (k - 1) := by
      have hsplit : N ^ k = N * N ^ (k - 1) := by
        have h : k = k - 1 + 1 := by omega
        nth_rw 1 [h]; rw [pow_succ']
      rw [hsplit]
      ring
    rw [htail]
    linarith [hterm01]
  have hchoose_le : ∀ j : ℕ, 2 * k.choose (j + 2) ≤ k ^ (j + 2) := fun j => by
    have h2f : 2 ≤ (j + 2).factorial := by
      have h := Nat.factorial_le (show 2 ≤ j + 2 by omega)
      simpa using h
    calc 2 * k.choose (j + 2)
        ≤ (j + 2).factorial * k.choose (j + 2) := Nat.mul_le_mul_right _ h2f
      _ = k.descFactorial (j + 2) := (Nat.descFactorial_eq_factorial_mul_choose k (j + 2)).symm
      _ ≤ k ^ (j + 2) := Nat.descFactorial_le_pow k (j + 2)
  let tail := ∑ j ∈ Finset.range (k - 1), k.choose (j + 2) * N ^ (k - 2 - j)
  let S_geo := ∑ j ∈ Finset.range (k - 1), k ^ (j + 2) * N ^ ((k - 1) - 1 - j)
  have h2tail_le : 2 * tail ≤ S_geo := by
    dsimp [tail, S_geo]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hidx : k - 2 - j = (k - 1) - 1 - j := by omega
    rw [hidx, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hchoose_le j)
  have htel := geometric_prefix_telescope k N hk_lt_N.le (k - 1)
  have htel_lt : (N - k) * S_geo < k ^ 2 * N ^ (k - 1) := by
    have hkpow_pos : 0 < k ^ ((k - 1) + 2) := Nat.pow_pos (by omega)
    dsimp [S_geo]
    omega
  have hk2_lt : k ^ 2 < 2 * (N - k) := by
    have h1 : k ^ 2 + 4 * k + 2 < 2 * k ^ 3 := by nlinarith
    have h2 : 2 * k ^ 3 ≤ 2 * (N + k + 1) := by rw [← hM_eq]; omega
    omega
  have hN_pow_pos : 0 < N ^ (k - 1) := Nat.pow_pos (by omega)
  have hprod_lt : 2 * (N - k) * tail < 2 * (N - k) * N ^ (k - 1) := by
    calc 2 * (N - k) * tail
        = (N - k) * (2 * tail) := by ring
      _ ≤ (N - k) * S_geo := Nat.mul_le_mul_left _ h2tail_le
      _ < k ^ 2 * N ^ (k - 1) := htel_lt
      _ < 2 * (N - k) * N ^ (k - 1) := Nat.mul_lt_mul_of_pos_right hk2_lt hN_pow_pos
  have htail_lt : tail < N ^ (k - 1) :=
    Nat.lt_of_mul_lt_mul_left hprod_lt
  have hsum_eq : (N + k + 1) * N ^ (k - 1) = (N + k) * N ^ (k - 1) + N ^ (k - 1) := by ring
  rw [hbin, hsum_eq]
  exact Nat.add_lt_add_left htail_lt _

/-- **Ratio Monotonicity (`k ≤ d`, `2 ≤ k`):**
`d^k * d^(k - 1) < (d + 1)^k * (d - 1)^(k - 1)`. -/
theorem cwk_pow_ratio_mono {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) :
    d ^ k * d ^ (k - 1) < (d + 1) ^ k * (d - 1) ^ (k - 1) := by
  have hbern := nat_pow_le_sub_pow_add (d ^ 2) (by nlinarith) (k - 1)
  have hd_ge2 : 2 ≤ d := le_trans hk hkd
  have hd2_ge_k1 : k - 1 ≤ d ^ 2 := by
    have hd_le_sq : d ≤ d ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) d
    omega
  have hpow_split : (d ^ 2) ^ (k - 1) = d ^ 2 * (d ^ 2) ^ (k - 2) := by
    have h : k - 1 = k - 2 + 1 := by omega
    rw [h, pow_succ']
  have hkm1 : k - 1 - 1 = k - 2 := by omega
  rw [hkm1] at hbern
  have hstep1 : (d ^ 2 - (k - 1)) * (d ^ 2) ^ (k - 2) ≤ (d ^ 2 - 1) ^ (k - 1) := by
    have hmul : (d ^ 2 - (k - 1)) * (d ^ 2) ^ (k - 2) + (k - 1) * (d ^ 2) ^ (k - 2) =
        (d ^ 2) ^ (k - 1) := by
      rw [hpow_split, ← add_mul, Nat.sub_add_cancel hd2_ge_k1]
    omega
  have hmul1 := Nat.mul_le_mul_left (d + 1) hstep1
  have hpoly : d ^ 3 < (d + 1) * (d ^ 2 - (k - 1)) := by
    have h1 : (k - 1) * (d + 1) ≤ (d - 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (d - 1) * (d + 1) + 1 = d ^ 2 := by
      have : 1 ≤ d := by omega
      zify [this]
      ring
    have h3 : (k - 1) * (d + 1) < d ^ 2 := by omega
    have h4 : (d + 1) * (d ^ 2 - (k - 1)) + (d + 1) * (k - 1) = (d + 1) * d ^ 2 := by
      rw [← mul_add, Nat.sub_add_cancel hd2_ge_k1]
    nlinarith
  have hpow2_pos : 0 < (d ^ 2) ^ (k - 2) := Nat.pow_pos (by nlinarith)
  have hmul_strict := Nat.mul_lt_mul_of_pos_right hpoly hpow2_pos
  have hlhs : d ^ k * d ^ (k - 1) = d ^ 3 * (d ^ 2) ^ (k - 2) := by
    calc d ^ k * d ^ (k - 1)
        = d ^ (k + (k - 1)) := (pow_add d k (k - 1)).symm
      _ = d ^ (3 + 2 * (k - 2)) := by congr 1; omega
      _ = d ^ 3 * d ^ (2 * (k - 2)) := pow_add d 3 (2 * (k - 2))
      _ = d ^ 3 * (d ^ 2) ^ (k - 2) := by rw [pow_mul]
  have hrhs : (d + 1) * (d ^ 2 - 1) ^ (k - 1) = (d + 1) ^ k * (d - 1) ^ (k - 1) := by
    have hdiff : d ^ 2 - 1 = (d + 1) * (d - 1) := by
      have : 1 ≤ d ^ 2 := by nlinarith
      have : 1 ≤ d := by omega
      zify [‹1 ≤ d ^ 2›, ‹1 ≤ d›]
      ring
    rw [hdiff, mul_pow]
    have hsplit : (d + 1) ^ k = (d + 1) * (d + 1) ^ (k - 1) := by
      have h : k = k - 1 + 1 := by omega
      nth_rw 1 [h]; rw [pow_succ']
    rw [hsplit]
    ring
  rw [hlhs, ← hrhs]
  calc d ^ 3 * (d ^ 2) ^ (k - 2)
      < (d + 1) * (d ^ 2 - (k - 1)) * (d ^ 2) ^ (k - 2) := hmul_strict
    _ = (d + 1) * ((d ^ 2 - (k - 1)) * (d ^ 2) ^ (k - 2)) := by ring
    _ ≤ (d + 1) * (d ^ 2 - 1) ^ (k - 1) := hmul1

private lemma cwk_step_up {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (h : k ^ k * (d - 1) ^ (k - 1) < d ^ k) :
    k ^ k * d ^ (k - 1) < (d + 1) ^ k := by
  have hmono := cwk_pow_ratio_mono hk hkd
  have hd_pos : 0 < d := by omega
  have hdm1_pos : 0 < d - 1 := by omega
  have h2 : (k ^ k * d ^ (k - 1)) * (d ^ k * (d - 1) ^ (k - 1)) <
      (d + 1) ^ k * (d ^ k * (d - 1) ^ (k - 1)) := by
    calc (k ^ k * d ^ (k - 1)) * (d ^ k * (d - 1) ^ (k - 1))
        = (k ^ k * (d - 1) ^ (k - 1)) * (d ^ k * d ^ (k - 1)) := by ring
      _ < d ^ k * (d ^ k * d ^ (k - 1)) :=
          Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (Nat.pow_pos hd_pos) (Nat.pow_pos hd_pos))
      _ < d ^ k * ((d + 1) ^ k * (d - 1) ^ (k - 1)) :=
          Nat.mul_lt_mul_of_pos_left hmono (Nat.pow_pos hd_pos)
      _ = (d + 1) ^ k * (d ^ k * (d - 1) ^ (k - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma cwk_step_down {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (h : (d + 1) ^ k < k ^ k * d ^ (k - 1)) :
    d ^ k < k ^ k * (d - 1) ^ (k - 1) := by
  have hmono := cwk_pow_ratio_mono hk hkd
  have hd_pos : 0 < d := by omega
  have h1 : d ^ k * d ^ (k - 1) < (k ^ k * (d - 1) ^ (k - 1)) * d ^ (k - 1) := by
    calc d ^ k * d ^ (k - 1)
        < (d + 1) ^ k * (d - 1) ^ (k - 1) := hmono
      _ < (k ^ k * d ^ (k - 1)) * (d - 1) ^ (k - 1) :=
          Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by omega))
      _ = (k ^ k * (d - 1) ^ (k - 1)) * d ^ (k - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h1

/-- **Complete Characterization of the Ideal Hyperbolic `k`-Gon Threshold (`k ≥ 3`, `d ≥ 2`):**
`k^k * (d - 1)^(k - 1) < d^k ↔ idealCWThreshold k ≤ d`. -/
theorem cwk_threshold_pow_iff {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) :
    k ^ k * (d - 1) ^ (k - 1) < d ^ k ↔ idealCWThreshold k ≤ d := by
  have hk2 : 2 ≤ k := by omega
  have hk_lt_th : k < idealCWThreshold k := by
    have hk2_ge9 : 9 ≤ k ^ 2 := by nlinarith
    have hk2p : 2 * k < k ^ 3 := by nlinarith
    have h3 : k ^ 3 ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk
    dsimp [idealCWThreshold]
    omega
  have hup : ∀ n : ℕ, idealCWThreshold k ≤ n →
      k ^ k * (n - 1) ^ (k - 1) < n ^ k := by
    intro n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction t with
    | zero => simpa using cwk_threshold_pow_gt hk2
    | succ t ih =>
      rw [← add_assoc]
      exact cwk_step_up hk2 (by omega) (ih (by omega))
  have hdown : ∀ n : ℕ, k ≤ n → n < idealCWThreshold k →
      n ^ k < k ^ k * (n - 1) ^ (k - 1) := by
    intro n hkn hn_lt
    let m := idealCWThreshold k - 1 - n
    have hm : n + m = idealCWThreshold k - 1 := by omega
    have hdesc : ∀ t : ℕ, ∀ u : ℕ, k ≤ u → u + t = idealCWThreshold k - 1 →
        u ^ k < k ^ k * (u - 1) ^ (k - 1) := by
      intro t
      induction t with
      | zero =>
        intro u _ hu
        rw [add_zero] at hu
        rw [hu]
        exact cwk_threshold_prev_pow_lt hk
      | succ t ih =>
        intro u hku hu
        have hu1 : (u + 1) ^ k < k ^ k * u ^ (k - 1) := by
          simpa using ih (u + 1) (by omega) (by omega)
        exact cwk_step_down hk2 hku hu1
    exact hdesc m n hkn hm
  constructor
  · intro hlt
    by_contra hnot
    have hlt_th : d < idealCWThreshold k := by omega
    by_cases hkd : k ≤ d
    · have := hdown d hkd hlt_th; omega
    · have hle1 : d ^ k ≤ k ^ k := Nat.pow_le_pow_left (by omega) k
      have hle2 : 1 ≤ (d - 1) ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      have hle3 : k ^ k ≤ k ^ k * (d - 1) ^ (k - 1) := Nat.le_mul_of_pos_right _ hle2
      omega
  · exact hup d

/-- **Closed-Form Sharp Ideal Hyperbolic `k`-Gon Phase-Transition Iff (`∀ k ≥ 3, d ≥ 2, L > 0`):**
The ideal hyperbolic `k`-gon Steiner bound (`Δ_k = k L / 2`, `Δ_{k-1} = (k - 1) L / 2`)
strictly separates `littleCWK k d` from `sharedIndex Finset.univ d` **if and only if**
`k^k - k + 1 ≤ d` (`25` at `k = 3`, `253` at `k = 4`, `3121` at `k = 5`, ...). -/
theorem cwk_ideal_hyperbolic_sharp_iff {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d)
    {L : ℝ} (hL : 0 < L) :
    (((k - 1 : ℕ) : ℝ) / 2 * L) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
        ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ) <
      ((k : ℝ) / 2 * L) * Real.logb 2 (d : ℝ) ↔
      idealCWThreshold k ≤ d := by
  have hL2_pos : 0 < L / 2 := by positivity
  have hmul : ∀ X Y : ℝ, L / 2 * X < L / 2 * Y ↔ X < Y := fun X Y =>
    ⟨fun h => lt_of_mul_lt_mul_left h hL2_pos.le, fun h => mul_lt_mul_of_pos_left h hL2_pos⟩
  have hre_lhs : (((k - 1 : ℕ) : ℝ) / 2 * L) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
      ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ) =
      (L / 2) * (((k - 1 : ℕ) : ℝ) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
        (k : ℝ) * Real.logb 2 (k : ℝ)) := by ring
  have hre_rhs : ((k : ℝ) / 2 * L) * Real.logb 2 (d : ℝ) =
      (L / 2) * ((k : ℝ) * Real.logb 2 (d : ℝ)) := by ring
  rw [hre_lhs, hre_rhs, hmul]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hlog_lhs : ((k - 1 : ℕ) : ℝ) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
      (k : ℝ) * Real.logb 2 (k : ℝ) =
      Real.logb 2 (((k ^ k * (d - 1) ^ (k - 1) : ℕ) : ℝ)) := by
    rw [← Real.logb_pow, ← Real.logb_pow, ← Real.logb_mul
      (pow_ne_zero _ hd1_pos.ne') (pow_ne_zero _ hk_pos.ne')]
    push_cast
    ring_nf
  have hlog_rhs : (k : ℝ) * Real.logb 2 (d : ℝ) = Real.logb 2 (((d ^ k : ℕ) : ℝ)) := by
    rw [← Real.logb_pow]
    push_cast
    rfl
  rw [hlog_lhs, hlog_rhs]
  have hpos_L : (0 : ℝ) < ((k ^ k * (d - 1) ^ (k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have hpos_R : (0 : ℝ) < ((d ^ k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  rw [Real.logb_lt_logb_iff (by norm_num) hpos_L hpos_R]
  exact_mod_cast cwk_threshold_pow_iff hk hd

end ATG.Geometry
