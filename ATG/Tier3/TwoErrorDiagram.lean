module

public import ATG.Tier3.TwoErrorMatrix
public import ATG.Tier3.CroftonCutEnergy
public import ATG.Tier3.Mod2CutRigidity
public import ATG.Geometry.EuclideanCrofton
public import ATG.Geometry.EuclideanCroftonD

/-!
# Unconditional Simultaneous Two-Error Rigidity for Arbitrary `SharedIndexDiagram S`

This module lifts `prime_matrix_two_error_rank_lower_bound` from `Fin 2` (`I_d`) to every
nontrivial cut `A ⊂ S` of an arbitrary `diag : SharedIndexDiagram S` over any prime `p`, with
zero `CroftonSpectralSystem` hypothesis:
1. `cutRowOf_injective`, `cutColOf_injective`: injectivity of canonical identity-submatrix indices.
2. `diagram_cut_two_error_rank_lower_bound`: simultaneous `L ≠ 0`, `p^q G ≠ 0` rank lower bound
   on `(flattenCut dec.Z A).rank` for every cut `A ⊆ S`.
3. `unconditional_two_error_croftonCutEnergy_bound` & `hyperbolic_two_error_croftonCutEnergy_bound`:
   global `croftonCutEnergy` lower bound `diagramCroftonCost emb diag - Δ(S) log₂(1/η) ≤ E_cut(emb, dec.Z)`
   on arbitrary `CroftonSpace X` and `UpperHalfPlane` whenever the leakage + norm error satisfies
   `β + log₂(1 + ‖L‖_F) / ((b + q) * log₂ p) ≤ 1 - η`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory ATG.Tier2 ATG.Geometry

namespace ATG.Tier3

/-!
## 1. Injectivity of Canonical Cut Indices & Per-Cut Two-Error Rank Bound
-/

lemma cutRowOf_injective {S : Type} [Fintype S] [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) :
    Function.Injective (cutRowOf diag A) := by
  intro a a' h
  have h1 := sharedIndexDiagram_cut_identity diag A a a
  have h2 := sharedIndexDiagram_cut_identity diag A a' a
  dsimp only [PlacedTensor.flattenCut] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  simp only [↓reduceIte] at h2
  by_contra hne
  simp [Ne.symm hne] at h2

lemma cutColOf_injective {S : Type} [Fintype S] [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) :
    Function.Injective (cutColOf diag A) := by
  intro b b' h
  have h1 := sharedIndexDiagram_cut_identity diag A b b
  have h2 := sharedIndexDiagram_cut_identity diag A b b'
  dsimp only [PlacedTensor.flattenCut] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  simp only [↓reduceIte] at h2
  by_contra hne
  simp [hne] at h2

/-- **Unconditional Per-Cut Simultaneous Two-Error Rank Bound (`L ≠ 0`, `p^q G ≠ 0`):**
For any `diag : SharedIndexDiagram S`, any cut `A ⊆ S`, and any `PrimeTwoErrorDecomp (eval diag) p b q`
with `tensorNorm dec.L < 1` (`D_A := cutDim diag A`),
`(1 - β) * D_A - rank(flattenCut dec.Z A) ≤ (D_A / ((b + q) * log₂ p)) * log₂(1 + ‖L‖_F / √D_A)`. -/
theorem diagram_cut_two_error_rank_lower_bound {S : Type} [Fintype S] [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) {p b q : ℕ}
    (dec : PrimeTwoErrorDecomp (SharedIndexDiagram.eval diag) p b q)
    (hL : tensorNorm dec.L < 1) :
    let D_A : ℕ := cutDim diag A
    let r : ℝ := ((PlacedTensor.flattenCut dec.Z A).rank : ℝ)
    let β : ℝ := dec.modularLeakage
    (1 - β) * (D_A : ℝ) - r ≤
      ((D_A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
        Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (D_A : ℝ)) := by
  intro D_A r β
  have hD_pos : 0 < D_A := cutDim_pos diag A
  let Z_sub : Matrix (Fin D_A) (Fin D_A) ℤ :=
    Matrix.of fun a c => PlacedTensor.flattenCut dec.Z_int A (cutRowOf diag A a) (cutColOf diag A c)
  let G_sub : Matrix (Fin D_A) (Fin D_A) ℤ :=
    Matrix.of fun a c => PlacedTensor.flattenCut dec.G_int A (cutRowOf diag A a) (cutColOf diag A c)
  let L_sub : Matrix (Fin D_A) (Fin D_A) ℂ :=
    Matrix.of fun a c => PlacedTensor.flattenCut dec.L A (cutRowOf diag A a) (cutColOf diag A c)
  have hdecomp : (1 : Matrix (Fin D_A) (Fin D_A) ℂ) - L_sub =
      ((p : ℂ) ^ (-(b : ℤ))) • (Z_sub.map (Int.castRingHom ℂ)) +
      ((p : ℂ) ^ (q : ℕ)) • (G_sub.map (Int.castRingHom ℂ)) := by
    ext a c
    have hid : PlacedTensor.flattenCut (SharedIndexDiagram.eval diag) A
        (cutRowOf diag A a) (cutColOf diag A c) = if a = c then 1 else 0 := by
      rw [PlacedTensor.flattenCut, eval_eq_cast_evalInt]
      have hidZ := sharedIndexDiagram_cut_identity diag A a c
      dsimp [PlacedTensor.flattenCut] at hidZ
      rw [hidZ]
      split_ifs <;> simp
    have hL_eq : L_sub a c = PlacedTensor.flattenCut (SharedIndexDiagram.eval diag) A
        (cutRowOf diag A a) (cutColOf diag A c) -
        ((p : ℂ) ^ (-(b : ℤ))) * (Z_sub a c : ℂ) -
        ((p : ℂ) ^ (q : ℕ)) * (G_sub a c : ℂ) := by
      simp [L_sub, Z_sub, G_sub, PlacedTensor.flattenCut, PrimeTwoErrorDecomp.L,
        PrimeTwoErrorDecomp.Z, PrimeTwoErrorDecomp.G]
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.map_apply, Int.coe_castRingHom,
      hL_eq, hid]
    ring
  let combIdx : Fin D_A × Fin D_A → ((x : S) → Fin (SharedIndexDiagram.bondProfile diag x)) :=
    fun ac x => if h : x ∈ A then cutRowOf diag A ac.1 ⟨x, h⟩ else cutColOf diag A ac.2 ⟨x, h⟩
  have hcomb_inj : Function.Injective combIdx := by
    intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    have ha : a₁ = a₂ := by
      apply cutRowOf_injective diag A
      ext ⟨x, hx⟩
      have hx_eq := congrFun h x
      dsimp [combIdx] at hx_eq
      simp only [hx, ↓reduceDIte] at hx_eq
      exact congrArg Fin.val hx_eq
    have hc : c₁ = c₂ := by
      apply cutColOf_injective diag A
      ext ⟨x, hx⟩
      have hx_eq := congrFun h x
      dsimp [combIdx] at hx_eq
      simp only [hx, ↓reduceDIte] at hx_eq
      exact congrArg Fin.val hx_eq
    exact Prod.ext ha hc
  let fL : ℝ := Real.sqrt (∑ a : Fin D_A, ∑ c : Fin D_A, ‖L_sub a c‖ ^ 2)
  have hfL_le : fL ≤ tensorNorm dec.L := by
    apply Real.sqrt_le_sqrt
    have hsum_eq : (∑ a : Fin D_A, ∑ c : Fin D_A, ‖L_sub a c‖ ^ 2) =
        ∑ ac : Fin D_A × Fin D_A, ‖dec.L (combIdx ac)‖ ^ 2 := by
      simp only [L_sub, Matrix.of_apply, PlacedTensor.flattenCut, combIdx]
      exact (Fintype.sum_prod_type fun ac : Fin D_A × Fin D_A =>
        ‖dec.L fun x => if h : x ∈ A then cutRowOf diag A ac.1 ⟨x, h⟩ else cutColOf diag A ac.2 ⟨x, h⟩‖ ^ 2).symm
    rw [hsum_eq]
    have hmap_eq : (∑ ac : Fin D_A × Fin D_A, ‖dec.L (combIdx ac)‖ ^ 2) =
        ∑ idx ∈ Finset.univ.map ⟨combIdx, hcomb_inj⟩, ‖dec.L idx‖ ^ 2 := by
      rw [Finset.sum_map]
      rfl
    rw [hmap_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hfL_lt1 : fL < 1 := hfL_le.trans_lt hL
  have hmat := prime_matrix_two_error_rank_lower_bound hD_pos dec.hp dec.hq_pos
    Z_sub G_sub L_sub hdecomp hfL_lt1
  let P : Matrix (Fin D_A) ((x : {x : S // x ∈ A}) → Fin (SharedIndexDiagram.bondProfile diag x.1)) ℂ :=
    Matrix.of fun a x => if x = cutRowOf diag A a then 1 else 0
  let Q : Matrix ((x : {x : S // x ∉ A}) → Fin (SharedIndexDiagram.bondProfile diag x.1)) (Fin D_A) ℂ :=
    Matrix.of fun y c => if y = cutColOf diag A c then 1 else 0
  have hsub_fac : P * PlacedTensor.flattenCut dec.Z A * Q =
      ((p : ℂ) ^ (-(b : ℤ))) • (Z_sub.map (Int.castRingHom ℂ)) := by
    ext a c
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, Int.coe_castRingHom]
    have hrow : ∀ y, (∑ x, (if x = cutRowOf diag A a then (1 : ℂ) else 0) *
        PlacedTensor.flattenCut dec.Z A x y) =
        PlacedTensor.flattenCut dec.Z A (cutRowOf diag A a) y := fun y => by
      rw [Finset.sum_eq_single (cutRowOf diag A a)]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hrow]
    rw [Finset.sum_eq_single (cutColOf diag A c)]
    · simp [PlacedTensor.flattenCut, PrimeTwoErrorDecomp.Z, Z_sub]
    · intro y _ hy; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrank_le : (((p : ℂ) ^ (-(b : ℤ))) • (Z_sub.map (Int.castRingHom ℂ))).rank ≤
      (PlacedTensor.flattenCut dec.Z A).rank := by
    rw [← hsub_fac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrank_R : ((((p : ℂ) ^ (-(b : ℤ))) • (Z_sub.map (Int.castRingHom ℂ))).rank : ℝ) ≤ r :=
    Nat.cast_le.mpr hrank_le
  have hlog_le : Real.logb 2 (1 + fL / Real.sqrt (D_A : ℝ)) ≤
      Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (D_A : ℝ)) := by
    have hsqrt_pos : 0 < Real.sqrt (D_A : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD_pos)
    have hfL_nn : 0 ≤ fL := Real.sqrt_nonneg _
    have h1_pos : 0 < 1 + fL / Real.sqrt (D_A : ℝ) := by positivity
    refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h1_pos ?_
    gcongr
  have hcoeff_nn : 0 ≤ (D_A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) := by
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast dec.hp.one_lt
    have hlogp_pos : 0 < Real.logb 2 (p : ℝ) := Real.logb_pos (by norm_num) hp_gt1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr dec.hq_pos
    have hbq_pos : (0 : ℝ) < (b : ℝ) + (q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) b]
    positivity
  dsimp only [β, PrimeTwoErrorDecomp.modularLeakage] at hmat ⊢
  calc
    (1 - (b : ℝ) / ((b : ℝ) + (q : ℝ))) * (D_A : ℝ) - r
        ≤ (1 - (b : ℝ) / ((b : ℝ) + (q : ℝ))) * (D_A : ℝ) -
            ((((p : ℂ) ^ (-(b : ℤ))) • (Z_sub.map (Int.castRingHom ℂ))).rank : ℝ) := by
          linarith
    _ ≤ ((D_A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
          Real.logb 2 (1 + fL / Real.sqrt (D_A : ℝ)) := hmat
    _ ≤ ((D_A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
          Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (D_A : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le hcoeff_nn

/-!
## 2. Unconditional Global `croftonCutEnergy` Two-Error Lower Bounds
-/

/-- **Unconditional Simultaneous Two-Error `croftonCutEnergy` Bound (Arbitrary `CroftonSpace X`):**
On ANY `CroftonSpace X`, for ANY `diag : SharedIndexDiagram S` and ANY `PrimeTwoErrorDecomp (eval diag) p b q`
with `tensorNorm dec.L < 1` and stability margin `0 < η ≤ 1` satisfying
`β + log₂(1 + ‖L‖_F) / ((b + q) * log₂ p) ≤ 1 - η`:
`diagramCroftonCost emb diag - croftonWidth (Finset.univ.map emb) * log₂(1 / η) ≤ croftonCutEnergy emb dec.Z`.
(Recovers exact zero-slack `diagramCroftonCost ≤ E_cut` when `b = 0`, `dec.L = 0`, `η = 1`.) -/
theorem unconditional_two_error_croftonCutEnergy_bound {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})
    (diag : SharedIndexDiagram S) {p b q : ℕ}
    (dec : PrimeTwoErrorDecomp (SharedIndexDiagram.eval diag) p b q)
    (hL : tensorNorm dec.L < 1)
    (η : ℝ) (hη0 : 0 < η) (_hη1 : η ≤ 1)
    (hmargin : dec.modularLeakage +
      Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) ≤ 1 - η) :
    diagramCroftonCost emb diag - croftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η) ≤
      croftonCutEnergy emb dec.Z := by
  rw [diagramCroftonCost_eq_sum_cutDim emb hmeas diag, croftonWidth_univ_eq_sum_cutWalls emb hmeas]
  unfold croftonCutEnergy
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast dec.hp.one_lt
  have hlogp_pos : 0 < Real.logb 2 (p : ℝ) := Real.logb_pos (by norm_num) hp_gt1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr dec.hq_pos
  have hbq_pos : (0 : ℝ) < (b : ℝ) + (q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have hden_pos : 0 < ((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ) := mul_pos hbq_pos hlogp_pos
  have hL_nn : 0 ≤ tensorNorm dec.L := Real.sqrt_nonneg _
  have hcut : ∀ A : Finset S,
      Real.logb 2 (cutDim diag A : ℝ) - Real.logb 2 (1 / η) ≤
        Real.logb 2 ((PlacedTensor.flattenCut dec.Z A).rank : ℝ) := by
    intro A
    have hD_ge1 : (1 : ℝ) ≤ (cutDim diag A : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (cutDim_pos diag A)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (cutDim diag A : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hD_ge1
    have hdiv_le : tensorNorm dec.L / Real.sqrt (cutDim diag A : ℝ) ≤ tensorNorm dec.L :=
      div_le_self hL_nn hsqrt_ge1
    have hlog_err_le : Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (cutDim diag A : ℝ)) ≤
        Real.logb 2 (1 + tensorNorm dec.L) := by
      refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) ?_
      linarith
    have hbd := diagram_cut_two_error_rank_lower_bound diag A dec hL
    have hD_nn : (0 : ℝ) ≤ (cutDim diag A : ℝ) := by linarith
    have hmul_le : ((cutDim diag A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
          Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (cutDim diag A : ℝ)) ≤
        (cutDim diag A : ℝ) *
          (Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) := by
      calc ((cutDim diag A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
              Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (cutDim diag A : ℝ))
          ≤ ((cutDim diag A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
              Real.logb 2 (1 + tensorNorm dec.L) :=
            mul_le_mul_of_nonneg_left hlog_err_le (div_nonneg hD_nn hden_pos.le)
        _ = (cutDim diag A : ℝ) *
              (Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) := by
            ring
    have hr_ge_eta : η * (cutDim diag A : ℝ) ≤ ((PlacedTensor.flattenCut dec.Z A).rank : ℝ) := by
      have h1 : (1 - dec.modularLeakage) * (cutDim diag A : ℝ) -
          (cutDim diag A : ℝ) *
            (Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) ≤
          ((PlacedTensor.flattenCut dec.Z A).rank : ℝ) := by
        linarith [hbd, hmul_le]
      have h2 : η * (cutDim diag A : ℝ) ≤
          (1 - dec.modularLeakage -
            Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
          (cutDim diag A : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by linarith [hmargin]) hD_nn
      linarith
    have hηD_pos : 0 < η * (cutDim diag A : ℝ) := mul_pos hη0 (by linarith)
    have hlog_mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hηD_pos hr_ge_eta
    have hlog_eq : Real.logb 2 (η * (cutDim diag A : ℝ)) =
        Real.logb 2 (cutDim diag A : ℝ) - Real.logb 2 (1 / η) := by
      rw [Real.logb_mul hη0.ne' (by linarith), one_div, Real.logb_inv]
      ring
    linarith [hlog_mono, hlog_eq]
  have hsum : ∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal *
          (Real.logb 2 (cutDim diag A : ℝ) - Real.logb 2 (1 / η)) ≤
      ∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal *
          Real.logb 2 ((PlacedTensor.flattenCut dec.Z A).rank : ℝ) := by
    refine Finset.sum_le_sum fun A _ => ?_
    exact mul_le_mul_of_nonneg_left (hcut A) ENNReal.toReal_nonneg
  have hrew : ∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal *
          (Real.logb 2 (cutDim diag A : ℝ) - Real.logb 2 (1 / η)) =
      (∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal * Real.logb 2 (cutDim diag A : ℝ)) -
      (∑ A ∈ nontrivialCuts S, (CroftonSpace.mu (cutWalls emb A)).toReal) * Real.logb 2 (1 / η) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hrew] at hsum
  linarith

/-- Concrete hyperbolic specialization of `unconditional_two_error_croftonCutEnergy_bound` on `ℍ`. -/
theorem hyperbolic_two_error_croftonCutEnergy_bound
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ UpperHalfPlane)
    (diag : SharedIndexDiagram S) {p b q : ℕ}
    (dec : PrimeTwoErrorDecomp (SharedIndexDiagram.eval diag) p b q)
    (hL : tensorNorm dec.L < 1)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hmargin : dec.modularLeakage +
      Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) ≤ 1 - η) :
    diagramCroftonCost emb diag - croftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η) ≤
      croftonCutEnergy emb dec.Z :=
  unconditional_two_error_croftonCutEnergy_bound emb
    (fun x => measurableSet_hypSide_false (emb x)) diag dec hL η hη0 hη1 hmargin

/-- Concrete 1D Euclidean specialization of `unconditional_two_error_croftonCutEnergy_bound` on `ℝ¹`. -/
theorem euc1_two_error_croftonCutEnergy_bound
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ Euc 1)
    (diag : SharedIndexDiagram S) {p b q : ℕ}
    (dec : PrimeTwoErrorDecomp (SharedIndexDiagram.eval diag) p b q)
    (hL : tensorNorm dec.L < 1)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hmargin : dec.modularLeakage +
      Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) ≤ 1 - η) :
    diagramCroftonCost emb diag - croftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η) ≤
      croftonCutEnergy emb dec.Z :=
  unconditional_two_error_croftonCutEnergy_bound emb
    (fun x => measurableSet_euc1Side_false (emb x)) diag dec hL η hη0 hη1 hmargin

/-- Arbitrary-dimension `D` Gaussian Euclidean specialization of `unconditional_two_error_croftonCutEnergy_bound`. -/
theorem eucD_two_error_croftonCutEnergy_bound (D : ℕ)
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ Euc D)
    (diag : SharedIndexDiagram S) {p b q : ℕ}
    (dec : PrimeTwoErrorDecomp (SharedIndexDiagram.eval diag) p b q)
    (hL : tensorNorm dec.L < 1)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hmargin : dec.modularLeakage +
      Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) ≤ 1 - η) :
    letI := gaussianCalibratedEuclideanCrofton D
    diagramCroftonCost emb diag - croftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η) ≤
      croftonCutEnergy emb dec.Z :=
  letI := gaussianCalibratedEuclideanCrofton D
  unconditional_two_error_croftonCutEnergy_bound emb
    (fun x => measurableSet_eucDSide_false D (emb x)) diag dec hL η hη0 hη1 hmargin

/-- Concrete `3D` Euclidean specialization of `unconditional_two_error_croftonCutEnergy_bound` on `ℝ³`. -/
theorem euc3_two_error_croftonCutEnergy_bound
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ Euc 3)
    (diag : SharedIndexDiagram S) {p b q : ℕ}
    (dec : PrimeTwoErrorDecomp (SharedIndexDiagram.eval diag) p b q)
    (hL : tensorNorm dec.L < 1)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hmargin : dec.modularLeakage +
      Real.logb 2 (1 + tensorNorm dec.L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) ≤ 1 - η) :
    diagramCroftonCost emb diag - croftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η) ≤
      croftonCutEnergy emb dec.Z :=
  eucD_two_error_croftonCutEnergy_bound 3 emb diag dec hL η hη0 hη1 hmargin

/-- **Unconditional Mod-2 Equilateral Triangle Rigidity (`0 sorry`, Zero `CroftonSpectralSystem` Hypothesis):**
Resolves the `croftonCutEnergy` counterpart of `Mod2TriangleSpectralConjecture` unconditionally on
`instCalibratedEuclideanCrofton2` in `Euc 2`. -/
theorem mod2_triangle_croftonCutEnergy_rigidity
    (emb : Fin 3 ↪ Euc 2)
    (_hequil : dist (emb 0) (emb 1) = 1 ∧ dist (emb 1) (emb 2) = 1 ∧ dist (emb 0) (emb 2) = 1)
    (harea : croftonWidth (Finset.univ.map emb) = (3 / 2 : ℝ))
    (Z_int G_int : PlacedTensor ℤ (Fin 3)
      (SharedIndexDiagram.bondProfile [⟨Finset.univ, Finset.univ_nonempty, 2, by decide⟩]))
    (hmod2 : ∀ idx, (SharedIndexDiagram.eval [⟨Finset.univ, Finset.univ_nonempty, 2, by decide⟩]) idx
                    = (Z_int idx : ℂ) + (2 : ℂ) * (G_int idx : ℂ)) :
    (3 / 2 : ℝ) ≤ croftonCutEnergy emb (fun idx => (Z_int idx : ℂ)) := by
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
  have hrig := mod2_unconditional_croftonCutEnergy_rigidity emb
    (fun x => measurableSet_euc2Side_false (emb x)) diag 1 dec hL0
  have hcost : diagramCroftonCost emb diag = (3 / 2 : ℝ) := by
    simp [diagramCroftonCost, diag, harea, Real.logb_self_eq_one]
  rw [hcost, hZ] at hrig
  exact hrig

end ATG.Tier3
