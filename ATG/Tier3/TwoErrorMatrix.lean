module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import ATG.Tier3.BoxBoundaryContraction

/-!
# Simultaneous Two-Error Matrix Theorem (`L ≠ 0` and `2^q G ≠ 0`)

This module proves the first `sorry`-free simultaneous archimedean (`L`) + `2`-adic (`2^q G_int`)
bound (`two_error_matrix_rank_lower_bound`) on `S = Fin 2` for `Y = D_{0,1}(d) = I_d`:

For any `dec : TwoErrorDecomp Y b q` (`0 < d`, `0 < q`) with Frobenius residual error
`tensorNorm dec.L < 1`, if `r = rank(flattenCut dec.Z {0})` and `β = b / (b + q)`:
`(1 - β) * d - r ≤ (d / (b + q)) * log₂(1 + ‖L‖_F / √d)`.

Proof steps:
1. `exists_unimodular_annihilating_rows`: Unimodular Smith Normal Form / PID elimination yields
   `P ∈ GL_d(ℤ)` annihilating at least `d - r` rows of `Z_int`.
2. Scaling the `d - r` zero rows of `P * (I_d - L)` by `2^{-q}` and the remaining `r` rows by
   `2^b` yields an integer matrix of determinant `± 2^{b*r - q*(d-r)} * det(I_d - L)`.
3. `‖L‖_F < 1` forces `det(I_d - L) ≠ 0`, so `1 ≤ 2^{b*r - q*(d-r)} * ‖det(I_d - L)‖`.
4. `norm_det_one_sub_le`: Applying `IsHermitian` trace/eigenvalue AM-GM to `Bᴴ * B` (`B = I_d - L`)
   plus Frobenius triangle inequality gives `‖det(I_d - L)‖ ≤ (1 + ‖L‖_F / √d)^d`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix
open ATG.Tier2

namespace ATG.Tier3

/-!
## 1. Unimodular Row Annihilation via `ℤ`-Module Smith Normal Form
-/

private lemma int_matrix_unimodular_annihilate_rows {d : ℕ}
    (A_int : Matrix (Fin d) (Fin d) ℤ) :
    let r : ℕ := (A_int.map (Int.castRingHom ℂ)).rank
    ∃ (P : Matrix (Fin d) (Fin d) ℤ) (Pinv : Matrix (Fin d) (Fin d) ℤ)
      (Zrows : Finset (Fin d)),
      P * Pinv = 1 ∧
      Zrows.card = d - r ∧
      ∀ i ∈ Zrows, ∀ j : Fin d, (P * A_int) i j = 0 := by
  classical
  let A_C : Matrix (Fin d) (Fin d) ℂ := A_int.map (Int.castRingHom ℂ)
  let r : ℕ := A_C.rank
  let M_map : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) := A_intᵀ.mulVecLin
  let N : Submodule ℤ (Fin d → ℤ) := LinearMap.ker M_map
  let b₀ : Module.Basis (Fin d) ℤ (Fin d → ℤ) := Pi.basisFun ℤ (Fin d)
  obtain ⟨m, snf⟩ := N.smithNormalForm b₀
  let P : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => snf.bM i j
  let Pinv : Matrix (Fin d) (Fin d) ℤ := (snf.bM.toMatrix b₀)ᵀ
  have hPPinv : P * Pinv = 1 := by
    have hmul : snf.bM.toMatrix b₀ * b₀.toMatrix snf.bM = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip snf.bM b₀
    have hP_eq : P = (b₀.toMatrix snf.bM)ᵀ := by
      ext i j
      simp [P, Matrix.transpose_apply, b₀, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [hP_eq]
    dsimp [Pinv]
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  have hrow_mul : ∀ (v : Fin d → ℤ) (j : Fin d), (A_intᵀ.mulVec v) j = ∑ k : Fin d, v k * A_int k j := by
    intro v j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hzero_f : ∀ t : Fin m, ∀ j : Fin d, (P * A_int) (snf.f t) j = 0 := by
    intro t j
    have hbN_ker : (snf.bN t : Fin d → ℤ) ∈ N := (snf.bN t).2
    have hMv0 : A_intᵀ.mulVec (snf.bN t : Fin d → ℤ) = 0 := hbN_ker
    have hMvj : ∑ k : Fin d, (snf.bN t : Fin d → ℤ) k * A_int k j = 0 := by
      rw [← hrow_mul]
      exact congrFun hMv0 j
    rw [snf.snf t] at hMvj
    have hsm : ∑ k : Fin d, (snf.a t • snf.bM (snf.f t)) k * A_int k j =
        snf.a t * ((P * A_int) (snf.f t) j) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Matrix.mul_apply, P,
        Matrix.of_apply]
    rw [hsm] at hMvj
    have ha_ne : snf.a t ≠ 0 := by
      intro ha0
      apply snf.bN.ne_zero t
      apply Subtype.ext
      rw [snf.snf t, ha0, zero_smul]
      rfl
    exact (mul_eq_zero.mp hMvj).resolve_left ha_ne
  let Fset : Finset (Fin d) := Finset.univ.map snf.f
  let Uset : Finset (Fin d) := Finset.univ \ Fset
  let PA_int : Matrix (Fin d) (Fin d) ℤ := P * A_int
  let B_Q : Matrix {i : Fin d // i ∈ Uset} (Fin d) ℚ :=
    fun i j => (PA_int i.1 j : ℚ)
  have hB_inj : LinearMap.ker B_Qᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra hc_ne
    let denProd : ℕ := ∏ i : {i : Fin d // i ∈ Uset}, (c i).den
    have hden_pos : 0 < denProd := Finset.prod_pos fun i _ => (c i).den_pos
    have hden_ne : (denProd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    let c_int : {i : Fin d // i ∈ Uset} → ℤ := fun i =>
      (c i).num * ((denProd / (c i).den : ℕ) : ℤ)
    have hc_int_cast : ∀ i : {i : Fin d // i ∈ Uset}, (c_int i : ℚ) = (denProd : ℚ) * c i := by
      intro i
      have hdvd : (c i).den ∣ denProd :=
        Finset.dvd_prod_of_mem (fun x => (c x).den) (Finset.mem_univ i)
      have hdiv : ((denProd / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) = (denProd : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hci_den_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_pos.ne'
      have hmul : (c_int i : ℚ) * ((c i).den : ℚ) = ((denProd : ℚ) * c i) * ((c i).den : ℚ) := by
        dsimp [c_int]
        push_cast
        calc ((c i).num : ℚ) * ((denProd / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)
            = ((c i).num : ℚ) * (((denProd / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)) := by ring
          _ = ((c i).num : ℚ) * (denProd : ℚ) := by rw [hdiv]
          _ = (denProd : ℚ) * ((c i).num : ℚ) := by ring
          _ = (denProd : ℚ) * (c i * ((c i).den : ℚ)) := by rw [Rat.mul_den_eq_num]
          _ = ((denProd : ℚ) * c i) * ((c i).den : ℚ) := by ring
      exact mul_right_cancel₀ hci_den_ne hmul
    let v : Fin d → ℤ := ∑ i : {i : Fin d // i ∈ Uset}, c_int i • snf.bM i.1
    have hv_ker : v ∈ N := by
      change A_intᵀ.mulVec v = 0
      ext j
      rw [hrow_mul]
      have hv_sum : (∑ k : Fin d, v k * A_int k j) =
          ∑ i : {i : Fin d // i ∈ Uset}, c_int i * (PA_int i.1 j) := by
        dsimp [v, PA_int, P]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_assoc, ← Finset.mul_sum, Matrix.mul_apply, Matrix.of_apply]
      have hv_Q : ((∑ i : {i : Fin d // i ∈ Uset}, c_int i * PA_int i.1 j : ℤ) : ℚ) = 0 := by
        push_cast
        have hcj : (B_Qᵀ *ᵥ c) j = 0 := congrFun hc j
        have hsum_Q : (∑ i : {i : Fin d // i ∈ Uset}, (c_int i : ℚ) * (PA_int i.1 j : ℚ)) =
            (denProd : ℚ) * (B_Qᵀ *ᵥ c) j := by
          dsimp [Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hc_int_cast i]
          dsimp [B_Q]
          ring
        rw [hsum_Q, hcj, mul_zero]
      rw [hv_sum]
      exact Int.cast_injective hv_Q
    have hcoeff0 : ∀ i : {i : Fin d // i ∈ Uset}, c_int i = 0 := by
      intro i
      have hi_not_range : i.1 ∉ Set.range snf.f := by
        rintro ⟨t, ht⟩
        have him : i.1 ∈ Fset := Finset.mem_map.mpr ⟨t, Finset.mem_univ t, ht⟩
        exact (Finset.mem_sdiff.mp i.2).2 him
      have hrepr0 := snf.repr_eq_zero_of_notMem_range ⟨v, hv_ker⟩ hi_not_range
      have hrepr_val : snf.bM.repr v i.1 = c_int i := by
        dsimp [v]
        rw [map_sum]
        have hsum_eval : ∀ s : Finset {x : Fin d // x ∈ Uset},
            (∑ x ∈ s, snf.bM.repr (c_int x • snf.bM x.1)) i.1 =
              ∑ x ∈ s, (snf.bM.repr (c_int x • snf.bM x.1)) i.1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]
        rw [hsum_eval Uset.attach, Finset.sum_eq_single i]
        · rw [map_smul, Module.Basis.repr_self]
          simp
        · intro x _ hx
          have hxne : x.1 ≠ i.1 := fun h => hx (Subtype.ext h)
          rw [map_smul, Module.Basis.repr_self]
          simp [hxne]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [← hrepr_val]
      exact hrepr0
    apply hc_ne
    ext i
    have hci := hcoeff0 i
    have h0 : (denProd : ℚ) * c i = 0 := by
      rw [← hc_int_cast i, hci, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hden_ne
  have hBQ_rank : B_Q.rank = Uset.card := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
    have hrn := LinearMap.finrank_range_add_finrank_ker B_Qᵀ.mulVecLin
    rw [hB_inj, finrank_bot, add_zero, Module.finrank_pi ℚ, Fintype.card_coe] at hrn
    exact hrn
  have hBQ_surj : Function.Surjective B_Q.mulVecLin := by
    have hr_top : LinearMap.range B_Q.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Matrix.finrank_range_mulVecLin, hBQ_rank, Module.finrank_pi ℚ, Fintype.card_coe]
    intro y
    have hy : y ∈ LinearMap.range B_Q.mulVecLin := hr_top ▸ Submodule.mem_top
    exact hy
  have hR_ex : ∃ R_Q : Matrix (Fin d) {i : Fin d // i ∈ Uset} ℚ, B_Q * R_Q = 1 := by
    have hsol : ∀ u : {i : Fin d // i ∈ Uset}, ∃ x : Fin d → ℚ, B_Q.mulVec x = Pi.single u 1 :=
      fun u => hBQ_surj (Pi.single u 1)
    choose x hx using hsol
    let R_Q : Matrix (Fin d) {i : Fin d // i ∈ Uset} ℚ := Matrix.of fun j u => x u j
    refine ⟨R_Q, ?_⟩
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hmv := congrFun (hx i₂) i₁
    simpa [Matrix.mulVec, dotProduct, R_Q, Pi.single_apply, eq_comm] using hmv
  obtain ⟨R_Q, hBR⟩ := hR_ex
  let Qsel : Matrix {i : Fin d // i ∈ Uset} (Fin d) ℂ := fun r c => if r.1 = c then 1 else 0
  let PA_C : Matrix (Fin d) (Fin d) ℂ := PA_int.map (Int.castRingHom ℂ)
  let B_C : Matrix {i : Fin d // i ∈ Uset} (Fin d) ℂ := B_Q.map (Rat.castHom ℂ)
  let R_C : Matrix (Fin d) {i : Fin d // i ∈ Uset} ℂ := R_Q.map (Rat.castHom ℂ)
  have hBC_eq : Qsel * PA_C = B_C := by
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single r.1]
    · have h1 : Qsel r r.1 = 1 := ite_eq_left rfl
      have h2 : PA_C r.1 c = ((PA_int r.1 c : ℤ) : ℂ) := Matrix.map_apply
      have h3 : B_C r c = ((B_Q r c : ℚ) : ℂ) := Matrix.map_apply
      rw [h1, one_mul, h2, h3]
      simp [B_Q]
    · intro k _ hk
      simp [Qsel, hk.symm]
    · intro hm; exact absurd (Finset.mem_univ r.1) hm
  have hU_le_PAC : Uset.card ≤ PA_C.rank := by
    have h1 : B_C * R_C = 1 := by
      have hm := congrArg (Matrix.map · (Rat.castHom ℂ)) hBR
      change Matrix.map B_Q (Rat.castHom ℂ) * Matrix.map R_Q (Rat.castHom ℂ) = 1
      rw [← Matrix.map_mul, hm, Matrix.map_one _ (map_zero _) (map_one _)]
    calc Uset.card
        = (1 : Matrix {i : Fin d // i ∈ Uset} {i : Fin d // i ∈ Uset} ℂ).rank := by
            rw [Matrix.rank_one, Fintype.card_coe]
      _ = (Qsel * PA_C * R_C).rank := by rw [hBC_eq, h1]
      _ ≤ (Qsel * PA_C).rank := Matrix.rank_mul_le_left _ _
      _ ≤ PA_C.rank := Matrix.rank_mul_le_right _ _
  have hPAC_le_r : PA_C.rank ≤ r := by
    have hmap : PA_C = (P.map (Int.castRingHom ℂ)) * A_C := by
      simp [PA_C, PA_int, A_C, Matrix.map_mul]
    rw [hmap]
    exact Matrix.rank_mul_le_right _ _
  have hF_card : Fset.card = m := by
    rw [Finset.card_map, Finset.card_fin]
  have hU_card : Uset.card = d - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Fset), Finset.card_univ, Fintype.card_fin,
      hF_card]
  have h_le_m : d - r ≤ m := by omega
  obtain ⟨Zrows, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq (by rw [hF_card]; exact h_le_m : d - r ≤ Fset.card)
  refine ⟨P, Pinv, Zrows, hPPinv, hZ_card, fun i hi j => ?_⟩
  have hiF : i ∈ Fset := hZ_sub hi
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hiF
  exact hzero_f t j

/-!
## 2. Invertibility and Hermitian Determinant Bound for `I_d - M_L`
-/

private lemma one_sub_det_ne_zero_of_frob_lt_one {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 < 1) :
    (1 - M).det ≠ 0 := by
  intro hdet0
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hv_fix : M.mulVec v = v := by
    have h1 : (1 - M).mulVec v = v - M.mulVec v := by
      simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h1, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  have hv_norm_pos : 0 < ∑ j : Fin d, ‖v j‖ ^ 2 := by
    have hex : ∃ j₀ : Fin d, v j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    have hpos_j : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
    have hle : ‖v j₀‖ ^ 2 ≤ ∑ j : Fin d, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ j₀)
    linarith
  have hrow_cs : ∀ i : Fin d, ‖(M.mulVec v) i‖ ^ 2 ≤
      (∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) := by
    intro i
    have htri : ‖(M.mulVec v) i‖ ≤ ∑ j : Fin d, ‖M i j‖ * ‖v j‖ := by
      simpa [Matrix.mulVec, dotProduct, norm_mul] using norm_sum_le Finset.univ (fun j => M i j * v j)
    have hsq : ‖(M.mulVec v) i‖ ^ 2 ≤ (∑ j : Fin d, ‖M i j‖ * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖v j‖))
  have hsum_le : ∑ i : Fin d, ‖(M.mulVec v) i‖ ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) := by
    calc ∑ i : Fin d, ‖(M.mulVec v) i‖ ^ 2
        ≤ ∑ i : Fin d, (∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hrow_cs i
      _ = (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) := by
          rw [← Finset.sum_mul]
  rw [hv_fix] at hsum_le
  have hstrict : (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) <
      1 * (∑ j : Fin d, ‖v j‖ ^ 2) :=
    mul_lt_mul_of_pos_right hM hv_norm_pos
  linarith

private lemma norm_det_le_frob_div_sqrt_pow {d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    ‖B.det‖ ≤ (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) / Real.sqrt (d : ℝ)) ^ d := by
  let H : Matrix (Fin d) (Fin d) ℂ := Bᴴ * B
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have h_eigs_nn : ∀ i : Fin d, 0 ≤ hH.eigenvalues i :=
    fun i => Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i
  have h_det_sq : ‖B.det‖ ^ 2 = ∏ i : Fin d, hH.eigenvalues i := by
    have hHdet : H.det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [H]
      rw [Matrix.det_mul, Matrix.det_conjTranspose]
      have hsq : star B.det * B.det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq]
        apply Complex.ext
        · simp [Complex.mul_re, Complex.normSq_apply]
        · simp [Complex.mul_im]; ring
      exact hsq
    rw [hH.det_eq_prod_eigenvalues] at hHdet
    simp only [Complex.coe_algebraMap] at hHdet
    rw [← Complex.ofReal_prod] at hHdet
    exact (Complex.ofReal_injective hHdet).symm
  have h_tr_eq : ∑ i : Fin d, hH.eigenvalues i = ∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2 := by
    have htr := hH.trace_eq_sum_eigenvalues
    simp only [Complex.coe_algebraMap] at htr
    rw [← Complex.ofReal_sum] at htr
    have hre := congrArg Complex.re htr
    have hlhs : H.trace.re = ∑ j : Fin d, ∑ i : Fin d, ‖B i j‖ ^ 2 := by
      dsimp [H, Matrix.trace, Matrix.diag]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.mul_re, Complex.normSq_apply]
    rw [hlhs, Complex.ofReal_re, Finset.sum_comm] at hre
    exact hre.symm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h_amgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ) / (d : ℝ)) hH.eigenvalues
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, hd_pos.ne'])
    (fun i _ => h_eigs_nn i)
  have hprod_rpow_gen : ∀ s : Finset (Fin d),
      (∏ i ∈ s, hH.eigenvalues i ^ ((1 : ℝ) / (d : ℝ))) =
        (∏ i ∈ s, hH.eigenvalues i) ^ ((1 : ℝ) / (d : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
        Real.mul_rpow (h_eigs_nn a) (Finset.prod_nonneg fun i _ => h_eigs_nn i)]
  have hprod_rpow := hprod_rpow_gen Finset.univ
  have harith_eq : (∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) * hH.eigenvalues i) =
      (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) / (d : ℝ) := by
    rw [← Finset.mul_sum, h_tr_eq]
    ring
  rw [hprod_rpow, harith_eq, ← h_det_sq] at h_amgm
  have hpow_d : ((‖B.det‖ ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) ≤
      ((∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) / (d : ℝ)) ^ (d : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) h_amgm (by positivity)
  have hleft : ((‖B.det‖ ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) = ‖B.det‖ ^ 2 := by
    rw [← Real.rpow_mul (sq_nonneg _), one_div, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  rw [hleft, Real.rpow_natCast] at hpow_d
  have h_rhs_sq : ((∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) / (d : ℝ)) ^ d =
      ((Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) / Real.sqrt (d : ℝ)) ^ d) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    symm
    rw [← pow_mul, mul_comm d 2, pow_mul, div_pow, Real.sq_sqrt hnn, Real.sq_sqrt hd_pos.le]
  rw [h_rhs_sq] at hpow_d
  exact abs_le_of_sq_le_sq' hpow_d (by positivity) |>.2

private lemma frob_norm_one_sub_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖((1 : Matrix (Fin d) (Fin d) ℂ) - M) i j‖ ^ 2) ≤
      Real.sqrt (d : ℝ) + Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) := by
  let S₁ : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2
  let S₂ : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2
  have hS₁ : S₁ = (d : ℝ) := by
    dsimp [S₁]
    have hrow : ∀ i : Fin d, (∑ j : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2) = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Matrix.one_apply_ne hj.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    simp [hrow]
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs_pair : (∑ p : Fin d × Fin d,
      ‖(1 : Matrix (Fin d) (Fin d) ℂ) p.1 p.2‖ * ‖M p.1 p.2‖) ^ 2 ≤ S₁ * S₂ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖(1 : Matrix (Fin d) (Fin d) ℂ) p.1 p.2‖)
      (fun p => ‖M p.1 p.2‖)
    simpa [S₁, S₂, Fintype.sum_prod_type] using h
  have hcs : (∑ i : Fin d, ∑ j : Fin d,
      ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ * ‖M i j‖) ≤ Real.sqrt (d : ℝ) * Real.sqrt S₂ := by
    have hsum_eq : (∑ p : Fin d × Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℂ) p.1 p.2‖ * ‖M p.1 p.2‖) =
        ∑ i : Fin d, ∑ j : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ * ‖M i j‖ :=
      Fintype.sum_prod_type _
    rw [← hsum_eq, ← Real.sqrt_mul (Nat.cast_nonneg d), ← hS₁]
    exact Real.le_sqrt_of_sq_le hcs_pair
  have hpt : ∀ i j : Fin d, ‖((1 : Matrix (Fin d) (Fin d) ℂ) - M) i j‖ ^ 2 ≤
      ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2 +
        2 * (‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ * ‖M i j‖) + ‖M i j‖ ^ 2 := by
    intro i j
    have htri : ‖((1 : Matrix (Fin d) (Fin d) ℂ) - M) i j‖ ≤
        ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ + ‖M i j‖ := by
      simpa [Matrix.sub_apply] using norm_sub_le ((1 : Matrix (Fin d) (Fin d) ℂ) i j) (M i j)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [hsq]
  have hsum_le : (∑ i : Fin d, ∑ j : Fin d, ‖((1 : Matrix (Fin d) (Fin d) ℂ) - M) i j‖ ^ 2) ≤
      (Real.sqrt (d : ℝ) + Real.sqrt S₂) ^ 2 := by
    calc ∑ i : Fin d, ∑ j : Fin d, ‖((1 : Matrix (Fin d) (Fin d) ℂ) - M) i j‖ ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            (‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2 +
              2 * (‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ * ‖M i j‖) + ‖M i j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = S₁ + 2 * (∑ i : Fin d, ∑ j : Fin d,
            ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ * ‖M i j‖) + S₂ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₁, S₂]
      _ ≤ (d : ℝ) + 2 * (Real.sqrt (d : ℝ) * Real.sqrt S₂) + S₂ := by
          rw [hS₁]; linarith
      _ = (Real.sqrt (d : ℝ) + Real.sqrt S₂) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hS₂_nn]
          ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_le⟩

/-!
## 3. General Prime-`p` Two-Error Decomposition & Matrix Rank Bound
-/

/-- Certified prime-`p` two-error decomposition `Y = Z + G + L` over an arbitrary prime `p`:
- `Z = p^{-b} • Z_int` has `p`-adic precision `b`,
- `G = p^q • G_int` is entrywise divisible by `p^q` (`q ≥ 1`, arbitrary norm!),
- `L = Y - Z - G` is the residual archimedean norm error. -/
structure PrimeTwoErrorDecomp {S : Type} [Fintype S] [DecidableEq S]
    {n : BondProfile S} (Y : PlacedTensor ℂ S n) (p b q : ℕ) where
  hp     : Nat.Prime p
  hq_pos : 0 < q
  Z_int  : PlacedTensor ℤ S n
  G_int  : PlacedTensor ℤ S n

namespace PrimeTwoErrorDecomp

variable {S : Type} [Fintype S] [DecidableEq S] {n : BondProfile S}
  {Y : PlacedTensor ℂ S n} {p b q : ℕ}

def Z (dec : PrimeTwoErrorDecomp Y p b q) : PlacedTensor ℂ S n :=
  fun idx => (p : ℂ) ^ (-(b : ℤ)) * (dec.Z_int idx : ℂ)

def G (dec : PrimeTwoErrorDecomp Y p b q) : PlacedTensor ℂ S n :=
  fun idx => (p : ℂ) ^ (q : ℕ) * (dec.G_int idx : ℂ)

def L (dec : PrimeTwoErrorDecomp Y p b q) : PlacedTensor ℂ S n :=
  fun idx => Y idx - dec.Z idx - dec.G idx

def modularLeakage (_dec : PrimeTwoErrorDecomp Y p b q) : ℝ :=
  (b : ℝ) / ((b : ℝ) + (q : ℝ))

end PrimeTwoErrorDecomp

/-- **Core Matrix-Level Prime-`p` Simultaneous Two-Error Rank Lower Bound:**
Given any `d × d` complex perturbation `M_L` (`‖M_L‖_F < 1`) and integer matrices `Z_int, G_int`
with `I_d - M_L = p^{-b} Z_int + p^q G_int`, the rank `r` of `p^{-b} Z_int` obeys:
`(1 - b / (b + q)) * d - r ≤ (d / ((b + q) * log₂ p)) * log₂(1 + ‖M_L‖_F / √d)`. -/
theorem prime_matrix_two_error_rank_lower_bound
    {d p b q : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hq : 0 < q)
    (Z_int G_int : Matrix (Fin d) (Fin d) ℤ)
    (M_L : Matrix (Fin d) (Fin d) ℂ)
    (hdecomp : (1 : Matrix (Fin d) (Fin d) ℂ) - M_L =
      ((p : ℂ) ^ (-(b : ℤ))) • (Z_int.map (Int.castRingHom ℂ)) +
      ((p : ℂ) ^ (q : ℕ)) • (G_int.map (Int.castRingHom ℂ)))
    (hML : Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M_L i j‖ ^ 2) < 1) :
    let r : ℝ := ((((p : ℂ) ^ (-(b : ℤ))) • (Z_int.map (Int.castRingHom ℂ))).rank : ℝ)
    let β : ℝ := (b : ℝ) / ((b : ℝ) + (q : ℝ))
    (1 - β) * (d : ℝ) - r ≤
      ((d : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
        Real.logb 2 (1 + Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M_L i j‖ ^ 2) / Real.sqrt (d : ℝ)) := by
  classical
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpR_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  let fL : ℝ := Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M_L i j‖ ^ 2)
  have hfL_nn : 0 ≤ fL := Real.sqrt_nonneg _
  have hML_lt1 : ∑ i : Fin d, ∑ j : Fin d, ‖M_L i j‖ ^ 2 < 1 := by
    have hsq := pow_lt_pow_left₀ hML hfL_nn (by norm_num : 2 ≠ 0)
    rw [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact hsq
  let M_Z : Matrix (Fin d) (Fin d) ℂ := ((p : ℂ) ^ (-(b : ℤ))) • (Z_int.map (Int.castRingHom ℂ))
  have hAC_rank : (Z_int.map (Int.castRingHom ℂ)).rank = M_Z.rank := by
    have hsm1 : M_Z = ((p : ℂ) ^ (-(b : ℤ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
        (Z_int.map (Int.castRingHom ℂ)) := by
      dsimp [M_Z]; rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hsm1]
    have h1 : (((p : ℂ) ^ (-(b : ℤ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
        Z_int.map (Int.castRingHom ℂ)).rank ≤ (Z_int.map (Int.castRingHom ℂ)).rank :=
      Matrix.rank_mul_le_right _ _
    have h2 : (Z_int.map (Int.castRingHom ℂ)).rank ≤
        (((p : ℂ) ^ (-(b : ℤ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
          Z_int.map (Int.castRingHom ℂ)).rank := by
      have hinv : ((p : ℂ) ^ (b : ℤ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
          (((p : ℂ) ^ (-(b : ℤ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
            Z_int.map (Int.castRingHom ℂ)) = Z_int.map (Int.castRingHom ℂ) := by
        rw [← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← smul_assoc,
          smul_eq_mul, ← zpow_add₀ hpC_ne, add_neg_cancel, zpow_zero,
          one_smul, Matrix.one_mul]
      calc (Z_int.map (Int.castRingHom ℂ)).rank
          = (((p : ℂ) ^ (b : ℤ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
              (((p : ℂ) ^ (-(b : ℤ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
                Z_int.map (Int.castRingHom ℂ))).rank := by rw [hinv]
        _ ≤ (((p : ℂ) ^ (-(b : ℤ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
              Z_int.map (Int.castRingHom ℂ)).rank := Matrix.rank_mul_le_right _ _
    exact (le_antisymm h1 h2).symm
  obtain ⟨P, Pinv, Zrows, hPPinv, hZ_card, hZ_zero⟩ := int_matrix_unimodular_annihilate_rows Z_int
  let rNat : ℕ := (Z_int.map (Int.castRingHom ℂ)).rank
  have hrNat_eq : rNat = M_Z.rank := hAC_rank
  have hrNat_le : rNat ≤ d := by
    calc rNat ≤ Fintype.card (Fin d) := Matrix.rank_le_card_height _
      _ = d := Fintype.card_fin d
  let P_C : Matrix (Fin d) (Fin d) ℂ := P.map (Int.castRingHom ℂ)
  let Pinv_C : Matrix (Fin d) (Fin d) ℂ := Pinv.map (Int.castRingHom ℂ)
  have hP_C_inv : P_C * Pinv_C = 1 := by
    have hm := congrArg (Matrix.map · (Int.castRingHom ℂ)) hPPinv
    change Matrix.map P (Int.castRingHom ℂ) * Matrix.map Pinv (Int.castRingHom ℂ) = 1
    rw [← Matrix.map_mul, hm, Matrix.map_one _ (map_zero _) (map_one _)]
  have hP_C_det_ne : P_C.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hP_C_inv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  let W : Matrix (Fin d) (Fin d) ℂ := P_C * (1 - M_L)
  let scaleVec : Fin d → ℂ := fun i =>
    if i ∈ Zrows then (p : ℂ) ^ (-(q : ℤ)) else (p : ℂ) ^ (b : ℤ)
  let W_int : Matrix (Fin d) (Fin d) ℤ := fun i j =>
    if i ∈ Zrows then (P * G_int) i j else (p : ℤ) ^ (b + q) * (P * G_int) i j + (P * Z_int) i j
  have hscaled_eq : Matrix.diagonal scaleVec * W = W_int.map (Int.castRingHom ℂ) := by
    ext i j
    rw [Matrix.diagonal_mul]
    have hW_split : W = ((p : ℂ) ^ (-(b : ℤ))) • ((P * Z_int).map (Int.castRingHom ℂ)) +
        ((p : ℂ) ^ (q : ℕ)) • ((P * G_int).map (Int.castRingHom ℂ)) := by
      dsimp [W, P_C]
      rw [hdecomp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      change (p : ℂ) ^ (-(b : ℤ)) • (Matrix.map P (Int.castRingHom ℂ) * Matrix.map Z_int (Int.castRingHom ℂ)) +
          (p : ℂ) ^ q • (Matrix.map P (Int.castRingHom ℂ) * Matrix.map G_int (Int.castRingHom ℂ)) =
        (p : ℂ) ^ (-(b : ℤ)) • Matrix.map (P * Z_int) (Int.castRingHom ℂ) +
          (p : ℂ) ^ q • Matrix.map (P * G_int) (Int.castRingHom ℂ)
      rw [← Matrix.map_mul, ← Matrix.map_mul]
    rw [hW_split]
    by_cases hi : i ∈ Zrows
    · have hPA0 : (P * Z_int) i j = 0 := hZ_zero i hi j
      rw [Matrix.map_apply]
      dsimp only [W_int]
      rw [ite_eq_left hi]
      simp only [scaleVec, hi, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul, hPA0, Int.cast_zero, mul_zero,
        zero_add]
      have hzpow : (p : ℂ) ^ (-(q : ℤ)) * (p : ℂ) ^ (q : ℕ) = 1 := by
        rw [← zpow_natCast (p : ℂ) q, ← zpow_add₀ hpC_ne, neg_add_cancel, zpow_zero]
      calc (p : ℂ) ^ (-(q : ℤ)) * ((p : ℂ) ^ (q : ℕ) * ((P * G_int) i j : ℂ))
          = ((p : ℂ) ^ (-(q : ℤ)) * (p : ℂ) ^ (q : ℕ)) * ((P * G_int) i j : ℂ) := by ring
        _ = ((P * G_int) i j : ℂ) := by rw [hzpow, one_mul]
    · rw [Matrix.map_apply]
      dsimp only [W_int]
      rw [ite_eq_right hi]
      simp only [scaleVec, hi, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul]
      have hb_eq : (p : ℂ) ^ (b : ℤ) * (p : ℂ) ^ (-(b : ℤ)) = 1 := by
        rw [← zpow_add₀ hpC_ne, add_neg_cancel, zpow_zero]
      have hbq_eq : (p : ℂ) ^ (b : ℤ) * (p : ℂ) ^ (q : ℕ) = (p : ℂ) ^ (b + q) := by
        rw [← zpow_natCast (p : ℂ) q, ← zpow_natCast (p : ℂ) (b + q),
          ← zpow_add₀ hpC_ne, Nat.cast_add]
      rw [mul_add, ← mul_assoc, hb_eq, one_mul, ← mul_assoc, hbq_eq]
      push_cast
      ring
  let k : ℤ := W_int.det
  have hk_det : (Matrix.diagonal scaleVec).det * W.det = (k : ℂ) := by
    have hdet := congrArg Matrix.det hscaled_eq
    have hdet_map : (W_int.map (Int.castRingHom ℂ)).det = (k : ℂ) := by
      dsimp [k]
      exact (RingHom.map_det (Int.castRingHom ℂ) W_int).symm
    rw [Matrix.det_mul, hdet_map] at hdet
    exact hdet
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have h1ML_ne : (1 - M_L).det ≠ 0 := one_sub_det_ne_zero_of_frob_lt_one M_L hML_lt1
    have hW_ne : W.det ≠ 0 := by
      dsimp [W]; rw [Matrix.det_mul]; exact mul_ne_zero hP_C_det_ne h1ML_ne
    have hdiag_ne : (Matrix.diagonal scaleVec).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      dsimp [scaleVec]
      split_ifs <;> positivity
    rw [hk0, Int.cast_zero] at hk_det
    exact absurd hk_det (mul_ne_zero hdiag_ne hW_ne)
  have hk_norm_ge1 : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne0
    have h1R : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
    simpa using h1R
  have hP_norm : ‖P_C.det‖ = 1 := by
    have hPu : IsUnit P.det := by
      have hm := congrArg Matrix.det hPPinv
      rw [Matrix.det_mul, Matrix.det_one] at hm
      exact isUnit_iff_exists_inv.mpr ⟨Pinv.det, hm⟩
    have hmap : P_C.det = (P.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) P).symm
    rw [hmap]
    rcases Int.isUnit_iff.mp hPu with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hdiag_prod : ‖(Matrix.diagonal scaleVec).det‖ =
      (p : ℝ) ^ ((b : ℝ) * (rNat : ℝ) - (q : ℝ) * ((d - rNat : ℕ) : ℝ)) := by
    rw [Matrix.det_diagonal]
    have h_exp : (∏ i : Fin d, scaleVec i) =
        (p : ℂ) ^ (∑ i : Fin d, if i ∈ Zrows then -(q : ℤ) else (b : ℤ)) := by
      have hterm : ∀ i : Fin d, scaleVec i =
          (p : ℂ) ^ (if i ∈ Zrows then -(q : ℤ) else (b : ℤ)) := fun i => by
        dsimp [scaleVec]; split_ifs <;> rfl
      simp_rw [hterm]
      clear hterm
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hpC_ne]
    rw [h_exp]
    have hnorm_zpow : ∀ z : ℤ, ‖(p : ℂ) ^ z‖ = (p : ℝ) ^ (z : ℝ) := fun z => by
      rw [norm_zpow, Complex.norm_natCast, Real.rpow_intCast]
    rw [hnorm_zpow]
    congr 1
    have hcomp_card : (Finset.univ \ Zrows).card = rNat := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Zrows), Finset.card_univ, Fintype.card_fin,
        hZ_card]
      omega
    have hsum_split : (∑ i : Fin d, if i ∈ Zrows then -(q : ℤ) else (b : ℤ)) =
        ((b : ℤ) * (rNat : ℤ) - (q : ℤ) * ((d - rNat : ℕ) : ℤ)) := by
      have h1 : (∑ i : Fin d, if i ∈ Zrows then -(q : ℤ) else (b : ℤ)) =
          (∑ i ∈ Zrows, -(q : ℤ)) + ∑ i ∈ Finset.univ \ Zrows, (b : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Zrows)]
        congr 1
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
        · have hf : Finset.univ.filter (· ∉ Zrows) = Finset.univ \ Zrows := by
            ext i; simp
          rw [hf]
          exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
      rw [h1, Finset.sum_const, Finset.sum_const, hZ_card, hcomp_card, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [hsum_split]
    push_cast
    ring
  have hnorm_det_bd : ‖(1 - M_L).det‖ ≤ (1 + fL / Real.sqrt (d : ℝ)) ^ d := by
    have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have h1 := norm_det_le_frob_div_sqrt_pow hd (1 - M_L)
    have h2 := frob_norm_one_sub_le M_L
    have h3 : Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(1 - M_L) i j‖ ^ 2) / Real.sqrt (d : ℝ) ≤
        1 + fL / Real.sqrt (d : ℝ) := by
      calc Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(1 - M_L) i j‖ ^ 2) / Real.sqrt (d : ℝ)
          ≤ (Real.sqrt (d : ℝ) + Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M_L i j‖ ^ 2)) /
              Real.sqrt (d : ℝ) := div_le_div_of_nonneg_right h2 hd_pos.le
        _ = 1 + fL / Real.sqrt (d : ℝ) := by
            rw [add_div, div_self hd_pos.ne']
    exact h1.trans (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hd_pos.le) h3 d)
  have hnorm_k_le : ‖(k : ℂ)‖ ≤
      (p : ℝ) ^ ((b : ℝ) * (rNat : ℝ) - (q : ℝ) * ((d - rNat : ℕ) : ℝ)) *
        (1 + fL / Real.sqrt (d : ℝ)) ^ d := by
    rw [← hk_det, norm_mul, hdiag_prod]
    have hW_norm : ‖W.det‖ = ‖(1 - M_L).det‖ := by
      dsimp [W]; rw [Matrix.det_mul, norm_mul, hP_norm, one_mul]
    rw [hW_norm]
    exact mul_le_mul_of_nonneg_left hnorm_det_bd (Real.rpow_nonneg hpR_pos.le _)
  have h_ineq_prod : (1 : ℝ) ≤
      (p : ℝ) ^ ((b : ℝ) * (rNat : ℝ) - (q : ℝ) * ((d - rNat : ℕ) : ℝ)) *
        (1 + fL / Real.sqrt (d : ℝ)) ^ d :=
    hk_norm_ge1.trans hnorm_k_le
  have hlogp_pos : 0 < Real.logb 2 (p : ℝ) := Real.logb_pos (by norm_num) hp_gt1
  have hlog_le : (0 : ℝ) ≤
      ((b : ℝ) * (rNat : ℝ) - (q : ℝ) * ((d - rNat : ℕ) : ℝ)) * Real.logb 2 (p : ℝ) +
      (d : ℝ) * Real.logb 2 (1 + fL / Real.sqrt (d : ℝ)) := by
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have h1L_pos : 0 < 1 + fL / Real.sqrt (d : ℝ) := by positivity
    have hppow_pos : 0 < (p : ℝ) ^ ((b : ℝ) * (rNat : ℝ) - (q : ℝ) * ((d - rNat : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos hpR_pos _
    have hprod_pos : 0 < (p : ℝ) ^ ((b : ℝ) * (rNat : ℝ) - (q : ℝ) * ((d - rNat : ℕ) : ℝ)) *
        (1 + fL / Real.sqrt (d : ℝ)) ^ d := by positivity
    have hlogb := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1) h_ineq_prod
    rw [Real.logb_one, Real.logb_mul hppow_pos.ne' (pow_ne_zero d h1L_pos.ne'),
      Real.logb_rpow_eq_mul_logb_of_pos hpR_pos, Real.logb_pow] at hlogb
    exact hlogb
  have hsub_cast : ((d - rNat : ℕ) : ℝ) = (d : ℝ) - (rNat : ℝ) := by
    rw [Nat.cast_sub hrNat_le]
  have hbq_pos : (0 : ℝ) < (b : ℝ) + (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hden_pos : 0 < ((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ) := mul_pos hbq_pos hlogp_pos
  rw [hsub_cast] at hlog_le
  have hlin : ((q : ℝ) * (d : ℝ) - ((b : ℝ) + (q : ℝ)) * (rNat : ℝ)) * Real.logb 2 (p : ℝ) ≤
      (d : ℝ) * Real.logb 2 (1 + fL / Real.sqrt (d : ℝ)) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hlin hden_pos.le
  have hlhs_eq : (((q : ℝ) * (d : ℝ) - ((b : ℝ) + (q : ℝ)) * (rNat : ℝ)) * Real.logb 2 (p : ℝ)) /
      (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) =
      (1 - (b : ℝ) / ((b : ℝ) + (q : ℝ))) * (d : ℝ) - (rNat : ℝ) := by
    field_simp [hbq_pos.ne', hlogp_pos.ne']
    ring
  have hrhs_eq : ((d : ℝ) * Real.logb 2 (1 + fL / Real.sqrt (d : ℝ))) /
      (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) =
      ((d : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
        Real.logb 2 (1 + fL / Real.sqrt (d : ℝ)) := by
    ring
  dsimp only [fL] at hdiv hrhs_eq ⊢
  rw [← hrNat_eq, ← hlhs_eq, ← hrhs_eq]
  exact hdiv

/-- **Simultaneous Prime-`p` Two-Error Matrix Bound on `Fin 2` (`0 < d`, `p.Prime`, `0 < q`, `‖L‖_F < 1`):**
`(1 - β) * d - r ≤ (d / ((b + q) * log₂ p)) * log₂(1 + ‖L‖_F / √d)`. -/
theorem prime_two_error_matrix_rank_lower_bound
    {d p b q : ℕ} (hd : 0 < d)
    (dec : PrimeTwoErrorDecomp (PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d) p b q)
    (hL : tensorNorm dec.L < 1) :
    let r : ℝ := ((PlacedTensor.flattenCut dec.Z ({0} : Finset (Fin 2))).rank : ℝ)
    let β : ℝ := dec.modularLeakage
    (1 - β) * (d : ℝ) - r ≤
      ((d : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
        Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (d : ℝ)) := by
  classical
  let Y := PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d
  let n_si : BondProfile (Fin 2) := fun x => if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1
  have hn_si : ∀ x : Fin 2, n_si x = d := fun _ => ite_eq_left (Finset.mem_univ _)
  let rowEq : ((x : {x : Fin 2 // x ∈ ({0} : Finset (Fin 2))}) → Fin (n_si x.1)) ≃ Fin d :=
    { toFun := fun f => Fin.cast (hn_si 0) (f ⟨0, Finset.mem_singleton_self 0⟩)
      invFun := fun i x => Fin.cast (hn_si x.1).symm i
      left_inv := fun f => by
        ext x
        have hx : x.1 = 0 := Finset.mem_singleton.mp x.2
        have hsub : x = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext hx
        rw [hsub]; simp
      right_inv := fun i => by simp }
  let colEq : ((x : {x : Fin 2 // x ∉ ({0} : Finset (Fin 2))}) → Fin (n_si x.1)) ≃ Fin d :=
    { toFun := fun f => Fin.cast (hn_si 1) (f ⟨1, by simp⟩)
      invFun := fun j x => Fin.cast (hn_si x.1).symm j
      left_inv := fun f => by
        ext x
        have hx : x.1 = 1 := by
          have h0 : x.1 ≠ 0 := by simpa using x.2
          rcases x with ⟨xv, hx⟩
          fin_cases xv <;> simp_all
        have hsub : x = ⟨1, by simp⟩ := Subtype.ext hx
        rw [hsub]; simp
      right_inv := fun j => by simp }
  let idxOf : Fin d → Fin d → ((x : Fin 2) → Fin (n_si x)) := fun i j x =>
    Fin.cast (hn_si x).symm (if x = 0 then i else j)
  have idxOf_bij : ∀ i j : Fin d, idxOf i j = fun x =>
      if h : x ∈ ({0} : Finset (Fin 2)) then rowEq.symm i ⟨x, h⟩ else colEq.symm j ⟨x, h⟩ := by
    intro i j
    ext x
    by_cases hx : x = 0
    · subst hx
      simp [idxOf, rowEq]
    · have hx1 : x = 1 := by omega
      subst hx1
      simp [idxOf, colEq]
  let A_int : Matrix (Fin d) (Fin d) ℤ := fun i j => dec.Z_int (idxOf i j)
  let G_intM : Matrix (Fin d) (Fin d) ℤ := fun i j => dec.G_int (idxOf i j)
  let M_L : Matrix (Fin d) (Fin d) ℂ := fun i j => dec.L (idxOf i j)
  let M_Z : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.reindex rowEq colEq (PlacedTensor.flattenCut dec.Z ({0} : Finset (Fin 2)))
  have hMZ_eq : M_Z = ((p : ℂ) ^ (-(b : ℤ))) • (A_int.map (Int.castRingHom ℂ)) := by
    ext i j
    simp only [M_Z, Matrix.reindex_apply, Matrix.submatrix_apply, PlacedTensor.flattenCut,
      PrimeTwoErrorDecomp.Z, Matrix.smul_apply, smul_eq_mul, A_int]
    rw [← idxOf_bij i j]
    rfl
  have hMZ_rank : M_Z.rank = (PlacedTensor.flattenCut dec.Z ({0} : Finset (Fin 2))).rank :=
    Matrix.rank_reindex rowEq colEq _
  have hY_id : ∀ i j : Fin d, Y (idxOf i j) = if i = j then 1 else 0 := by
    intro i j
    dsimp [Y, PlacedTensor.sharedIndex, idxOf]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        rw [ite_eq_right]
        intro h
        have h0 := h 0 (Finset.mem_univ _)
        simp at h0
        exact hk (Fin.ext h0.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right]
      intro h
      have h0 := h 0 (Finset.mem_univ _)
      have h1 := h 1 (Finset.mem_univ _)
      simp at h0 h1
      exact hij (Fin.ext (h0.trans h1.symm))
  have hdecomp_mat : (1 : Matrix (Fin d) (Fin d) ℂ) - M_L =
      ((p : ℂ) ^ (-(b : ℤ))) • (A_int.map (Int.castRingHom ℂ)) +
      ((p : ℂ) ^ (q : ℕ)) • (G_intM.map (Int.castRingHom ℂ)) := by
    ext i j
    have hLij : M_L i j = Y (idxOf i j) - (p : ℂ) ^ (-(b : ℤ)) * (A_int i j : ℂ) -
        (p : ℂ) ^ (q : ℕ) * (G_intM i j : ℂ) := by
      dsimp [M_L, PrimeTwoErrorDecomp.L, PrimeTwoErrorDecomp.Z, PrimeTwoErrorDecomp.G, A_int, G_intM]
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.map_apply, hLij, hY_id i j]
    change (if i = j then (1 : ℂ) else 0) - _ =
      (p : ℂ) ^ (-(b : ℤ)) * (A_int i j : ℂ) + (p : ℂ) ^ (q : ℕ) * (G_intM i j : ℂ)
    ring
  have hML_frob : Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M_L i j‖ ^ 2) = tensorNorm dec.L := by
    congr 1
    dsimp [tensorNormSq, M_L]
    let eIdx : Fin d × Fin d ≃ ((x : Fin 2) → Fin (n_si x)) :=
      { toFun := fun p => idxOf p.1 p.2
        invFun := fun f => (Fin.cast (hn_si 0) (f 0), Fin.cast (hn_si 1) (f 1))
        left_inv := fun p => by ext <;> simp [idxOf]
        right_inv := fun f => by ext x; fin_cases x <;> simp [idxOf] }
    rw [← Equiv.sum_comp eIdx (fun idx => ‖dec.L idx‖ ^ 2), Fintype.sum_prod_type]
    rfl
  have hML_lt1 : Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M_L i j‖ ^ 2) < 1 := by
    rwa [hML_frob]
  have hmain := prime_matrix_two_error_rank_lower_bound hd dec.hp dec.hq_pos A_int G_intM M_L hdecomp_mat hML_lt1
  dsimp only at hmain ⊢
  rw [← hMZ_eq, hMZ_rank] at hmain
  simpa [PrimeTwoErrorDecomp.modularLeakage, hML_frob] using hmain

/-- **Simultaneous Two-Error Matrix Bound on `Fin 2` (`0 < d`, `0 < q`, `‖L‖_F < 1`):**
Unconditionally connects integer Smith-Normal-Form unimodular elimination, `2^q` wraparound
noise `G`, and continuous Frobenius residual error `L`:
`(1 - β) * d - r ≤ (d / (b + q)) * log₂(1 + ‖L‖_F / √d)`. -/
theorem two_error_matrix_rank_lower_bound
    {d b q : ℕ} (hd : 0 < d)
    (dec : TwoErrorDecomp (PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d) b q)
    (hL : tensorNorm dec.L < 1) :
    let r : ℝ := ((PlacedTensor.flattenCut dec.Z ({0} : Finset (Fin 2))).rank : ℝ)
    let β : ℝ := dec.modularLeakage
    (1 - β) * (d : ℝ) - r ≤
      ((d : ℝ) / ((b : ℝ) + (q : ℝ))) *
        Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (d : ℝ)) := by
  let pdec : PrimeTwoErrorDecomp (PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d) 2 b q :=
    ⟨Nat.prime_two, dec.hq_pos, dec.Z_int, dec.G_int⟩
  have hZ : pdec.Z = dec.Z := by ext idx; simp [pdec, PrimeTwoErrorDecomp.Z, TwoErrorDecomp.Z]
  have hG : pdec.G = dec.G := by ext idx; simp [pdec, PrimeTwoErrorDecomp.G, TwoErrorDecomp.G]
  have hL_eq : pdec.L = dec.L := by
    ext idx; simp [PrimeTwoErrorDecomp.L, TwoErrorDecomp.L, hZ, hG]
  have hres := prime_two_error_matrix_rank_lower_bound hd pdec (by simpa [hL_eq] using hL)
  dsimp only at hres ⊢
  rw [hZ, hL_eq] at hres
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hlog2, mul_one] at hres
  exact hres

/-!
## 4. Necessity of `b`-Quantization: Unquantized Continuous Rank Collapse
-/

/-- **Tightness of `b`-Quantization (Matrix Form):**
Without bounded `p`-adic precision (`Z ∈ p^{-b} ℤ`), `p^q`-modular perturbation plus arbitrarily small
norm error `‖L‖_F < ε` collapses `I₂` to rank `1 < 2` (`rank = 1` over `ℂ`). -/
theorem unquantized_continuous_rank_collapse
    {p q : ℕ} (hp : Nat.Prime p) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G_int : Matrix (Fin 2) (Fin 2) ℤ)
      (Z_unquant L : Matrix (Fin 2) (Fin 2) ℂ),
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Z_unquant + ((p : ℂ) ^ (q : ℕ)) • (G_int.map (Int.castRingHom ℂ)) + L ∧
      Z_unquant.rank = 1 ∧
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖L i j‖ ^ 2) < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    have h1 : 0 < 1 / ε := div_pos zero_lt_one hε
    linarith
  have hM_R : (1 / ε) < (M : ℝ) := hM
  have hM_R_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hp_ge2 : (2 : ℕ) ≤ p ^ q := by
    have h1 : 2 ≤ p := hp.two_le
    calc 2 ≤ p := h1
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ q := Nat.pow_le_pow_right hp.pos hq
  have hpq_ge2_R : (2 : ℝ) ≤ (p : ℝ) ^ q := by exact_mod_cast hp_ge2
  let t : ℂ := (p : ℂ) ^ q * (M : ℂ)
  have ht_ne : t ≠ 0 := by
    dsimp [t]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    exact mul_ne_zero (pow_ne_zero q hp_ne) hM_ne
  let G_int : Matrix (Fin 2) (Fin 2) ℤ := !![0, -(M : ℤ); 0, 0]
  let Z_unquant : Matrix (Fin 2) (Fin 2) ℂ := !![1, t; t⁻¹, 1]
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; -t⁻¹, 0]
  refine ⟨G_int, Z_unquant, L, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G_int, Z_unquant, L, t]
  · let P : Matrix (Fin 2) (Fin 1) ℂ := !![1; t⁻¹]
    let Q : Matrix (Fin 1) (Fin 2) ℂ := !![1, t]
    have hZ_eq : Z_unquant = P * Q := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Z_unquant, P, Q, Matrix.mul_apply, ht_ne]
    have hle1 : Z_unquant.rank ≤ 1 := by
      rw [hZ_eq]
      exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_width P)
    have hge1 : 1 ≤ Z_unquant.rank := by
      let u0 : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
      let v0 : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
      have hid : u0 * Z_unquant * v0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j
        fin_cases i; fin_cases j
        simp [u0, v0, Z_unquant, Matrix.mul_apply]
      have hr : (1 : Matrix (Fin 1) (Fin 1) ℂ).rank ≤ Z_unquant.rank := by
        rw [← hid]
        exact (Matrix.rank_mul_le_left _ v0).trans (Matrix.rank_mul_le_right u0 _)
      simpa using hr
    omega
  · have hsum : (∑ i : Fin 2, ∑ j : Fin 2, ‖L i j‖ ^ 2) = ‖t⁻¹‖ ^ 2 := by
      simp [L, Fin.sum_univ_two]
    rw [hsum, Real.sqrt_sq (norm_nonneg _), norm_inv]
    have ht_norm : ‖t‖ = (p : ℝ) ^ q * (M : ℝ) := by
      dsimp [t]
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have ht_gt : 1 / ε < (p : ℝ) ^ q * (M : ℝ) := by nlinarith
    rw [one_div] at ht_gt
    rw [ht_norm, inv_lt_comm₀ (by positivity) hε]
    exact ht_gt

/-- **Tightness of `b`-Quantization (`PlacedTensor ℂ (Fin 2)` Form):**
Directly contrasts with `prime_two_error_matrix_rank_lower_bound`: dropping bounded precision
allows a rank-1 `Z` approximating `D_{Fin 2}(2)` up to `p^q G_int` and arbitrarily small `‖L‖_F < ε`. -/
theorem unquantized_placedTensor_rank_collapse
    {p q : ℕ} (hp : Nat.Prime p) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    let n_si : BondProfile (Fin 2) := fun x => if x ∈ (Finset.univ : Finset (Fin 2)) then 2 else 1
    ∃ (G_int : PlacedTensor ℤ (Fin 2) n_si)
      (Z_unquant L : PlacedTensor ℂ (Fin 2) n_si),
      PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ 2 =
        (fun idx => Z_unquant idx + (p : ℂ) ^ (q : ℕ) * (G_int idx : ℂ) + L idx) ∧
      (PlacedTensor.flattenCut Z_unquant ({0} : Finset (Fin 2))).rank = 1 ∧
      tensorNorm L < ε := by
  intro n_si
  have hn_si : ∀ x : Fin 2, n_si x = 2 := fun x => by simp [n_si]
  obtain ⟨Gm, Zm, Lm, hdec, hrank, hnorm⟩ := unquantized_continuous_rank_collapse hp hq hε
  let G_int : PlacedTensor ℤ (Fin 2) n_si := fun idx =>
    Gm (Fin.cast (hn_si 0) (idx 0)) (Fin.cast (hn_si 1) (idx 1))
  let Z_unquant : PlacedTensor ℂ (Fin 2) n_si := fun idx =>
    Zm (Fin.cast (hn_si 0) (idx 0)) (Fin.cast (hn_si 1) (idx 1))
  let L : PlacedTensor ℂ (Fin 2) n_si := fun idx =>
    Lm (Fin.cast (hn_si 0) (idx 0)) (Fin.cast (hn_si 1) (idx 1))
  let idxOf : Fin 2 → Fin 2 → ((x : Fin 2) → Fin (n_si x)) := fun i j x =>
    Fin.cast (hn_si x).symm (if x = 0 then i else j)
  let rEq : ((x : {x : Fin 2 // x ∈ ({0} : Finset (Fin 2))}) → Fin (n_si x.1)) ≃ Fin 2 :=
    { toFun := fun f => Fin.cast (hn_si 0) (f ⟨0, by simp⟩)
      invFun := fun i x => Fin.cast (hn_si x.1).symm i
      left_inv := fun f => by
        ext ⟨xv, hxv⟩
        have hx0 : xv = 0 := by simpa using hxv
        subst hx0
        simp
      right_inv := fun i => by simp }
  let cEq : ((x : {x : Fin 2 // x ∉ ({0} : Finset (Fin 2))}) → Fin (n_si x.1)) ≃ Fin 2 :=
    { toFun := fun f => Fin.cast (hn_si 1) (f ⟨1, by simp⟩)
      invFun := fun j x => Fin.cast (hn_si x.1).symm j
      left_inv := fun f => by
        ext ⟨xv, hxv⟩
        have hx1 : xv = 1 := by
          have : xv ≠ 0 := by simpa using hxv
          omega
        subst hx1
        simp
      right_inv := fun j => by simp }
  have idxOf_bij : ∀ i j : Fin 2, idxOf i j = fun x =>
      if h : x ∈ ({0} : Finset (Fin 2)) then rEq.symm i ⟨x, h⟩ else cEq.symm j ⟨x, h⟩ := by
    intro i j
    ext x
    by_cases hx : x = 0
    · subst hx; simp [idxOf, rEq]
    · have hx1 : x = 1 := by omega
      subst hx1; simp [idxOf, cEq]
  refine ⟨G_int, Z_unquant, L, ?_, ?_, ?_⟩
  · ext idx
    have hpt := congrFun (congrFun hdec (Fin.cast (hn_si 0) (idx 0))) (Fin.cast (hn_si 1) (idx 1))
    have hsh : PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ 2 idx =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (Fin.cast (hn_si 0) (idx 0)) (Fin.cast (hn_si 1) (idx 1)) := by
      simp only [PlacedTensor.sharedIndex, Matrix.one_apply]
      by_cases h01 : Fin.cast (hn_si 0) (idx 0) = Fin.cast (hn_si 1) (idx 1)
      · rw [ite_eq_left h01]
        rw [Finset.sum_eq_single (Fin.cast (hn_si 0) (idx 0))]
        · have hall : ∀ x : Fin 2, x ∈ Finset.univ →
              (idx x).val = (Fin.cast (hn_si 0) (idx 0)).val := by
            intro x _
            fin_cases x
            · rfl
            · exact congrArg Fin.val h01.symm
          rw [ite_eq_left hall]
        · intro k _ hk
          rw [ite_eq_right]
          intro hall
          exact hk (Fin.ext (hall 0 (Finset.mem_univ 0)).symm)
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right (fun h => h01 h)]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right]
        intro hall
        have h0 := hall 0 (Finset.mem_univ 0)
        have h1 := hall 1 (Finset.mem_univ 1)
        exact h01 (Fin.ext (h0.trans h1.symm))
    rw [hsh, hpt]
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, G_int, Z_unquant, L]
  · have hmat : Matrix.reindex rEq cEq (PlacedTensor.flattenCut Z_unquant ({0} : Finset (Fin 2))) = Zm := by
      ext i j
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, PlacedTensor.flattenCut, Z_unquant, rEq, cEq]
    rw [← Matrix.rank_reindex rEq cEq (PlacedTensor.flattenCut Z_unquant ({0} : Finset (Fin 2))), hmat]
    exact hrank
  · let eIdx : Fin 2 × Fin 2 ≃ ((x : Fin 2) → Fin (n_si x)) :=
      { toFun := fun p => idxOf p.1 p.2
        invFun := fun f => (Fin.cast (hn_si 0) (f 0), Fin.cast (hn_si 1) (f 1))
        left_inv := fun p => by ext <;> simp [idxOf]
        right_inv := fun f => by ext x; fin_cases x <;> simp [idxOf] }
    have hnorm_eq : tensorNorm L = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖Lm i j‖ ^ 2) := by
      unfold tensorNorm tensorNormSq
      congr 1
      rw [← Equiv.sum_comp eIdx (fun idx => ‖L idx‖ ^ 2), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [L, eIdx, idxOf]
    rw [hnorm_eq]
    exact hnorm

/-!
## 5. Resolved 2-Site `spectralSup` Simultaneous Two-Error Bound
-/

/-- For any placed tensor `T` on `TwoPoint`, the set of achievable `softRank sys refl T` values
is unconditionally bounded above in `ℝ`. -/
theorem twoPoint_spectralSup_bddAbove (n : BondProfile TwoPoint) (T : PlacedTensor ℂ TwoPoint n) :
    BddAbove {v : ℝ | ∃ sys : CroftonSpectralSystem TwoPoint,
      v = softRank sys (Function.Embedding.refl TwoPoint) T} := by
  by_cases hn1 : n 1 = 0
  · refine ⟨0, ?_⟩
    rintro v ⟨sys, rfl⟩
    have hT0 : T = 0 := by
      ext idx
      exact absurd (idx 1).isLt (by omega)
    rw [hT0]
    unfold softRank
    rw [sys.phi_zero, Real.logb_zero, mul_zero]
  · have hn1_pos : 0 < n 1 := Nat.pos_of_ne_zero hn1
    refine ⟨Real.logb 2 (n 1 : ℝ), ?_⟩
    rintro v ⟨sys, rfl⟩
    have hΔpos : 0 < croftonWidth (Finset.univ.map (Function.Embedding.refl TwoPoint)) := by
      have huniv : Finset.univ.map (Function.Embedding.refl TwoPoint) = Finset.univ := by
        ext x; simp
      rw [huniv, twoPoint_croftonWidth_eq]
      simp
    have fin2_eq_one : ∀ {s : TwoPoint}, s ≠ 0 → s = 1 := fun {s} h => by
      rcases s with ⟨v, hv⟩
      have hv1 : v = 1 := by
        have hv0 : v ≠ 0 := fun h0 => h (Fin.ext h0)
        omega
      exact Fin.ext hv1
    let f' : ∀ x : TwoPoint,
        Matrix (Fin (n x)) (Fin (if x ∈ (Finset.univ : Finset TwoPoint) then n 1 else 1)) ℂ :=
      fun x i j =>
        if hx : x = 0 then
          let j' : Fin (n 1) := Fin.cast (ite_eq_left (Finset.mem_univ x)) j
          T (fun s => if hs : s = 0 then hs ▸ (hx ▸ i) else (fin2_eq_one hs) ▸ j')
        else
          if i.val = j.val then 1 else 0
    have hres : PlacedTensor.restrict f'
        (PlacedTensor.sharedIndex (R := ℂ) (S := TwoPoint) Finset.univ (n 1)) = T := by
      ext idx
      simp only [PlacedTensor.restrict, PlacedTensor.sharedIndex]
      let t₀ : Fin (n 1) := idx 1
      let k₀ : (x : TwoPoint) → Fin (if x ∈ (Finset.univ : Finset TwoPoint) then n 1 else 1) :=
        fun _ => Fin.cast (ite_eq_left (Finset.mem_univ _)).symm t₀
      rw [Finset.sum_eq_single k₀]
      · have hprod_f : (∏ x : TwoPoint, f' x (idx x) (k₀ x)) = T idx := by
          rw [Fin.prod_univ_two]
          have h1 : f' 1 (idx 1) (k₀ 1) = 1 := by
            dsimp [f', k₀]
            simp [t₀]
          have h0 : f' 0 (idx 0) (k₀ 0) = T idx := by
            dsimp [f', k₀]
            congr 1
            ext s
            by_cases hs : s = 0
            · subst hs; rfl
            · have hs1 : s = 1 := fin2_eq_one hs
              subst hs1; rfl
          rw [h0, h1, mul_one]
        rw [hprod_f]
        trans T idx * 1
        · congr 1
          rw [Finset.sum_eq_single t₀]
          · exact ite_eq_left (fun _ _ => rfl)
          · intro t _ ht
            exact ite_eq_right fun hall => ht (Fin.ext (hall 0 (Finset.mem_univ 0)).symm)
          · intro hm; exact absurd (Finset.mem_univ t₀) hm
        · exact mul_one _
      · intro k _ hk
        by_cases hall_k : ∃ t : Fin (n 1), ∀ x : TwoPoint, (k x).val = t.val
        · rcases hall_k with ⟨t, ht⟩
          have hf1 : f' 1 (idx 1) (k 1) = 0 := by
            dsimp [f']
            rw [ite_eq_right]
            intro heqv
            apply hk
            ext x
            rw [ht x]
            change t.val = t₀.val
            rw [← ht 1, heqv]
          have hprod0 : (∏ x : TwoPoint, f' x (idx x) (k x)) = 0 := by
            rw [Fin.prod_univ_two, hf1, mul_zero]
          rw [hprod0, zero_mul]
        · trans (∏ x : TwoPoint, f' x (idx x) (k x)) * 0
          · congr 1
            refine Finset.sum_eq_zero fun t _ => ?_
            exact ite_eq_right fun hall => hall_k ⟨t, fun x => hall x (Finset.mem_univ x)⟩
          · exact mul_zero _
      · intro hm; exact absurd (Finset.mem_univ k₀) hm
    have hle := sys.mono_restrict (Function.Embedding.refl TwoPoint) f'
      (PlacedTensor.sharedIndex (R := ℂ) (S := TwoPoint) Finset.univ (n 1))
    rw [hres, sys.calib_shared (Function.Embedding.refl TwoPoint) Finset.univ (n 1) hn1_pos hΔpos] at hle
    have huniv : Finset.univ.map (Function.Embedding.refl TwoPoint) = Finset.univ := by
      ext x; simp
    have hw : croftonWidth (Finset.univ.map (Function.Embedding.refl TwoPoint)) = 1 := by
      rw [huniv, twoPoint_croftonWidth_eq]; simp
    rw [hw, div_one, Real.rpow_one] at hle
    by_cases hT0 : T = 0
    · subst hT0
      unfold softRank
      rw [sys.phi_zero, Real.logb_zero, mul_zero]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1_pos)
    · have hphi1 := phi_ge_one_of_ne_zero sys (Function.Embedding.refl TwoPoint) T hΔpos hT0
      unfold softRank
      rw [hw, one_mul]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hle

/-- **Resolved 2-Site `spectralSup` Simultaneous Two-Error Bound (`0 sorry`):**
On `TwoPoint`, `spectralSup (Embedding.refl TwoPoint) dec.Z` satisfies the simultaneous
archimedean (`‖L‖_F < 1`) and modular (`2^q ℤ`) lower bound unconditionally. -/
theorem twoPoint_two_error_spectralSup_bound
    {d b q : ℕ} (hd : 0 < d)
    (dec : TwoErrorDecomp (PlacedTensor.sharedIndex (R := ℂ) (S := TwoPoint) Finset.univ d) b q)
    (hL : tensorNorm dec.L < 1)
    (η : ℝ) (hη_pos : 0 < η)
    (hη_le : η ≤ (1 - dec.modularLeakage) -
      Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (d : ℝ)) / ((b : ℝ) + (q : ℝ))) :
    Real.logb 2 (d : ℝ) - Real.logb 2 (1 / η) ≤
      spectralSup (Function.Embedding.refl TwoPoint) dec.Z := by
  have hmat := two_error_matrix_rank_lower_bound hd dec hL
  dsimp only at hmat
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hbq_pos : (0 : ℝ) < (b : ℝ) + (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr dec.hq_pos
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hη_mul : η * (d : ℝ) ≤ ((PlacedTensor.flattenCut dec.Z ({0} : Finset TwoPoint)).rank : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hη_le hd_pos.le
    have hdiv_eq : ((1 - dec.modularLeakage) -
        Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (d : ℝ)) / ((b : ℝ) + (q : ℝ))) * (d : ℝ) =
        (1 - dec.modularLeakage) * (d : ℝ) -
        ((d : ℝ) / ((b : ℝ) + (q : ℝ))) * Real.logb 2 (1 + tensorNorm dec.L / Real.sqrt (d : ℝ)) := by
      ring
    linarith
  have hrank_pos : (0 : ℝ) < ((PlacedTensor.flattenCut dec.Z ({0} : Finset TwoPoint)).rank : ℝ) :=
    lt_of_lt_of_le (mul_pos hη_pos hd_pos) hη_mul
  have hlog : Real.logb 2 (d : ℝ) - Real.logb 2 (1 / η) ≤
      Real.logb 2 ((PlacedTensor.flattenCut dec.Z ({0} : Finset TwoPoint)).rank : ℝ) := by
    have h1 : Real.logb 2 (η * (d : ℝ)) ≤
        Real.logb 2 ((PlacedTensor.flattenCut dec.Z ({0} : Finset TwoPoint)).rank : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (mul_pos hη_pos hd_pos) hη_mul
    have heq : Real.logb 2 (η * (d : ℝ)) = Real.logb 2 (d : ℝ) - Real.logb 2 (1 / η) := by
      rw [Real.logb_mul hη_pos.ne' hd_pos.ne', one_div, Real.logb_inv]
      ring
    linarith
  have hsoft : softRank twoPointSpectralSystem (Function.Embedding.refl TwoPoint) dec.Z =
      Real.logb 2 ((PlacedTensor.flattenCut dec.Z ({0} : Finset TwoPoint)).rank : ℝ) := by
    unfold softRank
    have huniv : Finset.univ.map (Function.Embedding.refl TwoPoint) = Finset.univ := by
      ext x; simp
    have hw : croftonWidth (Finset.univ.map (Function.Embedding.refl TwoPoint)) = 1 := by
      rw [huniv, twoPoint_croftonWidth_eq]; simp
    rw [hw, one_mul, twoPointSpectralSystem_phi_refl]
  have hsup : softRank twoPointSpectralSystem (Function.Embedding.refl TwoPoint) dec.Z ≤
      spectralSup (Function.Embedding.refl TwoPoint) dec.Z := by
    unfold spectralSup
    exact le_csSup (twoPoint_spectralSup_bddAbove _ dec.Z) ⟨twoPointSpectralSystem, rfl⟩
  linarith

/-- Exact mod-2 specialization (`b = 0`, `L = 0`) of `twoPoint_two_error_spectralSup_bound`. -/
theorem twoPoint_mod2_spectralSup_bound
    {d q : ℕ} (hd : 0 < d)
    (dec : TwoErrorDecomp (PlacedTensor.sharedIndex (R := ℂ) (S := TwoPoint) Finset.univ d) 0 q)
    (hL0 : dec.L = 0) :
    Real.logb 2 (d : ℝ) ≤ spectralSup (Function.Embedding.refl TwoPoint) dec.Z := by
  have hnorm0 : tensorNorm dec.L = 0 := by
    rw [hL0]
    unfold tensorNorm tensorNormSq
    simp
  have hbound := twoPoint_two_error_spectralSup_bound hd dec
    (by rw [hnorm0]; norm_num) 1 zero_lt_one (by
      simp [TwoErrorDecomp.modularLeakage, hnorm0])
  simpa using hbound

end ATG.Tier3
