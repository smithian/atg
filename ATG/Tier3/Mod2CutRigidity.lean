module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import ATG.Tier2.CroftonPlacedTensors
public import ATG.Tier3.BoxBoundaryContraction
public import ATG.Tier3.TwoErrorMatrix

/-!
# Mod-2 Congruence & Cut-Rank Rigidity (Non-Asymptotic Part C of Theorem 8.1)

This file closes the non-asymptotic Part C gap in `ATG/Tier3/BoxBoundaryContraction.lean`
and extends it to arbitrary `k`-site `SharedIndexDiagram`s:
1. `mod2_det_ne_zero`: any integer matrix congruent to `I` mod `2` has nonzero determinant.
2. `mod2_complex_rank_eq`: its complexification `A.map (Int.castRingHom ℂ)` has full rank `d`.
3. `mod2_two_site_spectral_rigidity`: on any `CroftonSpace X`, for any two-site placed
   shared-index tensor `D_{Fin 2}(d)` (`b = 0`, `L = 0`, `q ≥ 1`), the dyadic approximation
   `Z = Z_int` has exact Crofton potential `φ(Z) = d` and exact soft rank `H(Z) = w(D_{Fin 2}(d))`
   — regardless of how large `‖G‖_F = 2^q ‖G_int‖_F` may be.
4. `mod2_sharedIndexDiagram_cut_rank_ge`: for an arbitrary `k`-site `SharedIndexDiagram S` and
   any bipartite cut `A ⊆ S`, `cutDim diag A ≤ (PlacedTensor.flattenCut dec.Z A).rank` whenever
   `b = 0`, `L = 0`, `q ≥ 1`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open ATG.Tier2

namespace ATG.Tier3

/-!
## 1. Determinant & Complex Rank Rigidity Modulo 2
-/

/-- **Mod-2 Nonsingularity:** Any `d × d` integer matrix `A` satisfying `A ≡ I (mod 2)`
has determinant `A.det ≠ 0` (since `A.det ≡ 1 (mod 2)` in `ZMod 2`). -/
theorem mod2_det_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hmod : ∀ i j : Fin d, (A i j : ZMod 2) = if i = j then 1 else 0) :
    A.det ≠ 0 := by
  intro hdet0
  have hmap : A.map (Int.castRingHom (ZMod 2)) = (1 : Matrix (Fin d) (Fin d) (ZMod 2)) := by
    ext i j
    simpa [Matrix.one_apply] using hmod i j
  have h1 : (1 : ZMod 2) = 0 := by
    calc
      (1 : ZMod 2) = (1 : Matrix (Fin d) (Fin d) (ZMod 2)).det := Matrix.det_one.symm
      _ = (A.map (Int.castRingHom (ZMod 2))).det := by rw [hmap]
      _ = Int.castRingHom (ZMod 2) A.det := (Int.castRingHom (ZMod 2)).map_det A |>.symm
      _ = 0 := by rw [hdet0, map_zero]
  exact one_ne_zero h1

/-- Complexifying an integer matrix congruent to `I (mod 2)` preserves full rank `d`. -/
theorem mod2_complex_rank_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hmod : ∀ i j : Fin d, (A i j : ZMod 2) = if i = j then 1 else 0) :
    (A.map (Int.castRingHom ℂ)).rank = d := by
  let AC : Matrix (Fin d) (Fin d) ℂ := A.map (Int.castRingHom ℂ)
  have hdetC : AC.det ≠ 0 := by
    have hdetZ : A.det ≠ 0 := mod2_det_ne_zero A hmod
    have heq : AC.det = (A.det : ℂ) := ((Int.castRingHom ℂ).map_det A).symm
    rw [heq]
    exact Int.cast_ne_zero.mpr hdetZ
  have hinv : AC⁻¹ * AC = 1 := Matrix.nonsing_inv_mul AC (isUnit_iff_ne_zero.mpr hdetC)
  have hge : d ≤ AC.rank := by
    calc
      d = (1 : Matrix (Fin d) (Fin d) ℂ).rank := by simp [Matrix.rank_one]
      _ = (AC⁻¹ * AC).rank := by rw [hinv]
      _ ≤ AC.rank := Matrix.rank_mul_le_right AC⁻¹ AC
  exact le_antisymm (Matrix.rank_le_width AC) hge

/-!
## 2. Non-Asymptotic Part C of Theorem 8.1 (`k = 2` Spectral Rigidity)
-/

private def pairIdx {d : ℕ} (i j : Fin d) :
    (x : Fin 2) → Fin (if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1)
  | ⟨0, _⟩ => ⟨i.val, by simp⟩
  | ⟨1, _⟩ => ⟨j.val, by simp⟩

private lemma pairIdx_zero {d : ℕ} (i j : Fin d) : (pairIdx i j 0).val = i.val := rfl
private lemma pairIdx_one {d : ℕ} (i j : Fin d) : (pairIdx i j 1).val = j.val := rfl

private lemma sharedIndex_fin2_eval {R : Type*} [CommSemiring R] {d : ℕ} (i j : Fin d) :
    PlacedTensor.sharedIndex (R := R) (S := Fin 2) Finset.univ d (pairIdx i j) =
      if i = j then 1 else 0 := by
  unfold PlacedTensor.sharedIndex
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · have hcond : ∀ x : Fin 2, x ∈ (Finset.univ : Finset (Fin 2)) → (pairIdx i i x).val = i.val := by
        intro x _
        fin_cases x <;> rfl
      rw [ite_eq_left hcond]
    · intro k _ hk
      have hnot : ¬ (∀ x : Fin 2, x ∈ (Finset.univ : Finset (Fin 2)) → (pairIdx i i x).val = k.val) := by
        intro h
        exact hk (Fin.ext (h 0 (Finset.mem_univ _)).symm)
      rw [ite_eq_right hnot]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : ¬ (∀ x : Fin 2, x ∈ (Finset.univ : Finset (Fin 2)) → (pairIdx i j x).val = k.val) := by
      intro h
      apply hij
      exact Fin.ext ((h 0 (Finset.mem_univ _)).trans (h 1 (Finset.mem_univ _)).symm)
    rw [ite_eq_right hnot]

private lemma fin2_idx_eq_pairIdx {d : ℕ}
    (idx : (x : Fin 2) → Fin (if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1)) :
    idx = pairIdx ⟨(idx 0).val, by simpa using (idx 0).isLt⟩
                  ⟨(idx 1).val, by simpa using (idx 1).isLt⟩ := by
  ext x
  fin_cases x <;> rfl

/-- **Non-Asymptotic Two-Site Spectral Rigidity (Theorem 8.1 Part C for `k = 2`):**
On any `CroftonSpace X`, for any placed 2-site maximally entangled state `D_{Fin 2}(d)` (`d > 0`),
every decomposition `D_{Fin 2}(d) = Z + G + 0` with `b = 0` (`Z ∈ ℤ`) and `G ∈ 2^q ℤ` (`q ≥ 1`)
forces exact spectral rigidity `φ(Z) = d` and exact soft-rank rigidity `H(Z) = w(D_{Fin 2}(d))`,
with zero dependence on `‖G‖_F`. -/
theorem mod2_two_site_spectral_rigidity {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X) (emb : Fin 2 ↪ X) (d q : ℕ) (hd : 0 < d)
    (hΔ : 0 < croftonWidth (Finset.univ.map emb))
    (dec : TwoErrorDecomp (PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d) 0 q)
    (hL : dec.L = 0) :
    sys.phi emb _ dec.Z = (d : ℝ) ∧
    softRank sys emb dec.Z = PlacedTensor.hullCost emb Finset.univ d := by
  let Z_mat : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => dec.Z_int (pairIdx i j)
  let Y_int : PlacedTensor ℤ (Fin 2) (fun x => if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1) :=
    PlacedTensor.sharedIndex Finset.univ d
  have hZ_eq_int : ∀ idx, dec.Z_int idx = Y_int idx - (2 : ℤ) ^ q * dec.G_int idx := by
    intro idx
    have hLidx := congrFun hL idx
    simp only [TwoErrorDecomp.L, TwoErrorDecomp.Z, TwoErrorDecomp.G, Pi.zero_apply,
      CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul] at hLidx
    have hY_cast : PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d idx =
        (Y_int idx : ℂ) := by
      simp [Y_int, PlacedTensor.sharedIndex]
    rw [hY_cast] at hLidx
    have hC : (dec.Z_int idx : ℂ) = ((Y_int idx - (2 : ℤ) ^ q * dec.G_int idx : ℤ) : ℂ) := by
      push_cast
      linear_combination -hLidx
    exact Int.cast_injective hC
  have hmod : ∀ i j : Fin d, (Z_mat i j : ZMod 2) = if i = j then 1 else 0 := by
    intro i j
    have h1 := congrArg (Int.castRingHom (ZMod 2)) (hZ_eq_int (pairIdx i j))
    have h2 : (((2 : ℤ) ^ q : ℤ) : ZMod 2) = 0 := by
      push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_pow dec.hq_pos.ne']
    have hY : (Y_int (pairIdx i j) : ZMod 2) = if i = j then 1 else 0 := by
      dsimp [Y_int]
      rw [sharedIndex_fin2_eval]
      split_ifs <;> simp
    simpa [Z_mat, h2, hY] using h1
  let Z_matC : Matrix (Fin d) (Fin d) ℂ := Z_mat.map (Int.castRingHom ℂ)
  have hdetC : Z_matC.det ≠ 0 := by
    have heq : Z_matC.det = (Z_mat.det : ℂ) := ((Int.castRingHom ℂ).map_det Z_mat).symm
    rw [heq]
    exact Int.cast_ne_zero.mpr (mod2_det_ne_zero Z_mat hmod)
  have hinv_left : Z_matC⁻¹ * Z_matC = 1 :=
    Matrix.nonsing_inv_mul Z_matC (isUnit_iff_ne_zero.mpr hdetC)
  let fZ : ∀ x : Fin 2, Matrix (Fin (if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1))
      (Fin (if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1)) ℂ := fun x => Matrix.of fun i j =>
    if x = 0 then Z_matC ⟨i.1, by simpa using i.isLt⟩ ⟨j.1, by simpa using j.isLt⟩
    else if i = j then 1 else 0
  let fInv : ∀ x : Fin 2, Matrix (Fin (if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1))
      (Fin (if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1)) ℂ := fun x => Matrix.of fun i j =>
    if x = 0 then Z_matC⁻¹ ⟨i.1, by simpa using i.isLt⟩ ⟨j.1, by simpa using j.isLt⟩
    else if i = j then 1 else 0
  let e_pair : (Fin d × Fin d) ≃
      ((x : Fin 2) → Fin (if x ∈ (Finset.univ : Finset (Fin 2)) then d else 1)) :=
    { toFun := fun p => pairIdx p.1 p.2
      invFun := fun idx =>
        (⟨(idx 0).val, by simpa using (idx 0).isLt⟩,
         ⟨(idx 1).val, by simpa using (idx 1).isLt⟩)
      left_inv := fun ⟨p₁, p₂⟩ => by ext <;> rfl
      right_inv := fun idx => (fin2_idx_eq_pairIdx idx).symm }
  have hZ_restrict : PlacedTensor.restrict fZ (PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d) = dec.Z := by
    ext idx
    rw [fin2_idx_eq_pairIdx idx]
    let a : Fin d := ⟨(idx 0).val, by simpa using (idx 0).isLt⟩
    let b : Fin d := ⟨(idx 1).val, by simpa using (idx 1).isLt⟩
    change PlacedTensor.restrict fZ (PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d) (pairIdx a b) =
      dec.Z (pairIdx a b)
    simp only [PlacedTensor.restrict, Fin.prod_univ_two]
    rw [← Fintype.sum_equiv e_pair
      (fun p => (fZ 0 (pairIdx a b 0) (pairIdx p.1 p.2 0) * fZ 1 (pairIdx a b 1) (pairIdx p.1 p.2 1)) *
        PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d (pairIdx p.1 p.2))
      _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ r s : Fin d,
        (fZ 0 (pairIdx a b 0) (pairIdx r s 0) * fZ 1 (pairIdx a b 1) (pairIdx r s 1)) *
          PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d (pairIdx r s) =
        (Z_matC a r * (if b = s then (1 : ℂ) else 0)) * (if r = s then (1 : ℂ) else 0) := by
      intro r s
      rw [sharedIndex_fin2_eval]
      have hf0 : fZ 0 (pairIdx a b 0) (pairIdx r s 0) = Z_matC a r := by
        simp [fZ, Matrix.of_apply, pairIdx_zero]
      have hf1 : fZ 1 (pairIdx a b 1) (pairIdx r s 1) = if b = s then (1 : ℂ) else 0 := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hiff : pairIdx a b 1 = pairIdx r s 1 ↔ b = s := by
          constructor
          · intro h; exact Fin.ext (congrArg Fin.val h)
          · intro h; subst h; rfl
        simp only [fZ, Matrix.of_apply, h10, ↓reduceIte]
        exact if_congr hiff rfl rfl
      rw [hf0, hf1]
    have hsum_congr :
        (∑ x : Fin d, ∑ y : Fin d,
          (fZ 0 (pairIdx a b 0) (pairIdx x y 0) * fZ 1 (pairIdx a b 1) (pairIdx x y 1)) *
            PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d (pairIdx x y)) =
        ∑ r : Fin d, ∑ s : Fin d, (Z_matC a r * (if b = s then (1 : ℂ) else 0)) * (if r = s then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hterm r s
    rw [hsum_congr]
    have hrow : ∀ r : Fin d,
        (∑ s : Fin d, (Z_matC a r * (if b = s then (1 : ℂ) else 0)) * (if r = s then (1 : ℂ) else 0)) =
          if r = b then Z_matC a b else 0 := by
      intro r
      rw [Finset.sum_eq_single b]
      · by_cases hrb : r = b
        · subst hrb; simp
        · simp [hrb]
      · intro s _ hsb
        simp [hsb.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [hrow]
    rw [Finset.sum_eq_single b]
    · simp [TwoErrorDecomp.Z, Z_matC, Z_mat, Matrix.map_apply, Matrix.of_apply]
    · intro r _ hrb; simp [hrb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hY_restrict : PlacedTensor.restrict fInv dec.Z =
      PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d := by
    ext idx
    rw [fin2_idx_eq_pairIdx idx]
    let a : Fin d := ⟨(idx 0).val, by simpa using (idx 0).isLt⟩
    let b : Fin d := ⟨(idx 1).val, by simpa using (idx 1).isLt⟩
    change PlacedTensor.restrict fInv dec.Z (pairIdx a b) =
      PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ d (pairIdx a b)
    simp only [PlacedTensor.restrict, Fin.prod_univ_two]
    rw [← Fintype.sum_equiv e_pair
      (fun p => (fInv 0 (pairIdx a b 0) (pairIdx p.1 p.2 0) * fInv 1 (pairIdx a b 1) (pairIdx p.1 p.2 1)) *
        dec.Z (pairIdx p.1 p.2))
      _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ r s : Fin d,
        (fInv 0 (pairIdx a b 0) (pairIdx r s 0) * fInv 1 (pairIdx a b 1) (pairIdx r s 1)) *
          dec.Z (pairIdx r s) =
        (Z_matC⁻¹ a r * (if b = s then (1 : ℂ) else 0)) * Z_matC r s := by
      intro r s
      have hf0 : fInv 0 (pairIdx a b 0) (pairIdx r s 0) = Z_matC⁻¹ a r := by
        simp [fInv, Matrix.of_apply, pairIdx_zero]
      have hf1 : fInv 1 (pairIdx a b 1) (pairIdx r s 1) = if b = s then (1 : ℂ) else 0 := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hiff : pairIdx a b 1 = pairIdx r s 1 ↔ b = s := by
          constructor
          · intro h; exact Fin.ext (congrArg Fin.val h)
          · intro h; subst h; rfl
        simp only [fInv, Matrix.of_apply, h10, ↓reduceIte]
        exact if_congr hiff rfl rfl
      have hz : dec.Z (pairIdx r s) = Z_matC r s := by
        simp [TwoErrorDecomp.Z, Z_matC, Z_mat, Matrix.map_apply, Matrix.of_apply]
      rw [hf0, hf1, hz]
    have hsum_congr :
        (∑ x : Fin d, ∑ y : Fin d,
          (fInv 0 (pairIdx a b 0) (pairIdx x y 0) * fInv 1 (pairIdx a b 1) (pairIdx x y 1)) *
            dec.Z (pairIdx x y)) =
        ∑ r : Fin d, ∑ s : Fin d, (Z_matC⁻¹ a r * (if b = s then (1 : ℂ) else 0)) * Z_matC r s :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hterm r s
    rw [hsum_congr]
    have hrow : ∀ r : Fin d,
        (∑ s : Fin d, (Z_matC⁻¹ a r * (if b = s then (1 : ℂ) else 0)) * Z_matC r s) =
          Z_matC⁻¹ a r * Z_matC r b := by
      intro r
      rw [Finset.sum_eq_single b]
      · simp
      · intro s _ hsb; simp [hsb.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [hrow]
    have hmul := congrFun (congrFun hinv_left a) b
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul, sharedIndex_fin2_eval]
  have hphi_le : sys.phi emb _ dec.Z ≤ sys.phi emb _ (PlacedTensor.sharedIndex Finset.univ d) := by
    rw [← hZ_restrict]
    exact sys.mono_restrict emb fZ _
  have hphi_ge : sys.phi emb _ (PlacedTensor.sharedIndex Finset.univ d) ≤ sys.phi emb _ dec.Z :=
    calc
      sys.phi emb _ (PlacedTensor.sharedIndex Finset.univ d)
          = sys.phi emb _ (PlacedTensor.restrict fInv dec.Z) := congrArg (sys.phi emb _) hY_restrict.symm
      _ ≤ sys.phi emb _ dec.Z := sys.mono_restrict emb fInv dec.Z
  have hcalib := sys.calib_shared emb Finset.univ d hd hΔ
  rw [div_self hΔ.ne', Real.rpow_one] at hcalib
  have hphi_eq : sys.phi emb _ dec.Z = (d : ℝ) := by
    linarith [hphi_le, hphi_ge, hcalib]
  refine ⟨hphi_eq, ?_⟩
  unfold softRank PlacedTensor.hullCost
  rw [hphi_eq]

/-!
## 3. General `k`-Site Arbitrary `SharedIndexDiagram` Cut-Rank Rigidity Modulo 2
-/

/-- Predicate testing whether hyperedge `e` straddles the bipartite cut `(A, Aᶜ)`. -/
def crossesCut {S : Type} [DecidableEq S] (e : Hyperedge S) (A : Finset S) : Bool :=
  decide ((∃ x ∈ e.sites, x ∈ A) ∧ (∃ y ∈ e.sites, y ∉ A))

/-- Expected crossing dimension `cutDim diag A = ∏_{e crossing A} e.dim` across cut `(A, Aᶜ)`. -/
def cutDim {S : Type} [DecidableEq S] (diag : SharedIndexDiagram S) (A : Finset S) : ℕ :=
  match diag with
  | [] => 1
  | e :: es => (if crossesCut e A then e.dim else 1) * cutDim es A

lemma cutDim_pos {S : Type} [DecidableEq S] (diag : SharedIndexDiagram S) (A : Finset S) :
    0 < cutDim diag A := by
  induction diag with
  | nil => exact Nat.one_pos
  | cons e es ih =>
    unfold cutDim
    refine Nat.mul_pos ?_ ih
    split_ifs
    · exact e.hdim
    · exact Nat.one_pos

/-- Canonical row embedding extracting the `cutDim diag A` diagonal slice on `A`. -/
def cutRowOf {S : Type} [DecidableEq S] :
    (diag : SharedIndexDiagram S) → (A : Finset S) →
      Fin (cutDim diag A) → ((x : {x : S // x ∈ A}) → Fin (SharedIndexDiagram.bondProfile diag x.1))
  | [], _ => fun _ _ => ⟨0, Nat.one_pos⟩
  | e :: es, A => fun a ⟨x, hxA⟩ =>
    let ab := finProdFinEquiv.symm a
    let r_head : Fin (if x ∈ e.sites then e.dim else 1) :=
      if hx : x ∈ e.sites then
        if hcr : crossesCut e A = true then
          ⟨(ab.1).val, by
            have hlt := ab.1.isLt
            simpa [hcr, hx] using hlt⟩
        else ⟨0, by simp [hx, e.hdim]⟩
      else ⟨0, by simp [hx]⟩
    finProdFinEquiv (r_head, cutRowOf es A ab.2 ⟨x, hxA⟩)

/-- Canonical column embedding extracting the `cutDim diag A` diagonal slice on `Aᶜ`. -/
def cutColOf {S : Type} [DecidableEq S] :
    (diag : SharedIndexDiagram S) → (A : Finset S) →
      Fin (cutDim diag A) → ((x : {x : S // x ∉ A}) → Fin (SharedIndexDiagram.bondProfile diag x.1))
  | [], _ => fun _ _ => ⟨0, Nat.one_pos⟩
  | e :: es, A => fun b ⟨x, hxA⟩ =>
    let ab := finProdFinEquiv.symm b
    let c_head : Fin (if x ∈ e.sites then e.dim else 1) :=
      if hx : x ∈ e.sites then
        if hcr : crossesCut e A = true then
          ⟨(ab.1).val, by
            have hlt := ab.1.isLt
            simpa [hcr, hx] using hlt⟩
        else ⟨0, by simp [hx, e.hdim]⟩
      else ⟨0, by simp [hx]⟩
    finProdFinEquiv (c_head, cutColOf es A ab.2 ⟨x, hxA⟩)

/-- Integer-valued evaluation of a `SharedIndexDiagram` (matching `eval` under `ℤ → ℂ`). -/
def SharedIndexDiagram.evalInt {S : Type} [Fintype S] [DecidableEq S] :
    (diag : SharedIndexDiagram S) → PlacedTensor ℤ S (SharedIndexDiagram.bondProfile diag)
  | [] => fun _ => 1
  | e :: es => PlacedTensor.tprod (PlacedTensor.sharedIndex e.sites e.dim) (SharedIndexDiagram.evalInt es)

private lemma sharedIndex_cast_complex {S : Type} [Fintype S] [DecidableEq S]
    (I : Finset S) (d : ℕ) (idx : (x : S) → Fin (if x ∈ I then d else 1)) :
    PlacedTensor.sharedIndex (R := ℂ) I d idx =
      ((PlacedTensor.sharedIndex (R := ℤ) I d idx : ℤ) : ℂ) := by
  simp [PlacedTensor.sharedIndex]

lemma eval_eq_cast_evalInt {S : Type} [Fintype S] [DecidableEq S]
    (diag : SharedIndexDiagram S)
    (idx : (x : S) → Fin (SharedIndexDiagram.bondProfile diag x)) :
    SharedIndexDiagram.eval diag idx = ((SharedIndexDiagram.evalInt diag idx : ℤ) : ℂ) := by
  induction diag with
  | nil => simp [SharedIndexDiagram.eval, SharedIndexDiagram.evalInt]
  | cons e es ih =>
    simp only [SharedIndexDiagram.eval, SharedIndexDiagram.evalInt, PlacedTensor.tprod,
      Int.cast_mul]
    rw [sharedIndex_cast_complex, ih]

/-- Every `SharedIndexDiagram` has an explicit `cutDim diag A × cutDim diag A` identity submatrix
inside its bipartite flattening across `A`. -/
theorem sharedIndexDiagram_cut_identity {S : Type} [Fintype S] [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) (a b : Fin (cutDim diag A)) :
    PlacedTensor.flattenCut (SharedIndexDiagram.evalInt diag) A (cutRowOf diag A a) (cutColOf diag A b) =
      if a = b then 1 else 0 := by
  induction diag with
  | nil =>
    have hab : a = b := Fin.ext (by
      have ha := a.isLt
      have hb := b.isLt
      simp only [cutDim] at ha hb
      omega)
    subst hab
    simp [PlacedTensor.flattenCut, SharedIndexDiagram.evalInt]
  | cons e es ih =>
    unfold PlacedTensor.flattenCut SharedIndexDiagram.evalInt PlacedTensor.tprod
    set a_pair := finProdFinEquiv.symm a
    set b_pair := finProdFinEquiv.symm b
    let comb : (x : S) → Fin (SharedIndexDiagram.bondProfile (e :: es) x) :=
      fun x => if h : x ∈ A then cutRowOf (e :: es) A a ⟨x, h⟩ else cutColOf (e :: es) A b ⟨x, h⟩
    have hhead_val :
        PlacedTensor.sharedIndex (R := ℤ) e.sites e.dim
          (fun x => (finProdFinEquiv.symm (comb x)).1) =
        if a_pair.1 = b_pair.1 then 1 else 0 := by
      let head_idx : (x : S) → Fin (if x ∈ e.sites then e.dim else 1) :=
        fun x => (finProdFinEquiv.symm (comb x)).1
      change PlacedTensor.sharedIndex (R := ℤ) e.sites e.dim head_idx = _
      have hhead_def : ∀ x : S, (head_idx x).val =
          if x ∈ e.sites then
            if crossesCut e A = true then
              if x ∈ A then (a_pair.1).val else (b_pair.1).val
            else 0
          else 0 := by
        intro x
        by_cases hxA : x ∈ A
        · dsimp only [head_idx, comb]
          rw [dite_eq_left hxA]
          dsimp only [cutRowOf, a_pair]
          rw [finProdFinEquiv.symm_apply_apply]
          by_cases hxs : x ∈ e.sites
          · simp only [hxs, ↓reduceDIte, ↓reduceIte]
            by_cases hcr : crossesCut e A = true <;> simp [hcr, hxA]
          · simp [hxs]
        · dsimp only [head_idx, comb]
          rw [dite_eq_right hxA]
          dsimp only [cutColOf, b_pair]
          rw [finProdFinEquiv.symm_apply_apply]
          by_cases hxs : x ∈ e.sites
          · simp only [hxs, ↓reduceDIte, ↓reduceIte]
            by_cases hcr : crossesCut e A = true <;> simp [hcr, hxA]
          · simp [hxs]
      by_cases hcr : crossesCut e A = true
      · have hcr_prop : (∃ x ∈ e.sites, x ∈ A) ∧ (∃ y ∈ e.sites, y ∉ A) := by
          simpa [crossesCut, decide_eq_true_eq] using hcr
        obtain ⟨x₀, hx₀e, hx₀A⟩ := hcr_prop.1
        obtain ⟨y₀, hy₀e, hy₀A⟩ := hcr_prop.2
        by_cases hab1 : a_pair.1 = b_pair.1
        · rw [ite_eq_left hab1]
          unfold PlacedTensor.sharedIndex
          let k₀ : Fin e.dim := ⟨(a_pair.1).val, by
            have hlt := a_pair.1.isLt
            simpa [hcr] using hlt⟩
          rw [Finset.sum_eq_single k₀]
          · have hcond : ∀ x ∈ e.sites, (head_idx x).val = k₀.val := by
              intro x hx
              rw [hhead_def x, ite_eq_left hx, ite_eq_left hcr]
              split_ifs
              · rfl
              · exact congrArg Fin.val hab1.symm
            rw [ite_eq_left hcond]
          · intro k _ hk
            have hnot : ¬ ∀ x ∈ e.sites, (head_idx x).val = k.val := by
              intro h
              apply hk
              exact Fin.ext (by
                have hx := h x₀ hx₀e
                rw [hhead_def x₀, ite_eq_left hx₀e, ite_eq_left hcr, ite_eq_left hx₀A] at hx
                exact hx.symm)
            rw [ite_eq_right hnot]
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        · rw [ite_eq_right hab1]
          unfold PlacedTensor.sharedIndex
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : ¬ ∀ x ∈ e.sites, (head_idx x).val = k.val := by
            intro h
            apply hab1
            exact Fin.ext (by
              have hx := h x₀ hx₀e
              have hy := h y₀ hy₀e
              rw [hhead_def x₀, ite_eq_left hx₀e, ite_eq_left hcr, ite_eq_left hx₀A] at hx
              rw [hhead_def y₀, ite_eq_left hy₀e, ite_eq_left hcr, ite_eq_right hy₀A] at hy
              exact hx.trans hy.symm)
          rw [ite_eq_right hnot]
      · have hab1 : a_pair.1 = b_pair.1 := by
          have ha_lt := a_pair.1.isLt
          have hb_lt := b_pair.1.isLt
          simp only [hcr, Bool.false_eq_true, ↓reduceIte] at ha_lt hb_lt
          exact Fin.ext (by omega)
        rw [ite_eq_left hab1]
        obtain ⟨x₀, hx₀e⟩ := e.hne
        unfold PlacedTensor.sharedIndex
        let k₀ : Fin e.dim := ⟨0, e.hdim⟩
        rw [Finset.sum_eq_single k₀]
        · have hcond : ∀ x ∈ e.sites, (head_idx x).val = k₀.val := by
            intro x hx
            rw [hhead_def x, ite_eq_left hx, ite_eq_right hcr]
          rw [ite_eq_left hcond]
        · intro k _ hk
          have hnot : ¬ ∀ x ∈ e.sites, (head_idx x).val = k.val := by
            intro h
            apply hk
            exact Fin.ext (by
              have hx := h x₀ hx₀e
              rw [hhead_def x₀, ite_eq_left hx₀e, ite_eq_right hcr] at hx
              exact hx.symm)
          rw [ite_eq_right hnot]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
    have htail_val :
        SharedIndexDiagram.evalInt es
          (fun x => (finProdFinEquiv.symm (comb x)).2) =
        if a_pair.2 = b_pair.2 then 1 else 0 := by
      have heq_idx :
          (fun x => (finProdFinEquiv.symm (comb x)).2) =
          (fun x => if h : x ∈ A then cutRowOf es A a_pair.2 ⟨x, h⟩ else cutColOf es A b_pair.2 ⟨x, h⟩) := by
        ext x
        by_cases hxA : x ∈ A
        · simp [comb, hxA, cutRowOf, a_pair]
        · simp [comb, hxA, cutColOf, b_pair]
      rw [heq_idx]
      exact ih a_pair.2 b_pair.2
    change PlacedTensor.sharedIndex (R := ℤ) e.sites e.dim
        (fun x => (finProdFinEquiv.symm (comb x)).1) *
      SharedIndexDiagram.evalInt es
        (fun x => (finProdFinEquiv.symm (comb x)).2) =
      if a = b then 1 else 0
    rw [hhead_val, htail_val]
    have hab_iff : a = b ↔ a_pair.1 = b_pair.1 ∧ a_pair.2 = b_pair.2 := by
      have : a = b ↔ a_pair = b_pair := finProdFinEquiv.symm.injective.eq_iff.symm
      rw [this, Prod.ext_iff]
    by_cases h1 : a_pair.1 = b_pair.1 <;> by_cases h2 : a_pair.2 = b_pair.2
    · have hab : a = b := hab_iff.mpr ⟨h1, h2⟩
      simp [h1, h2, hab]
    · have hab : a ≠ b := fun h => h2 (hab_iff.mp h).2
      simp [h1, h2, hab]
    · have hab : a ≠ b := fun h => h1 (hab_iff.mp h).1
      simp [h1, h2, hab]
    · have hab : a ≠ b := fun h => h1 (hab_iff.mp h).1
      simp [h1, h2, hab]

/-- **General Multi-Hyperedge Cut-Rank Rigidity Modulo 2:**
For any `SharedIndexDiagram S`, any bipartite cut `A ⊆ S`, and any `TwoErrorDecomp (eval diag) 0 q`
with `q ≥ 1` and zero residual `L = 0`, the bipartite flattening of `Z = Z_int` across `A` has
complex matrix rank at least `cutDim diag A = ∏_{e crossing A} e.dim` — regardless of `‖G‖_F`. -/
theorem mod2_sharedIndexDiagram_cut_rank_ge {S : Type} [Fintype S] [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) (q : ℕ)
    (dec : TwoErrorDecomp (SharedIndexDiagram.eval diag) 0 q)
    (hL : dec.L = 0) :
    cutDim diag A ≤ (PlacedTensor.flattenCut dec.Z A).rank := by
  let subZ_Z : Matrix (Fin (cutDim diag A)) (Fin (cutDim diag A)) ℤ :=
    Matrix.of fun a b => PlacedTensor.flattenCut dec.Z_int A (cutRowOf diag A a) (cutColOf diag A b)
  have hZ_eq_int : ∀ idx, dec.Z_int idx =
      SharedIndexDiagram.evalInt diag idx - (2 : ℤ) ^ q * dec.G_int idx := by
    intro idx
    have hLidx := congrFun hL idx
    simp only [TwoErrorDecomp.L, TwoErrorDecomp.Z, TwoErrorDecomp.G, Pi.zero_apply,
      CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul] at hLidx
    have hC : (dec.Z_int idx : ℂ) =
        ((SharedIndexDiagram.evalInt diag idx - (2 : ℤ) ^ q * dec.G_int idx : ℤ) : ℂ) := by
      push_cast
      rw [← eval_eq_cast_evalInt]
      linear_combination -hLidx
    exact Int.cast_injective hC
  have hmod : ∀ a b : Fin (cutDim diag A), (subZ_Z a b : ZMod 2) = if a = b then 1 else 0 := by
    intro a b
    dsimp [subZ_Z, PlacedTensor.flattenCut]
    have h1 := congrArg (Int.castRingHom (ZMod 2))
      (hZ_eq_int (fun x => if h : x ∈ A then cutRowOf diag A a ⟨x, h⟩ else cutColOf diag A b ⟨x, h⟩))
    have h2 : (((2 : ℤ) ^ q : ℤ) : ZMod 2) = 0 := by
      push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_pow dec.hq_pos.ne']
    have hid := sharedIndexDiagram_cut_identity diag A a b
    dsimp [PlacedTensor.flattenCut] at hid
    have hid2 : (SharedIndexDiagram.evalInt diag
        (fun x => if h : x ∈ A then cutRowOf diag A a ⟨x, h⟩ else cutColOf diag A b ⟨x, h⟩) : ZMod 2) =
        if a = b then 1 else 0 := by
      rw [hid]; split_ifs <;> simp
    simpa [h2, hid2] using h1
  have hfull : (subZ_Z.map (Int.castRingHom ℂ)).rank = cutDim diag A :=
    mod2_complex_rank_eq subZ_Z hmod
  let P : Matrix (Fin (cutDim diag A))
      ((x : {x : S // x ∈ A}) → Fin (SharedIndexDiagram.bondProfile diag x.1)) ℂ :=
    Matrix.of fun a r => if r = cutRowOf diag A a then 1 else 0
  let Q : Matrix ((x : {x : S // x ∉ A}) → Fin (SharedIndexDiagram.bondProfile diag x.1))
      (Fin (cutDim diag A)) ℂ :=
    Matrix.of fun c b => if c = cutColOf diag A b then 1 else 0
  have hsub_fac : P * PlacedTensor.flattenCut dec.Z A * Q = subZ_Z.map (Int.castRingHom ℂ) := by
    ext a b
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply]
    have hrow : ∀ c, (∑ x, (if x = cutRowOf diag A a then (1 : ℂ) else 0) *
        PlacedTensor.flattenCut dec.Z A x c) =
        PlacedTensor.flattenCut dec.Z A (cutRowOf diag A a) c := by
      intro c
      rw [Finset.sum_eq_single (cutRowOf diag A a)]
      · simp
      · intro x _ hx; simp [hx]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    simp_rw [hrow]
    rw [Finset.sum_eq_single (cutColOf diag A b)]
    · simp [PlacedTensor.flattenCut, TwoErrorDecomp.Z, subZ_Z, Matrix.map_apply, Matrix.of_apply]
    · intro c _ hc; simp [hc]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  have hr1 : (subZ_Z.map (Int.castRingHom ℂ)).rank ≤ (P * PlacedTensor.flattenCut dec.Z A).rank := by
    rw [← hsub_fac]
    exact Matrix.rank_mul_le_left (P * PlacedTensor.flattenCut dec.Z A) Q
  have hr2 : (P * PlacedTensor.flattenCut dec.Z A).rank ≤ (PlacedTensor.flattenCut dec.Z A).rank :=
    Matrix.rank_mul_le_right P (PlacedTensor.flattenCut dec.Z A)
  linarith [hfull, hr1, hr2]

/-!
## 4. Cayley's `2 × 2 × 2` Hyperdeterminant Rigidity Modulo 2
-/

def idx3 (b0 b1 b2 : Fin 2) : (x : Fin 3) → Fin 2
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2

/-- Cayley's `2 × 2 × 2` hyperdeterminant on a 3-qubit placed tensor over any `CommRing R`. -/
def cayleyHyperdet {R : Type*} [CommRing R] (T : PlacedTensor R (Fin 3) (fun _ => 2)) : R :=
  let a000 := T (idx3 0 0 0)
  let a001 := T (idx3 0 0 1)
  let a010 := T (idx3 0 1 0)
  let a011 := T (idx3 0 1 1)
  let a100 := T (idx3 1 0 0)
  let a101 := T (idx3 1 0 1)
  let a110 := T (idx3 1 1 0)
  let a111 := T (idx3 1 1 1)
  (a000 ^ 2 * a111 ^ 2 + a001 ^ 2 * a110 ^ 2 + a010 ^ 2 * a101 ^ 2 + a011 ^ 2 * a100 ^ 2)
  - 2 * (a000 * a001 * a110 * a111 + a000 * a010 * a101 * a111 + a000 * a011 * a100 * a111 +
         a001 * a010 * a101 * a110 + a001 * a011 * a100 * a110 + a010 * a011 * a100 * a101)
  + 4 * (a000 * a011 * a101 * a110 + a001 * a010 * a100 * a111)

lemma map_cayleyHyperdet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (T : PlacedTensor R (Fin 3) (fun _ => 2)) :
    f (cayleyHyperdet T) = cayleyHyperdet (fun idx => f (T idx)) := by
  simp [cayleyHyperdet, map_ofNat]

/-- The 3-qubit GHZ tensor `e₀⊗e₀⊗e₀ + e₁⊗e₁⊗e₁`. -/
def ghz2Tensor (R : Type*) [CommRing R] : PlacedTensor R (Fin 3) (fun _ => 2) :=
  fun idx => if idx 0 = idx 1 ∧ idx 1 = idx 2 then 1 else 0

/-- The 3-qubit W-state tensor `e₁⊗e₀⊗e₀ + e₀⊗e₁⊗e₀ + e₀⊗e₀⊗e₁`. -/
def wStateTensor (R : Type*) [CommRing R] : PlacedTensor R (Fin 3) (fun _ => 2) :=
  fun idx => if (idx 0).val + (idx 1).val + (idx 2).val = 1 then 1 else 0

theorem cayleyHyperdet_ghz2 (R : Type*) [CommRing R] :
    cayleyHyperdet (ghz2Tensor R) = 1 := by
  simp [cayleyHyperdet, ghz2Tensor, idx3]

theorem cayleyHyperdet_wState (R : Type*) [CommRing R] :
    cayleyHyperdet (wStateTensor R) = 0 := by
  simp [cayleyHyperdet, wStateTensor, idx3]

theorem cayleyHyperdet_slice_rank_one_mode0 {R : Type*} [CommRing R]
    (u : Fin 2 → R) (B : Fin 2 → Fin 2 → R) :
    cayleyHyperdet (fun idx => u (idx 0) * B (idx 1) (idx 2)) = 0 := by
  dsimp [cayleyHyperdet, idx3]
  ring

theorem cayleyHyperdet_slice_rank_one_mode1 {R : Type*} [CommRing R]
    (v : Fin 2 → R) (B : Fin 2 → Fin 2 → R) :
    cayleyHyperdet (fun idx => v (idx 1) * B (idx 0) (idx 2)) = 0 := by
  dsimp [cayleyHyperdet, idx3]
  ring

theorem cayleyHyperdet_slice_rank_one_mode2 {R : Type*} [CommRing R]
    (w : Fin 2 → R) (B : Fin 2 → Fin 2 → R) :
    cayleyHyperdet (fun idx => w (idx 2) * B (idx 0) (idx 1)) = 0 := by
  dsimp [cayleyHyperdet, idx3]
  ring

/-- **Mod-2 Cayley Hyperdeterminant Rigidity:**
For any `b = 0`, `q ≥ 1`, `L = 0` decomposition of the 3-qubit GHZ tensor `Y = Z + 2^q G_int`,
`cayleyHyperdet dec.Z ≡ 1 (mod 2)` as an integer, hence `cayleyHyperdet dec.Z ≠ 0` in `ℂ`.
In particular `dec.Z` cannot collapse to the W-state or any slice-rank-1 tensor regardless of `‖G‖_F`. -/
theorem mod2_cayleyHyperdet_ne_zero (q : ℕ)
    (dec : TwoErrorDecomp (ghz2Tensor ℂ) 0 q) (hL : dec.L = 0) :
    cayleyHyperdet dec.Z ≠ 0 ∧
    dec.Z ≠ wStateTensor ℂ ∧
    (¬ ∃ (u : Fin 2 → ℂ) (B : Fin 2 → Fin 2 → ℂ),
      dec.Z = fun idx => u (idx 0) * B (idx 1) (idx 2)) := by
  have hZ_eq_int : ∀ idx, dec.Z_int idx = ghz2Tensor ℤ idx - (2 : ℤ) ^ q * dec.G_int idx := by
    intro idx
    have hLidx := congrFun hL idx
    simp only [TwoErrorDecomp.L, TwoErrorDecomp.Z, TwoErrorDecomp.G, Pi.zero_apply,
      CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul] at hLidx
    have hY_cast : ghz2Tensor ℂ idx = (ghz2Tensor ℤ idx : ℂ) := by
      simp [ghz2Tensor]
    rw [hY_cast] at hLidx
    have hC : (dec.Z_int idx : ℂ) = ((ghz2Tensor ℤ idx - (2 : ℤ) ^ q * dec.G_int idx : ℤ) : ℂ) := by
      push_cast
      linear_combination -hLidx
    exact Int.cast_injective hC
  have hmod : ∀ idx, (dec.Z_int idx : ZMod 2) = ghz2Tensor (ZMod 2) idx := by
    intro idx
    have h1 := congrArg (Int.castRingHom (ZMod 2)) (hZ_eq_int idx)
    have h2 : (((2 : ℤ) ^ q : ℤ) : ZMod 2) = 0 := by
      push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_pow dec.hq_pos.ne']
    have hghz : (ghz2Tensor ℤ idx : ZMod 2) = ghz2Tensor (ZMod 2) idx := by
      simp [ghz2Tensor]
    simpa [h2, hghz] using h1
  have hdet_mod : ((cayleyHyperdet dec.Z_int : ℤ) : ZMod 2) = 1 := by
    have hmap := map_cayleyHyperdet (Int.castRingHom (ZMod 2)) dec.Z_int
    have hfn : (fun idx => (dec.Z_int idx : ZMod 2)) = ghz2Tensor (ZMod 2) := funext hmod
    rw [Int.coe_castRingHom] at hmap
    rw [hmap]
    simp only [hmod]
    exact cayleyHyperdet_ghz2 (ZMod 2)
  have hdet_Z : cayleyHyperdet dec.Z_int ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hdet_mod
    exact one_ne_zero hdet_mod.symm
  have hZ_cast : dec.Z = fun idx => (dec.Z_int idx : ℂ) := by
    ext idx
    simp [TwoErrorDecomp.Z]
  have hdet_C : cayleyHyperdet dec.Z ≠ 0 := by
    have hcast : cayleyHyperdet (fun idx => (dec.Z_int idx : ℂ)) = ((cayleyHyperdet dec.Z_int : ℤ) : ℂ) := by
      simpa [Int.coe_castRingHom] using (map_cayleyHyperdet (Int.castRingHom ℂ) dec.Z_int).symm
    rw [hZ_cast, hcast]
    exact Int.cast_ne_zero.mpr hdet_Z
  refine ⟨hdet_C, ?_, ?_⟩
  · intro hw
    apply hdet_C
    rw [hw, cayleyHyperdet_wState]
  · rintro ⟨u, B, huB⟩
    apply hdet_C
    rw [huB, cayleyHyperdet_slice_rank_one_mode0]

private lemma cayleyHyperdet_smul {R : Type*} [CommRing R] (c : R)
    (T : PlacedTensor R (Fin 3) (fun _ => 2)) :
    cayleyHyperdet (fun idx => c * T idx) = c ^ 4 * cayleyHyperdet T := by
  dsimp [cayleyHyperdet]
  ring

private lemma norm_entry_le_tensorNorm {S : Type} [Fintype S] [DecidableEq S]
    {n : BondProfile S} (T : PlacedTensor ℂ S n) (idx : (x : S) → Fin (n x)) :
    ‖T idx‖ ≤ tensorNorm T := by
  have hsq : ‖T idx‖ ^ 2 ≤ tensorNormSq T :=
    Finset.single_le_sum (f := fun j => ‖T j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma norm_cayleyHyperdet_ghz2_sub_le (L : PlacedTensor ℂ (Fin 3) (fun _ => 2))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : ∀ idx, ‖L idx‖ ≤ ε) :
    ‖cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - L idx) - 1‖ ≤ 64 * ε := by
  let x := -L (idx3 0 0 0)
  let b := -L (idx3 0 0 1)
  let c := -L (idx3 0 1 0)
  let d := -L (idx3 0 1 1)
  let e := -L (idx3 1 0 0)
  let f := -L (idx3 1 0 1)
  let g := -L (idx3 1 1 0)
  let y := -L (idx3 1 1 1)
  have hx : ‖x‖ ≤ ε := by simpa [x] using hL (idx3 0 0 0)
  have hb : ‖b‖ ≤ ε := by simpa [b] using hL (idx3 0 0 1)
  have hc : ‖c‖ ≤ ε := by simpa [c] using hL (idx3 0 1 0)
  have hd : ‖d‖ ≤ ε := by simpa [d] using hL (idx3 0 1 1)
  have he : ‖e‖ ≤ ε := by simpa [e] using hL (idx3 1 0 0)
  have hf : ‖f‖ ≤ ε := by simpa [f] using hL (idx3 1 0 1)
  have hg : ‖g‖ ≤ ε := by simpa [g] using hL (idx3 1 1 0)
  have hy : ‖y‖ ≤ ε := by simpa [y] using hL (idx3 1 1 1)
  have hpow2 : ε ^ 2 ≤ ε := by nlinarith
  have hpow3 : ε ^ 3 ≤ ε := by nlinarith
  have hpow4 : ε ^ 4 ≤ ε := by nlinarith
  have h1x : ‖1 + x‖ ≤ 1 + ε := (norm_add_le 1 x).trans (by simpa using add_le_add_left hx 1)
  have h1y : ‖1 + y‖ ≤ 1 + ε := (norm_add_le 1 y).trans (by simpa using add_le_add_left hy 1)
  have h1ε_le : 1 + ε ≤ 2 := by linarith
  have hprod4 : ∀ u₁ u₂ u₃ u₄ : ℂ,
      ‖u₁‖ ≤ ε → ‖u₂‖ ≤ ε → ‖u₃‖ ≤ ε → ‖u₄‖ ≤ ε → ‖u₁ * u₂ * u₃ * u₄‖ ≤ ε := by
    intro u₁ u₂ u₃ u₄ h1 h2 h3 h4
    calc ‖u₁ * u₂ * u₃ * u₄‖ = ‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖ := by simp
      _ ≤ ε * ε * ε * ε := by gcongr
      _ = ε ^ 4 := by ring
      _ ≤ ε := hpow4
  have hsq2 : ∀ u v : ℂ, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖u ^ 2 * v ^ 2‖ ≤ ε := by
    intro u v hu hv
    calc ‖u ^ 2 * v ^ 2‖ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by simp [norm_pow]
      _ ≤ ε ^ 2 * ε ^ 2 := by gcongr
      _ = ε ^ 4 := by ring
      _ ≤ ε := hpow4
  have hxy2 : ∀ u v : ℂ, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖(1 + x) * u * v * (1 + y)‖ ≤ 4 * ε := by
    intro u v hu hv
    calc ‖(1 + x) * u * v * (1 + y)‖ = ‖1 + x‖ * ‖u‖ * ‖v‖ * ‖1 + y‖ := by simp
      _ ≤ (1 + ε) * ε * ε * (1 + ε) := by gcongr
      _ ≤ 2 * ε * ε * 2 := by gcongr
      _ = 4 * ε ^ 2 := by ring
      _ ≤ 4 * ε := by linarith
  have hxy3 : ∀ u v w : ℂ, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖w‖ ≤ ε →
      ‖(1 + x) * u * v * w‖ ≤ 2 * ε := by
    intro u v w hu hv hw
    have hx2 : ‖1 + x‖ ≤ 2 := h1x.trans h1ε_le
    calc ‖(1 + x) * u * v * w‖ = ‖1 + x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by simp
      _ ≤ 2 * ε * ε * ε := by gcongr
      _ = 2 * ε ^ 3 := by ring
      _ ≤ 2 * ε := by linarith
  have hyx3 : ∀ u v w : ℂ, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖w‖ ≤ ε →
      ‖u * v * w * (1 + y)‖ ≤ 2 * ε := by
    intro u v w hu hv hw
    have hy2 : ‖1 + y‖ ≤ 2 := h1y.trans h1ε_le
    calc ‖u * v * w * (1 + y)‖ = ‖u‖ * ‖v‖ * ‖w‖ * ‖1 + y‖ := by simp
      _ ≤ ε * ε * ε * 2 := by gcongr
      _ = 2 * ε ^ 3 := by ring
      _ ≤ 2 * ε := by linarith
  have hmain_term : ‖(1 + x) ^ 2 * (1 + y) ^ 2 - 1‖ ≤ 15 * ε := by
    have hsplit : (1 + x) ^ 2 * (1 + y) ^ 2 - 1 =
        2 * x + 2 * y + x ^ 2 + 4 * x * y + y ^ 2 + 2 * x ^ 2 * y + 2 * x * y ^ 2 + x ^ 2 * y ^ 2 := by
      ring
    rw [hsplit]
    have t1 : ‖2 * x‖ ≤ 2 * ε := by
      calc ‖(2 : ℂ) * x‖ = 2 * ‖x‖ := by simp
        _ ≤ 2 * ε := by linarith
    have t2 : ‖2 * y‖ ≤ 2 * ε := by
      calc ‖(2 : ℂ) * y‖ = 2 * ‖y‖ := by simp
        _ ≤ 2 * ε := by linarith
    have t3 : ‖x ^ 2‖ ≤ ε := by
      calc ‖x ^ 2‖ = ‖x‖ ^ 2 := by simp [norm_pow]
        _ ≤ ε ^ 2 := by gcongr
        _ ≤ ε := hpow2
    have t4 : ‖4 * x * y‖ ≤ 4 * ε := by
      calc ‖4 * x * y‖ = 4 * ‖x‖ * ‖y‖ := by simp
        _ ≤ 4 * ε * ε := by gcongr
        _ = 4 * ε ^ 2 := by ring
        _ ≤ 4 * ε := by linarith
    have t5 : ‖y ^ 2‖ ≤ ε := by
      calc ‖y ^ 2‖ = ‖y‖ ^ 2 := by simp [norm_pow]
        _ ≤ ε ^ 2 := by gcongr
        _ ≤ ε := hpow2
    have t6 : ‖2 * x ^ 2 * y‖ ≤ 2 * ε := by
      calc ‖2 * x ^ 2 * y‖ = 2 * ‖x‖ ^ 2 * ‖y‖ := by simp [norm_pow]
        _ ≤ 2 * ε ^ 2 * ε := by gcongr
        _ = 2 * ε ^ 3 := by ring
        _ ≤ 2 * ε := by linarith
    have t7 : ‖2 * x * y ^ 2‖ ≤ 2 * ε := by
      calc ‖2 * x * y ^ 2‖ = 2 * ‖x‖ * ‖y‖ ^ 2 := by simp [norm_pow]
        _ ≤ 2 * ε * ε ^ 2 := by gcongr
        _ = 2 * ε ^ 3 := by ring
        _ ≤ 2 * ε := by linarith
    have t8 : ‖x ^ 2 * y ^ 2‖ ≤ ε := hsq2 x y hx hy
    have a1 := norm_add_le (2 * x + 2 * y + x ^ 2 + 4 * x * y + y ^ 2 + 2 * x ^ 2 * y + 2 * x * y ^ 2) (x ^ 2 * y ^ 2)
    have a2 := norm_add_le (2 * x + 2 * y + x ^ 2 + 4 * x * y + y ^ 2 + 2 * x ^ 2 * y) (2 * x * y ^ 2)
    have a3 := norm_add_le (2 * x + 2 * y + x ^ 2 + 4 * x * y + y ^ 2) (2 * x ^ 2 * y)
    have a4 := norm_add_le (2 * x + 2 * y + x ^ 2 + 4 * x * y) (y ^ 2)
    have a5 := norm_add_le (2 * x + 2 * y + x ^ 2) (4 * x * y)
    have a6 := norm_add_le (2 * x + 2 * y) (x ^ 2)
    have a7 := norm_add_le (2 * x) (2 * y)
    linarith
  have hval : cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - L idx) - 1 =
      ((1 + x) ^ 2 * (1 + y) ^ 2 - 1) +
      (b ^ 2 * g ^ 2 + c ^ 2 * f ^ 2 + d ^ 2 * e ^ 2) -
      2 * ((1 + x) * b * g * (1 + y) + (1 + x) * c * f * (1 + y) + (1 + x) * d * e * (1 + y) +
           b * c * f * g + b * d * e * g + c * d * e * f) +
      4 * ((1 + x) * d * f * g + b * c * e * (1 + y)) := by
    dsimp [cayleyHyperdet, ghz2Tensor, idx3, x, b, c, d, e, f, g, y]
    simp [sub_eq_add_neg]
    ring
  rw [hval]
  have s1 : ‖b ^ 2 * g ^ 2 + c ^ 2 * f ^ 2 + d ^ 2 * e ^ 2‖ ≤ 3 * ε := by
    have p1 := hsq2 b g hb hg
    have p2 := hsq2 c f hc hf
    have p3 := hsq2 d e hd he
    linarith [norm_add_le (b ^ 2 * g ^ 2 + c ^ 2 * f ^ 2) (d ^ 2 * e ^ 2),
      norm_add_le (b ^ 2 * g ^ 2) (c ^ 2 * f ^ 2)]
  have s2 : ‖2 * ((1 + x) * b * g * (1 + y) + (1 + x) * c * f * (1 + y) + (1 + x) * d * e * (1 + y) +
      b * c * f * g + b * d * e * g + c * d * e * f)‖ ≤ 30 * ε := by
    have q1 := hxy2 b g hb hg
    have q2 := hxy2 c f hc hf
    have q3 := hxy2 d e hd he
    have q4 := hprod4 b c f g hb hc hf hg
    have q5 := hprod4 b d e g hb hd he hg
    have q6 := hprod4 c d e f hc hd he hf
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have n1 := norm_add_le ((1 + x) * b * g * (1 + y) + (1 + x) * c * f * (1 + y) +
      (1 + x) * d * e * (1 + y) + b * c * f * g + b * d * e * g) (c * d * e * f)
    have n2 := norm_add_le ((1 + x) * b * g * (1 + y) + (1 + x) * c * f * (1 + y) +
      (1 + x) * d * e * (1 + y) + b * c * f * g) (b * d * e * g)
    have n3 := norm_add_le ((1 + x) * b * g * (1 + y) + (1 + x) * c * f * (1 + y) +
      (1 + x) * d * e * (1 + y)) (b * c * f * g)
    have n4 := norm_add_le ((1 + x) * b * g * (1 + y) + (1 + x) * c * f * (1 + y))
      ((1 + x) * d * e * (1 + y))
    have n5 := norm_add_le ((1 + x) * b * g * (1 + y)) ((1 + x) * c * f * (1 + y))
    linarith
  have s3 : ‖4 * ((1 + x) * d * f * g + b * c * e * (1 + y))‖ ≤ 16 * ε := by
    have r1 := hxy3 d f g hd hf hg
    have r2 := hyx3 b c e hb hc he
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith [norm_add_le ((1 + x) * d * f * g) (b * c * e * (1 + y))]
  have n_all1 := norm_sub_le
    (((1 + x) ^ 2 * (1 + y) ^ 2 - 1) + (b ^ 2 * g ^ 2 + c ^ 2 * f ^ 2 + d ^ 2 * e ^ 2))
    (2 * ((1 + x) * b * g * (1 + y) + (1 + x) * c * f * (1 + y) + (1 + x) * d * e * (1 + y) +
      b * c * f * g + b * d * e * g + c * d * e * f))
  have n_all2 := norm_add_le
    (((1 + x) ^ 2 * (1 + y) ^ 2 - 1) + (b ^ 2 * g ^ 2 + c ^ 2 * f ^ 2 + d ^ 2 * e ^ 2) -
      2 * ((1 + x) * b * g * (1 + y) + (1 + x) * c * f * (1 + y) + (1 + x) * d * e * (1 + y) +
        b * c * f * g + b * d * e * g + c * d * e * f))
    (4 * ((1 + x) * d * f * g + b * c * e * (1 + y)))
  have n_all3 := norm_add_le ((1 + x) ^ 2 * (1 + y) ^ 2 - 1)
    (b ^ 2 * g ^ 2 + c ^ 2 * f ^ 2 + d ^ 2 * e ^ 2)
  linarith

/-- **Simultaneous Two-Error (`L ≠ 0`, `2^q G ≠ 0`) 3-Qubit Cayley Hyperdeterminant Rigidity:**
Whenever `3 * b < q` (i.e. `β < 1/4`) and `‖L‖_F < (1/64) · 2^{-4b}` for a decomposition
`ghz2Tensor ℂ = Z + G + L` (`Z ∈ 2^{-b} ℤ`, `G ∈ 2^q ℤ`), the scaled integer tensor
`M_int = Z_int + 2^{b+q} G_int` has `cayleyHyperdet M_int = 2^{4b}`, whereas `2^{b+q}` cannot
divide `2^{4b}`. Hence `cayleyHyperdet dec.Z ≠ 0` in `ℂ`, preventing decay to `wStateTensor ℂ`
or any mode slice-rank-1 tensor. -/
theorem mod2_two_error_cayleyHyperdet_ne_zero {b q : ℕ} (hbq : 3 * b < q)
    (dec : TwoErrorDecomp (ghz2Tensor ℂ) b q)
    (hL : tensorNorm dec.L < (1 / 64 : ℝ) * (2 : ℝ) ^ (-(4 * (b : ℤ)))) :
    cayleyHyperdet dec.Z ≠ 0 ∧
    dec.Z ≠ wStateTensor ℂ ∧
    (¬ ∃ (u : Fin 2 → ℂ) (B : Fin 2 → Fin 2 → ℂ),
      dec.Z = fun idx => u (idx 0) * B (idx 1) (idx 2)) ∧
    (¬ ∃ (v : Fin 2 → ℂ) (B : Fin 2 → Fin 2 → ℂ),
      dec.Z = fun idx => v (idx 1) * B (idx 0) (idx 2)) ∧
    (¬ ∃ (w : Fin 2 → ℂ) (B : Fin 2 → Fin 2 → ℂ),
      dec.Z = fun idx => w (idx 2) * B (idx 0) (idx 1)) := by
  let ε := tensorNorm dec.L
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have h2pow_le1 : (2 : ℝ) ^ (-(4 * (b : ℤ))) ≤ 1 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * b) := one_le_pow₀ (by norm_num)
    have heq : (2 : ℝ) ^ (-(4 * (b : ℤ))) = ((2 : ℝ) ^ (4 * b))⁻¹ := by
      rw [← zpow_natCast (2 : ℝ) (4 * b), zpow_neg]
      simp [mul_comm]
    rw [heq]
    exact inv_le_one_of_one_le₀ hpow
  have hε1 : ε ≤ 1 := by
    have h64 : tensorNorm dec.L < (1 / 64 : ℝ) * 1 :=
      lt_of_lt_of_le hL (mul_le_mul_of_nonneg_left h2pow_le1 (by norm_num))
    linarith
  have hnorm_sub : ‖cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - dec.L idx) - 1‖ ≤ 64 * ε :=
    norm_cayleyHyperdet_ghz2_sub_le dec.L hε0 hε1 (norm_entry_le_tensorNorm dec.L)
  let M_int : PlacedTensor ℤ (Fin 3) (fun _ => 2) := fun idx =>
    dec.Z_int idx + (2 : ℤ) ^ (b + q) * dec.G_int idx
  have hM_cast : ∀ idx, (M_int idx : ℂ) = (2 : ℂ) ^ b * (ghz2Tensor ℂ idx - dec.L idx) := by
    intro idx
    dsimp [M_int, TwoErrorDecomp.L, TwoErrorDecomp.Z, TwoErrorDecomp.G]
    have hb_eq : (2 : ℂ) ^ b * (2 : ℂ) ^ (-(b : ℤ)) = 1 := by
      rw [← zpow_natCast (2 : ℂ) b, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    have hbq_eq : (2 : ℂ) ^ b * (2 : ℂ) ^ q = (2 : ℂ) ^ (b + q) := by
      rw [pow_add]
    push_cast
    calc (dec.Z_int idx : ℂ) + (2 : ℂ) ^ (b + q) * (dec.G_int idx : ℂ)
        = (2 : ℂ) ^ b * ((2 : ℂ) ^ (-(b : ℤ)) * (dec.Z_int idx : ℂ) +
            (2 : ℂ) ^ q * (dec.G_int idx : ℂ)) := by
          rw [mul_add, ← mul_assoc, hb_eq, one_mul, ← mul_assoc, hbq_eq]
      _ = (2 : ℂ) ^ b * (ghz2Tensor ℂ idx -
            (ghz2Tensor ℂ idx - (2 : ℂ) ^ (-(b : ℤ)) * (dec.Z_int idx : ℂ) -
              (2 : ℂ) ^ q * (dec.G_int idx : ℂ))) := by ring
  have hM_det_C : (cayleyHyperdet (R := ℤ) M_int : ℂ) =
      (2 : ℂ) ^ (4 * b) * cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - dec.L idx) := by
    have h1 : (cayleyHyperdet (R := ℤ) M_int : ℂ) = cayleyHyperdet (fun idx => (M_int idx : ℂ)) :=
      map_cayleyHyperdet (Int.castRingHom ℂ) M_int
    rw [h1]
    simp_rw [hM_cast]
    rw [cayleyHyperdet_smul, ← pow_mul, mul_comm b 4]
  have hdist_lt : ‖((cayleyHyperdet (R := ℤ) M_int - (2 : ℤ) ^ (4 * b) : ℤ) : ℂ)‖ < 1 := by
    have hsub : ((cayleyHyperdet (R := ℤ) M_int - (2 : ℤ) ^ (4 * b) : ℤ) : ℂ) =
        (2 : ℂ) ^ (4 * b) * (cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - dec.L idx) - 1) := by
      push_cast [hM_det_C]
      ring
    rw [hsub, norm_mul, norm_pow, Complex.norm_ofNat]
    have hlt64 : 64 * ε < (2 : ℝ) ^ (-(4 * (b : ℤ))) := by
      have h' : 64 * ε < 64 * ((1 / 64 : ℝ) * (2 : ℝ) ^ (-(4 * (b : ℤ)))) := by linarith
      linarith
    have hprod_eq : (2 : ℝ) ^ (4 * b) * (2 : ℝ) ^ (-(4 * (b : ℤ))) = 1 := by
      rw [← zpow_natCast (2 : ℝ) (4 * b), ← zpow_add₀ (by norm_num)]
      simp
    calc (2 : ℝ) ^ (4 * b) * ‖cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - dec.L idx) - 1‖
        ≤ (2 : ℝ) ^ (4 * b) * (64 * ε) := mul_le_mul_of_nonneg_left hnorm_sub (by positivity)
      _ < (2 : ℝ) ^ (4 * b) * (2 : ℝ) ^ (-(4 * (b : ℤ))) :=
          mul_lt_mul_of_pos_left hlt64 (by positivity)
      _ = 1 := hprod_eq
  have hM_det_eq : cayleyHyperdet (R := ℤ) M_int = (2 : ℤ) ^ (4 * b) := by
    rw [Complex.norm_intCast] at hdist_lt
    have hnorm_int : |cayleyHyperdet (R := ℤ) M_int - (2 : ℤ) ^ (4 * b)| < 1 := by
      exact_mod_cast hdist_lt
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hnorm_int)
  have hdet_Z_ne : cayleyHyperdet (R := ℤ) dec.Z_int ≠ 0 := by
    intro h0
    let N := 2 ^ (b + q)
    have hM_mod : ∀ idx, (M_int idx : ZMod N) = (dec.Z_int idx : ZMod N) := fun idx => by
      dsimp [M_int, N]
      push_cast
      have hN0 : ((2 : ZMod (2 ^ (b + q))) ^ (b + q)) = 0 := by
        exact_mod_cast ZMod.natCast_self (2 ^ (b + q))
      rw [hN0, zero_mul, add_zero]
    have hdet_mod : ((cayleyHyperdet (R := ℤ) M_int : ℤ) : ZMod N) =
        ((cayleyHyperdet (R := ℤ) dec.Z_int : ℤ) : ZMod N) := by
      have hm1 := map_cayleyHyperdet (Int.castRingHom (ZMod N)) M_int
      have hm2 := map_cayleyHyperdet (Int.castRingHom (ZMod N)) dec.Z_int
      simp only [Int.coe_castRingHom] at hm1 hm2
      rw [hm1, hm2]
      simp only [hM_mod]
    rw [hM_det_eq, h0, Int.cast_zero] at hdet_mod
    have hnat : ((2 ^ (4 * b) : ℕ) : ZMod N) = 0 := by simpa using hdet_mod
    have hmod0 : (2 ^ (4 * b)) % N = 0 := by
      have h := congrArg ZMod.val hnat
      rw [ZMod.val_natCast, ZMod.val_zero] at h
      exact h
    have hdvd : N ∣ 2 ^ (4 * b) := Nat.dvd_of_mod_eq_zero hmod0
    have hle : b + q ≤ 4 * b := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdvd
    omega
  have hZ_det_ne : cayleyHyperdet dec.Z ≠ 0 := by
    have hZ_smul : dec.Z = fun idx => (2 : ℂ) ^ (-(b : ℤ)) * (dec.Z_int idx : ℂ) := by
      ext idx; rfl
    rw [hZ_smul, cayleyHyperdet_smul]
    have hcast : cayleyHyperdet (fun idx => (dec.Z_int idx : ℂ)) = ((cayleyHyperdet dec.Z_int : ℤ) : ℂ) := by
      simpa [Int.coe_castRingHom] using (map_cayleyHyperdet (Int.castRingHom ℂ) dec.Z_int).symm
    rw [hcast]
    exact mul_ne_zero (pow_ne_zero 4 (zpow_ne_zero _ (by norm_num))) (Int.cast_ne_zero.mpr hdet_Z_ne)
  refine ⟨hZ_det_ne, ?_, ?_, ?_, ?_⟩
  · intro hw; apply hZ_det_ne; rw [hw, cayleyHyperdet_wState]
  · rintro ⟨u, B, h⟩; apply hZ_det_ne; rw [h, cayleyHyperdet_slice_rank_one_mode0]
  · rintro ⟨v, B, h⟩; apply hZ_det_ne; rw [h, cayleyHyperdet_slice_rank_one_mode1]
  · rintro ⟨w, B, h⟩; apply hZ_det_ne; rw [h, cayleyHyperdet_slice_rank_one_mode2]

/-- **Prime-`p` Simultaneous Two-Error (`L ≠ 0`, `p^q G ≠ 0`) 3-Qubit Cayley Rigidity:**
For any prime `p` (`hp : p.Prime`), `3 * b < q`, and `‖L‖_F < (1/64) · p^{-4b}` in a
`PrimeTwoErrorDecomp (ghz2Tensor ℂ) p b q`, the scaled integer tensor `M_int = Z_int + p^{b+q} G_int`
has `cayleyHyperdet M_int = p^{4b}`, whereas `p^{b+q}` cannot divide `p^{4b}` (`b + q > 4b`).
Thus `cayleyHyperdet dec.Z ≠ 0` over `ℂ`, preventing decay to `wStateTensor ℂ` or any
mode slice-rank-1 tensor regardless of `‖G‖_F`. -/
theorem prime_two_error_cayleyHyperdet_ne_zero {p b q : ℕ} (hbq : 3 * b < q)
    (dec : PrimeTwoErrorDecomp (ghz2Tensor ℂ) p b q)
    (hL : tensorNorm dec.L < (1 / 64 : ℝ) * (p : ℝ) ^ (-(4 * (b : ℤ)))) :
    cayleyHyperdet dec.Z ≠ 0 ∧
    dec.Z ≠ wStateTensor ℂ ∧
    (¬ ∃ (u : Fin 2 → ℂ) (B : Fin 2 → Fin 2 → ℂ),
      dec.Z = fun idx => u (idx 0) * B (idx 1) (idx 2)) ∧
    (¬ ∃ (v : Fin 2 → ℂ) (B : Fin 2 → Fin 2 → ℂ),
      dec.Z = fun idx => v (idx 1) * B (idx 0) (idx 2)) ∧
    (¬ ∃ (w : Fin 2 → ℂ) (B : Fin 2 → Fin 2 → ℂ),
      dec.Z = fun idx => w (idx 2) * B (idx 0) (idx 1)) := by
  let ε := tensorNorm dec.L
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hp_ge1_R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast dec.hp.pos
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast dec.hp.pos
  have hp_ne_C : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr dec.hp.ne_zero
  have hppow_le1 : (p : ℝ) ^ (-(4 * (b : ℤ))) ≤ 1 := by
    have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (4 * b) := one_le_pow₀ hp_ge1_R
    have heq : (p : ℝ) ^ (-(4 * (b : ℤ))) = ((p : ℝ) ^ (4 * b))⁻¹ := by
      rw [← zpow_natCast (p : ℝ) (4 * b), zpow_neg]
      simp [mul_comm]
    rw [heq]
    exact inv_le_one_of_one_le₀ hpow
  have hε1 : ε ≤ 1 := by
    have h64 : tensorNorm dec.L < (1 / 64 : ℝ) * 1 :=
      lt_of_lt_of_le hL (mul_le_mul_of_nonneg_left hppow_le1 (by norm_num))
    linarith
  have hnorm_sub : ‖cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - dec.L idx) - 1‖ ≤ 64 * ε :=
    norm_cayleyHyperdet_ghz2_sub_le dec.L hε0 hε1 (norm_entry_le_tensorNorm dec.L)
  let M_int : PlacedTensor ℤ (Fin 3) (fun _ => 2) := fun idx =>
    dec.Z_int idx + (p : ℤ) ^ (b + q) * dec.G_int idx
  have hM_cast : ∀ idx, (M_int idx : ℂ) = (p : ℂ) ^ b * (ghz2Tensor ℂ idx - dec.L idx) := by
    intro idx
    dsimp [M_int, PrimeTwoErrorDecomp.L, PrimeTwoErrorDecomp.Z, PrimeTwoErrorDecomp.G]
    have hb_eq : (p : ℂ) ^ b * (p : ℂ) ^ (-(b : ℤ)) = 1 := by
      rw [← zpow_natCast (p : ℂ) b, ← zpow_add₀ hp_ne_C, add_neg_cancel, zpow_zero]
    have hbq_eq : (p : ℂ) ^ b * (p : ℂ) ^ q = (p : ℂ) ^ (b + q) := by
      rw [pow_add]
    push_cast
    calc (dec.Z_int idx : ℂ) + (p : ℂ) ^ (b + q) * (dec.G_int idx : ℂ)
        = (p : ℂ) ^ b * ((p : ℂ) ^ (-(b : ℤ)) * (dec.Z_int idx : ℂ) +
            (p : ℂ) ^ q * (dec.G_int idx : ℂ)) := by
          rw [mul_add, ← mul_assoc, hb_eq, one_mul, ← mul_assoc, hbq_eq]
      _ = (p : ℂ) ^ b * (ghz2Tensor ℂ idx -
            (ghz2Tensor ℂ idx - (p : ℂ) ^ (-(b : ℤ)) * (dec.Z_int idx : ℂ) -
              (p : ℂ) ^ q * (dec.G_int idx : ℂ))) := by ring
  have hM_det_C : (cayleyHyperdet (R := ℤ) M_int : ℂ) =
      (p : ℂ) ^ (4 * b) * cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - dec.L idx) := by
    have h1 : (cayleyHyperdet (R := ℤ) M_int : ℂ) = cayleyHyperdet (fun idx => (M_int idx : ℂ)) :=
      map_cayleyHyperdet (Int.castRingHom ℂ) M_int
    rw [h1]
    simp_rw [hM_cast]
    rw [cayleyHyperdet_smul, ← pow_mul, mul_comm b 4]
  have hdist_lt : ‖((cayleyHyperdet (R := ℤ) M_int - (p : ℤ) ^ (4 * b) : ℤ) : ℂ)‖ < 1 := by
    have hsub : ((cayleyHyperdet (R := ℤ) M_int - (p : ℤ) ^ (4 * b) : ℤ) : ℂ) =
        (p : ℂ) ^ (4 * b) * (cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - dec.L idx) - 1) := by
      push_cast [hM_det_C]
      ring
    rw [hsub, norm_mul, norm_pow, Complex.norm_natCast]
    have hlt64 : 64 * ε < (p : ℝ) ^ (-(4 * (b : ℤ))) := by
      have h' : 64 * ε < 64 * ((1 / 64 : ℝ) * (p : ℝ) ^ (-(4 * (b : ℤ)))) := by linarith
      linarith
    have hprod_eq : (p : ℝ) ^ (4 * b) * (p : ℝ) ^ (-(4 * (b : ℤ))) = 1 := by
      rw [← zpow_natCast (p : ℝ) (4 * b), ← zpow_add₀ hp_pos_R.ne']
      simp
    calc (p : ℝ) ^ (4 * b) * ‖cayleyHyperdet (fun idx => ghz2Tensor ℂ idx - dec.L idx) - 1‖
        ≤ (p : ℝ) ^ (4 * b) * (64 * ε) := mul_le_mul_of_nonneg_left hnorm_sub (by positivity)
      _ < (p : ℝ) ^ (4 * b) * (p : ℝ) ^ (-(4 * (b : ℤ))) :=
          mul_lt_mul_of_pos_left hlt64 (by positivity)
      _ = 1 := hprod_eq
  have hM_det_eq : cayleyHyperdet (R := ℤ) M_int = (p : ℤ) ^ (4 * b) := by
    rw [Complex.norm_intCast] at hdist_lt
    have hnorm_int : |cayleyHyperdet (R := ℤ) M_int - (p : ℤ) ^ (4 * b)| < 1 := by
      exact_mod_cast hdist_lt
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hnorm_int)
  have hdet_Z_ne : cayleyHyperdet (R := ℤ) dec.Z_int ≠ 0 := by
    intro h0
    let N := p ^ (b + q)
    have hM_mod : ∀ idx, (M_int idx : ZMod N) = (dec.Z_int idx : ZMod N) := fun idx => by
      dsimp [M_int, N]
      push_cast
      have hN0 : ((p : ZMod (p ^ (b + q))) ^ (b + q)) = 0 := by
        exact_mod_cast ZMod.natCast_self (p ^ (b + q))
      rw [hN0, zero_mul, add_zero]
    have hdet_mod : ((cayleyHyperdet (R := ℤ) M_int : ℤ) : ZMod N) =
        ((cayleyHyperdet (R := ℤ) dec.Z_int : ℤ) : ZMod N) := by
      have hm1 := map_cayleyHyperdet (Int.castRingHom (ZMod N)) M_int
      have hm2 := map_cayleyHyperdet (Int.castRingHom (ZMod N)) dec.Z_int
      simp only [Int.coe_castRingHom] at hm1 hm2
      rw [hm1, hm2]
      simp only [hM_mod]
    rw [hM_det_eq, h0, Int.cast_zero] at hdet_mod
    have hnat : ((p ^ (4 * b) : ℕ) : ZMod N) = 0 := by simpa using hdet_mod
    have hmod0 : (p ^ (4 * b)) % N = 0 := by
      have h := congrArg ZMod.val hnat
      rw [ZMod.val_natCast, ZMod.val_zero] at h
      exact h
    have hdvd : N ∣ p ^ (4 * b) := Nat.dvd_of_mod_eq_zero hmod0
    have hle : b + q ≤ 4 * b := (Nat.pow_dvd_pow_iff_le_right dec.hp.one_lt).mp hdvd
    omega
  have hZ_det_ne : cayleyHyperdet dec.Z ≠ 0 := by
    have hZ_smul : dec.Z = fun idx => (p : ℂ) ^ (-(b : ℤ)) * (dec.Z_int idx : ℂ) := by
      ext idx; rfl
    rw [hZ_smul, cayleyHyperdet_smul]
    have hcast : cayleyHyperdet (fun idx => (dec.Z_int idx : ℂ)) = ((cayleyHyperdet dec.Z_int : ℤ) : ℂ) := by
      simpa [Int.coe_castRingHom] using (map_cayleyHyperdet (Int.castRingHom ℂ) dec.Z_int).symm
    rw [hcast]
    exact mul_ne_zero (pow_ne_zero 4 (zpow_ne_zero _ hp_ne_C)) (Int.cast_ne_zero.mpr hdet_Z_ne)
  refine ⟨hZ_det_ne, ?_, ?_, ?_, ?_⟩
  · intro hw; apply hZ_det_ne; rw [hw, cayleyHyperdet_wState]
  · rintro ⟨u, B, h⟩; apply hZ_det_ne; rw [h, cayleyHyperdet_slice_rank_one_mode0]
  · rintro ⟨v, B, h⟩; apply hZ_det_ne; rw [h, cayleyHyperdet_slice_rank_one_mode1]
  · rintro ⟨w, B, h⟩; apply hZ_det_ne; rw [h, cayleyHyperdet_slice_rank_one_mode2]

end ATG.Tier3
