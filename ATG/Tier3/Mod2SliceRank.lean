module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Valuation.LocalSubring
public import ATG.Tier2.CroftonPlacedTensors
public import ATG.Tier3.BoxBoundaryContraction

/-!
# Algebraic Mod-2 Tao Slice-Rank Rigidity (Unconditional, Zero `sys` Hypothesis)

This module proves Tao's polynomial/support slice-rank rigidity over arbitrary fields
(including characteristic `2`, `ZMod 2`) and applies it directly to integral/modular
tensor decompositions without any `CroftonSpectralSystem` vacuity quantifier:

1. `exists_mem_support_card_ge_finrank`: every linear subspace `W ⊆ (ι → K)` contains
   a vector supported on at least `finrank K W` coordinates.
2. `tao_sliceRank_ghz3_ge`: over any field `K`, any slice decomposition of `ghz3Tensor K d`
   with `a + b + c` slice-rank-1 terms satisfies `d ≤ a + b + c`.
3. `littleCW3_has_sliceDecomp_three` & `littleCW3_ne_ghz3_of_four_le`: `littleCW3 K d`
   always has slice rank `≤ 3`, hence differs from `ghz3Tensor K d` for all `d ≥ 4`.
4. `mod2_ringHom_sliceRank_ge` & `mod2_integral_sliceRank_ge`: any integral tensor `Z_int`
   congruent to `ghz3Tensor` modulo `2` (`b = 0`, `q ≥ 1`, `L = 0`) retains exact slice
   rank `≥ d` unconditionally (generalizing `mod2_cayleyHyperdet_ne_zero` to all `d`).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open ATG.Tier2

namespace ATG.Tier3

/-!
## 1. Cubic Placed Tensors & Slice-Rank Decompositions
-/

/-- Canonical indexing `(i, j, k) ↦ Fin 3 → Fin d`. -/
def idx3d {d : ℕ} (i j k : Fin d) : (x : Fin 3) → Fin d
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => k

/-- The 3-party GHZ (identity) tensor `∑_{m=0}^{d-1} eₘ ⊗ eₘ ⊗ eₘ` over any `CommRing R`. -/
def ghz3Tensor (R : Type*) [CommRing R] (d : ℕ) : PlacedTensor R (Fin 3) (fun _ => d) :=
  fun idx => if idx 0 = idx 1 ∧ idx 1 = idx 2 then 1 else 0

/-- The little Coppersmith–Winograd tensor `U_d` over any `CommRing R`. -/
def littleCW3 (R : Type*) [CommRing R] (d : ℕ) : PlacedTensor R (Fin 3) (fun _ => d) :=
  fun idx =>
    let i0 := (idx 0).val; let i1 := (idx 1).val; let i2 := (idx 2).val
    if (i0 = 0 ∧ i1 = i2 ∧ 0 < i1) ∨
       (i1 = 0 ∧ i0 = i2 ∧ 0 < i0) ∨
       (i2 = 0 ∧ i0 = i1 ∧ 0 < i0) then 1 else 0

lemma littleCW3_complex_eq (d : ℕ) : littleCW3 ℂ d = littleCW d := by
  ext idx
  unfold littleCW3 littleCW
  simp

/-- Explicit slice decomposition of a cubic `d × d × d` tensor into `a` mode-0 slices,
`b` mode-1 slices, and `c` mode-2 slices over `R`. -/
structure SliceDecomp {R : Type*} [CommRing R] {d : ℕ}
    (T : PlacedTensor R (Fin 3) (fun _ => d)) (a b c : ℕ) where
  u : Fin a → Fin d → R
  A : Fin a → Fin d → Fin d → R
  v : Fin b → Fin d → R
  B : Fin b → Fin d → Fin d → R
  w : Fin c → Fin d → R
  C : Fin c → Fin d → Fin d → R
  eq_sum : ∀ i j k : Fin d,
    T (idx3d i j k) =
      (∑ α : Fin a, u α i * A α j k) +
      (∑ β : Fin b, v β j * B β i k) +
      (∑ γ : Fin c, w γ k * C γ i j)

/-- Ring homomorphisms push slice decompositions forward cleanly. -/
def SliceDecomp.map {R S : Type*} [CommRing R] [CommRing S] {d a b c : ℕ}
    {T : PlacedTensor R (Fin 3) (fun _ => d)} (φ : R →+* S) (sd : SliceDecomp T a b c) :
    SliceDecomp (fun idx => φ (T idx)) a b c where
  u α i := φ (sd.u α i)
  A α j k := φ (sd.A α j k)
  v β j := φ (sd.v β j)
  B β i k := φ (sd.B β i k)
  w γ k := φ (sd.w γ k)
  C γ i j := φ (sd.C γ i j)
  eq_sum i j k := by
    have h := congrArg φ (sd.eq_sum i j k)
    simpa [map_add, map_sum, map_mul] using h

/-!
## 2. Tao's Support-Cardinality Lemma & Slice-Rank Lower Bound Over Arbitrary Fields
-/

/-- Every linear subspace `W ⊆ (ι → K)` over any field `K` (including `ZMod 2`) contains
a vector `f ∈ W` whose support has cardinality at least `Module.finrank K W`. -/
theorem exists_mem_support_card_ge_finrank {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (W : Submodule K (ι → K)) :
    ∃ f ∈ W, Module.finrank K W ≤ (Finset.univ.filter fun i => f i ≠ 0).card := by
  have hstep : ∀ m ≤ Module.finrank K W,
      ∃ f ∈ W, m ≤ (Finset.univ.filter fun i => f i ≠ 0).card := by
    intro m hm
    induction m with
    | zero => exact ⟨0, W.zero_mem, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨f, hfW, hfm⟩ := ih (Nat.le_of_succ_le hm)
      set S : Finset ι := Finset.univ.filter fun i => f i ≠ 0
      by_cases hsucc : m + 1 ≤ S.card
      · exact ⟨f, hfW, hsucc⟩
      · have hSlt : S.card < Module.finrank K W := by omega
        let π : ↥W →ₗ[K] ({i : ι // i ∈ S} → K) :=
          { toFun := fun x i => x.1 i.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hnot_inj : ¬ Function.Injective π := by
          intro hinj
          have hle : Module.finrank K ↥W ≤ Module.finrank K ({i : ι // i ∈ S} → K) :=
            LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_pi K, Fintype.card_coe S] at hle
          exact absurd hle (not_le.mpr hSlt)
        rw [Function.Injective] at hnot_inj
        push Not at hnot_inj
        obtain ⟨x, y, hxy_pi, hxy_ne⟩ := hnot_inj
        let g : ι → K := x.1 - y.1
        have hgW : g ∈ W := W.sub_mem x.2 y.2
        have hg_ne : g ≠ 0 := by
          intro h0
          apply hxy_ne
          exact Subtype.ext (sub_eq_zero.mp h0)
        have hnz : ∃ k₀ : ι, g k₀ ≠ 0 := by
          by_contra h
          push Not at h
          exact hg_ne (funext h)
        obtain ⟨k₀, hk₀_ne⟩ := hnz
        have hgS : ∀ i ∈ S, g i = 0 := by
          intro i hi
          have := congrFun hxy_pi ⟨i, hi⟩
          dsimp [π] at this
          exact sub_eq_zero.mpr this
        have hk₀_notS : k₀ ∉ S := fun hk₀S => hk₀_ne (hgS k₀ hk₀S)
        have hfk₀ : f k₀ = 0 := by
          by_contra hne
          exact hk₀_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        refine ⟨f + g, W.add_mem hfW hgW, ?_⟩
        have hsub : insert k₀ S ⊆ Finset.univ.filter fun i => (f + g) i ≠ 0 := by
          intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · simp [hfk₀, hk₀_ne]
          · have hfi : f i ≠ 0 := (Finset.mem_filter.mp hiS).2
            simp [hgS i hiS, hfi]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hk₀_notS] at hcard
        omega
  exact hstep (Module.finrank K W) le_rfl

/-- **Tao's Slice-Rank Theorem (Arbitrary Field `K`):**
Any slice decomposition of `ghz3Tensor K d` uses at least `d` slices (`d ≤ a + b + c`). -/
theorem tao_sliceRank_ghz3_ge {K : Type*} [Field K] {d a b c : ℕ}
    (sd : SliceDecomp (ghz3Tensor K d) a b c) : d ≤ a + b + c := by
  let Φ : (Fin d → K) →ₗ[K] (Fin c → K) :=
    { toFun := fun f γ => ∑ k : Fin d, sd.w γ k * f k
      map_add' := fun f g => by
        ext γ
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext γ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring }
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_pi K, Fintype.card_fin] at hrn
  have hrange_le : Module.finrank K ↥Φ.range ≤ c := by
    calc
      Module.finrank K ↥Φ.range ≤ Module.finrank K (Fin c → K) := Submodule.finrank_le Φ.range
      _ = c := by rw [Module.finrank_pi K, Fintype.card_fin]
  have hker_ge : d - c ≤ Module.finrank K Φ.ker := by omega
  obtain ⟨f, hf_ker, hsupp_ge⟩ := exists_mem_support_card_ge_finrank Φ.ker
  have hf_zero : ∀ γ : Fin c, ∑ k : Fin d, sd.w γ k * f k = 0 := by
    intro γ
    have := congrFun hf_ker γ
    simpa [Φ] using this
  let S : Finset (Fin d) := Finset.univ.filter fun i => f i ≠ 0
  let M : Matrix (Fin d) (Fin d) K :=
    Matrix.of fun i j => ∑ k : Fin d, ghz3Tensor K d (idx3d i j k) * f k
  have hM_diag : ∀ i j : Fin d, M i j = if i = j then f i else 0 := by
    intro i j
    dsimp [M]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp [ghz3Tensor, idx3d]
      · intro k _ hki
        have hne : (idx3d i i k 1) ≠ (idx3d i i k 2) := by simpa [idx3d] using hki.symm
        simp [ghz3Tensor, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (idx3d i j k 0) ≠ (idx3d i j k 1) := by simpa [idx3d] using hij
      simp [ghz3Tensor, hne]
  let P : Matrix {i : Fin d // i ∈ S} (Fin d) K :=
    Matrix.of fun r j => if r.1 = j then (f r.1)⁻¹ else 0
  let Q : Matrix (Fin d) {i : Fin d // i ∈ S} K :=
    Matrix.of fun i col => if i = col.1 then 1 else 0
  have hPMQ : P * M * Q = 1 := by
    ext r col
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hrow : ∀ x : Fin d,
        (∑ y : Fin d, P r y * M y x) = if r.1 = x then 1 else 0 := by
      intro x
      rw [Finset.sum_eq_single r.1]
      · simp only [P, Matrix.of_apply, ↓reduceIte, hM_diag]
        by_cases hrx : r.1 = x
        · have hfnz : f r.1 ≠ 0 := (Finset.mem_filter.mp r.2).2
          rw [← hrx, ite_eq_left rfl, inv_mul_cancel₀ hfnz, ite_eq_left rfl]
        · simp [hrx]
      · intro y _ hyr
        simp [P, hyr.symm]
      · intro hr; exact absurd (Finset.mem_univ r.1) hr
    simp_rw [hrow]
    rw [Finset.sum_eq_single col.1]
    · simp only [Q, Matrix.of_apply, ↓reduceIte, mul_one]
      by_cases hrc : r = col
      · subst hrc; simp
      · have hne : r.1 ≠ col.1 := fun h => hrc (Subtype.ext h)
        simp [hrc, hne]
    · intro x _ hxc
      simp [Q, hxc]
    · intro hc; exact absurd (Finset.mem_univ col.1) hc
  have hS_le_rank : S.card ≤ M.rank := by
    have h1 : (1 : Matrix {i : Fin d // i ∈ S} {i : Fin d // i ∈ S} K).rank = S.card := by
      rw [Matrix.rank_one, Fintype.card_coe]
    have hr1 : (P * M * Q).rank ≤ (P * M).rank := Matrix.rank_mul_le_left (P * M) Q
    have hr2 : (P * M).rank ≤ M.rank := Matrix.rank_mul_le_right P M
    rw [hPMQ, h1] at hr1
    omega
  let L : Matrix (Fin d) (Fin (a + b)) K :=
    Matrix.of fun i t =>
      if h : t.val < a then sd.u ⟨t.val, h⟩ i
      else ∑ k : Fin d, sd.B ⟨t.val - a, by omega⟩ i k * f k
  let R : Matrix (Fin (a + b)) (Fin d) K :=
    Matrix.of fun t j =>
      if h : t.val < a then ∑ k : Fin d, sd.A ⟨t.val, h⟩ j k * f k
      else sd.v ⟨t.val - a, by omega⟩ j
  have hMLR : M = L * R := by
    ext i j
    dsimp [M]
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    have hA : (∑ α : Fin a, L i (Fin.castAdd b α) * R (Fin.castAdd b α) j) =
        ∑ α : Fin a, ∑ k : Fin d, (sd.u α i * sd.A α j k) * f k := by
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [L, R, Matrix.of_apply, Fin.val_castAdd, dite_eq_left α.isLt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hB : (∑ β : Fin b, L i (Fin.natAdd a β) * R (Fin.natAdd a β) j) =
        ∑ β : Fin b, ∑ k : Fin d, (sd.v β j * sd.B β i k) * f k := by
      refine Finset.sum_congr rfl fun β _ => ?_
      have hnot : ¬ a + β.val < a := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [L, R, Matrix.of_apply, Fin.val_natAdd, dite_eq_right hnot]
      have hβ : (⟨a + β.val - a, by omega⟩ : Fin b) = β := by
        ext; exact Nat.add_sub_cancel_left _ _
      rw [hβ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hA, hB]
    have hM_expand : (∑ k : Fin d, ghz3Tensor K d (idx3d i j k) * f k) =
        (∑ k : Fin d, (∑ α : Fin a, sd.u α i * sd.A α j k) * f k) +
        (∑ k : Fin d, (∑ β : Fin b, sd.v β j * sd.B β i k) * f k) +
        (∑ k : Fin d, (∑ γ : Fin c, sd.w γ k * sd.C γ i j) * f k) := by
      simp_rw [sd.eq_sum, add_mul, Finset.sum_add_distrib]
    have hC_zero : (∑ k : Fin d, (∑ γ : Fin c, sd.w γ k * sd.C γ i j) * f k) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun γ _ => ?_
      have hpull : (∑ k : Fin d, sd.w γ k * sd.C γ i j * f k) =
          sd.C γ i j * ∑ k : Fin d, sd.w γ k * f k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hpull, hf_zero γ, mul_zero]
    rw [hM_expand, hC_zero, add_zero]
    congr 1
    · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have hrank_le : M.rank ≤ a + b := by
    rw [hMLR]
    exact le_trans (Matrix.rank_mul_le_left L R) (Matrix.rank_le_width L)
  have hS_eq : (Finset.univ.filter fun i => f i ≠ 0).card = S.card := rfl
  omega

/-!
## 3. Exactness, Unconditional `littleCW` Separation, and Mod-2 Rigidity
-/

/-- Explicit `d`-slice decomposition showing `ghz3Tensor R d` has slice rank `≤ d`. -/
def ghz3_has_sliceDecomp (R : Type*) [CommRing R] (d : ℕ) :
    SliceDecomp (ghz3Tensor R d) d 0 0 where
  u α i := if i = α then 1 else 0
  A α j k := if j = α ∧ k = α then 1 else 0
  v := fun x => Fin.elim0 x
  B := fun x => Fin.elim0 x
  w := fun x => Fin.elim0 x
  C := fun x => Fin.elim0 x
  eq_sum i j k := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    by_cases h : i = j ∧ j = k
    · rcases h with ⟨rfl, rfl⟩
      simp only [ghz3Tensor, idx3d, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro α _ hα; simp [hα.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have hg : ghz3Tensor R d (idx3d i j k) = 0 := by
        simp [ghz3Tensor, idx3d, h]
      rw [hg]
      refine (Finset.sum_eq_zero fun α _ => ?_).symm
      by_cases hi : i = α
      · subst hi
        have hjk : ¬ (j = i ∧ k = i) := fun ⟨hj, hk⟩ => h ⟨hj.symm, hj.trans hk.symm⟩
        simp [hjk]
      · simp [hi]

/-- Explicit `3`-slice decomposition showing `littleCW3 R d` has slice rank `≤ 3` for all `d`. -/
def littleCW3_has_sliceDecomp_three (R : Type*) [CommRing R] (d : ℕ) :
    SliceDecomp (littleCW3 R d) 1 1 1 where
  u _ i := if i.val = 0 then 1 else 0
  A _ j k := if j = k ∧ 0 < j.val then 1 else 0
  v _ j := if j.val = 0 then 1 else 0
  B _ i k := if i = k ∧ 0 < i.val then 1 else 0
  w _ k := if k.val = 0 then 1 else 0
  C _ i j := if i = j ∧ 0 < i.val then 1 else 0
  eq_sum i j k := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    unfold littleCW3
    dsimp [idx3d]
    by_cases c0 : i.val = 0 ∧ j.val = k.val ∧ 0 < j.val <;>
      by_cases c1 : j.val = 0 ∧ i.val = k.val ∧ 0 < i.val <;>
      by_cases c2 : k.val = 0 ∧ i.val = j.val ∧ 0 < i.val
    all_goals
      try (rcases c0 with ⟨h0a, h0b, h0c⟩)
      try (rcases c1 with ⟨h1a, h1b, h1c⟩)
      try (rcases c2 with ⟨h2a, h2b, h2c⟩)
      try omega
    · simp only [h0a, Fin.ext_iff.mpr h0b, ↓reduceIte]
      have hj0 : j.val ≠ 0 := by omega
      have hk0 : k.val ≠ 0 := by omega
      simp [hk0]
    · simp only [h1a, Fin.ext_iff.mpr h1b, ↓reduceIte]
      have hi0 : i.val ≠ 0 := by omega
      have hk0 : k.val ≠ 0 := by omega
      simp [hk0]
    · simp only [h2a, Fin.ext_iff.mpr h2b, ↓reduceIte]
      have hi0 : i.val ≠ 0 := by omega
      have hj0 : j.val ≠ 0 := by omega
      simp [hj0]
    · have hn0 : ¬ (i.val = 0 ∧ j = k ∧ 0 < j.val) := fun ⟨ha, hb, hc⟩ =>
        c0 ⟨ha, congrArg Fin.val hb, hc⟩
      have hn1 : ¬ (j.val = 0 ∧ i = k ∧ 0 < i.val) := fun ⟨ha, hb, hc⟩ =>
        c1 ⟨ha, congrArg Fin.val hb, hc⟩
      have hn2 : ¬ (k.val = 0 ∧ i = j ∧ 0 < i.val) := fun ⟨ha, hb, hc⟩ =>
        c2 ⟨ha, congrArg Fin.val hb, hc⟩
      have hL : ¬ ((i.val = 0 ∧ j.val = k.val ∧ 0 < j.val) ∨
          (j.val = 0 ∧ i.val = k.val ∧ 0 < i.val) ∨
          (k.val = 0 ∧ i.val = j.val ∧ 0 < i.val)) := by
        tauto
      rw [ite_eq_right hL]
      have f0 : (if i.val = 0 then (1 : R) else 0) * (if j = k ∧ 0 < j.val then 1 else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hn0
        · simp
        · simp
        · simp
      have f1 : (if j.val = 0 then (1 : R) else 0) * (if i = k ∧ 0 < i.val then 1 else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hn1
        · simp
        · simp
        · simp
      have f2 : (if k.val = 0 then (1 : R) else 0) * (if i = j ∧ 0 < i.val then 1 else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hn2
        · simp
        · simp
        · simp
      rw [f0, f1, f2, add_zero, add_zero]

/-- Unconditional slice-rank separation: for any field `K` and `d ≥ 4`, `littleCW3 K d ≠ ghz3Tensor K d`. -/
theorem littleCW3_ne_ghz3_of_four_le {K : Type*} [Field K] {d : ℕ} (hd : 4 ≤ d) :
    littleCW3 K d ≠ ghz3Tensor K d := by
  intro heq
  have hle : d ≤ 1 + 1 + 1 :=
    tao_sliceRank_ghz3_ge (heq ▸ littleCW3_has_sliceDecomp_three K d)
  omega

/-- **Mod-2 Ring-Homomorphism Slice-Rank Rigidity:**
If a tensor `T` over any commutative ring `R` reduces via a ring homomorphism `φ : R →+* ZMod 2`
to `ghz3Tensor (ZMod 2) d`, then `T` itself has slice rank `≥ d` over `R`. -/
theorem mod2_ringHom_sliceRank_ge {R : Type*} [CommRing R] {d a b c : ℕ}
    (φ : R →+* ZMod 2) (T : PlacedTensor R (Fin 3) (fun _ => d))
    (hmod : ∀ idx, φ (T idx) = ghz3Tensor (ZMod 2) d idx)
    (sd : SliceDecomp T a b c) : d ≤ a + b + c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfn : (fun idx => φ (T idx)) = ghz3Tensor (ZMod 2) d := funext hmod
  exact tao_sliceRank_ghz3_ge (hfn ▸ sd.map φ)

/-- **Unconditional (No `sys`) Mod-2 Integral Slice-Rank Rigidity:**
For any `b = 0`, `q ≥ 1`, `L = 0` decomposition `ghz3Tensor ℂ d = Z + 2^q G_int`,
no integral slice decomposition of `dec.Z_int` can use fewer than `d` slices, and in
particular `dec.Z ≠ littleCW d` for every `d ≥ 4` — regardless of `‖G‖_F`. -/
theorem mod2_integral_sliceRank_ge (d q : ℕ)
    (dec : TwoErrorDecomp (ghz3Tensor ℂ d) 0 q) (hL : dec.L = 0) :
    (∀ a b c, Nonempty (SliceDecomp dec.Z_int a b c) → d ≤ a + b + c) ∧
    (4 ≤ d → dec.Z ≠ littleCW d) := by
  have hZ_eq_int : ∀ idx, dec.Z_int idx = ghz3Tensor ℤ d idx - (2 : ℤ) ^ q * dec.G_int idx := by
    intro idx
    have hLidx := congrFun hL idx
    simp only [TwoErrorDecomp.L, TwoErrorDecomp.Z, TwoErrorDecomp.G, Pi.zero_apply,
      CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul] at hLidx
    have hY_cast : ghz3Tensor ℂ d idx = (ghz3Tensor ℤ d idx : ℂ) := by
      simp [ghz3Tensor]
    rw [hY_cast] at hLidx
    have hC : (dec.Z_int idx : ℂ) = ((ghz3Tensor ℤ d idx - (2 : ℤ) ^ q * dec.G_int idx : ℤ) : ℂ) := by
      push_cast
      linear_combination -hLidx
    exact Int.cast_injective hC
  have hmod : ∀ idx, (Int.castRingHom (ZMod 2)) (dec.Z_int idx) = ghz3Tensor (ZMod 2) d idx := by
    intro idx
    have h1 := congrArg (Int.castRingHom (ZMod 2)) (hZ_eq_int idx)
    have h2 : (((2 : ℤ) ^ q : ℤ) : ZMod 2) = 0 := by
      push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_pow dec.hq_pos.ne']
    have hghz : (ghz3Tensor ℤ d idx : ZMod 2) = ghz3Tensor (ZMod 2) d idx := by
      simp [ghz3Tensor]
    simpa [Int.coe_castRingHom, h2, hghz] using h1
  have hsr : ∀ a b c, Nonempty (SliceDecomp dec.Z_int a b c) → d ≤ a + b + c := by
    rintro a b c ⟨sd⟩
    exact mod2_ringHom_sliceRank_ge (Int.castRingHom (ZMod 2)) dec.Z_int hmod sd
  refine ⟨hsr, ?_⟩
  intro hd4 hZ_cw
  have hZ_int_cw : dec.Z_int = littleCW3 ℤ d := by
    ext idx
    have hi := congrFun hZ_cw idx
    simp only [TwoErrorDecomp.Z, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul] at hi
    rw [← littleCW3_complex_eq] at hi
    have hcw_cast : littleCW3 ℂ d idx = (littleCW3 ℤ d idx : ℂ) := by
      simp [littleCW3]
    rw [hcw_cast] at hi
    exact Int.cast_injective hi
  have hle : d ≤ 1 + 1 + 1 :=
    hsr 1 1 1 ⟨hZ_int_cw ▸ littleCW3_has_sliceDecomp_three ℤ d⟩
  omega

/-!
## 4. Full Characteristic-0 Field (`ℚ` & `ℂ`) Mod-2 Slice-Rank Rigidity
-/

/-- By Chevalley's extension theorem (`Ideal.image_subset_nonunits_valuationSubring`),
every field `K` of characteristic zero admits a valuation subring `O ⊆ K` in whose maximal
ideal `2` lies (so the residue field `O ⧸ maximalIdeal O` has characteristic `2`). -/
theorem exists_valuationSubring_two_mem_maximalIdeal (K : Type*) [Field K] [CharZero K] :
    ∃ O : ValuationSubring K, (2 : O) ∈ IsLocalRing.maximalIdeal O := by
  let A : Subring K := (Int.castRingHom K).range
  let twoA : A := ⟨2, ⟨2, by simp⟩⟩
  let I : Ideal A := Ideal.span ({twoA} : Set A)
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    dsimp only [I] at h1
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨n, hn⟩
    obtain ⟨k, hk⟩ := n.2
    have hval := congrArg Subtype.val hn
    change (1 : K) = (2 : K) * (n : K) at hval
    rw [← hk] at hval
    have hK : ((1 : ℤ) : K) = ((2 * k : ℤ) : K) := by
      simpa [Int.coe_castRingHom] using hval
    have hZ : (1 : ℤ) = 2 * k := Int.cast_injective hK
    omega
  obtain ⟨O, _, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨O, ?_⟩
  have h2_mem : (2 : K) ∈ (O.nonunits : Set K) :=
    hsub ⟨twoA, Ideal.subset_span rfl, rfl⟩
  rw [← O.image_maximalIdeal] at h2_mem
  rcases h2_mem with ⟨y, hy_max, hy_val⟩
  have hy_eq : (2 : O) = y := Subtype.ext hy_val.symm
  rw [hy_eq]
  exact hy_max

private lemma exists_valuation_dom {K : Type*} [Field K] (O : ValuationSubring K)
    {ι : Type*} [DecidableEq ι] (T : Finset ι) (hT : T.Nonempty) (g : ι → K)
    (hg : ∀ i ∈ T, g i ≠ 0) :
    ∃ k₀ ∈ T, ∀ i ∈ T, (g k₀)⁻¹ * g i ∈ O := by
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨k, hk_mem, hk_dom⟩ :=
        ih hs (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      have hgk : g k ≠ 0 := hg k (Finset.mem_insert_of_mem hk_mem)
      have hga : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
      rcases O.mem_or_inv_mem ((g k)⁻¹ * g a) with hka | hak
      · refine ⟨k, Finset.mem_insert_of_mem hk_mem, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hka
        · exact hk_dom i his
      · have hak' : (g a)⁻¹ * g k ∈ O := by
          simpa [mul_inv_rev, inv_inv] using hak
        refine ⟨a, Finset.mem_insert_self a s, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp [inv_mul_cancel₀ hga, O.one_mem]
        · have heq : (g a)⁻¹ * g i = ((g a)⁻¹ * g k) * ((g k)⁻¹ * g i) := by
            field_simp [hga, hgk]
          rw [heq]
          exact mul_mem hak' (hk_dom i his)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hga : g a ≠ 0 := hg a (Finset.mem_insert_self a ∅)
      refine ⟨a, Finset.mem_insert_self a ∅, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [inv_mul_cancel₀ hga, O.one_mem]
      · exact absurd his (Finset.notMem_empty i)

/-- Every linear subspace `W ⊆ (ι → K)` contains an `O`-integral vector `f : ι → O`
whose residue-field support modulo `IsLocalRing.maximalIdeal O` has cardinality at least
`Module.finrank K W`. -/
theorem exists_valSubring_mem_residue_support_ge_finrank {K : Type*} [Field K]
    (O : ValuationSubring K) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule K (ι → K)) :
    ∃ f : ι → O, (fun i => (f i : K)) ∈ W ∧
      Module.finrank K W ≤
        (Finset.univ.filter fun i =>
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (f i) ≠ 0).card := by
  let m := IsLocalRing.maximalIdeal O
  let : Field (O ⧸ m) := Ideal.Quotient.field m
  let π : O →+* (O ⧸ m) := Ideal.Quotient.mk m
  have hstep : ∀ n ≤ Module.finrank K W,
      ∃ f : ι → O, (fun i => (f i : K)) ∈ W ∧
        n ≤ (Finset.univ.filter fun i => π (f i) ≠ 0).card := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨0, ?_, Nat.zero_le _⟩
      convert W.zero_mem
    | succ n ih =>
      obtain ⟨f, hfW, hfn⟩ := ih (Nat.le_of_succ_le hn)
      set S : Finset ι := Finset.univ.filter fun i => π (f i) ≠ 0
      by_cases hsucc : n + 1 ≤ S.card
      · exact ⟨f, hfW, hsucc⟩
      · have hSlt : S.card < Module.finrank K W := by omega
        let pr : ↥W →ₗ[K] ({i : ι // i ∈ S} → K) :=
          { toFun := fun x i => x.1 i.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hnot_inj : ¬ Function.Injective pr := by
          intro hinj
          have hle : Module.finrank K ↥W ≤ Module.finrank K ({i : ι // i ∈ S} → K) :=
            LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_pi K, Fintype.card_coe S] at hle
          exact absurd hle (not_le.mpr hSlt)
        rw [Function.Injective] at hnot_inj
        push Not at hnot_inj
        obtain ⟨x, y, hxy_pr, hxy_ne⟩ := hnot_inj
        let g₀ : ι → K := x.1 - y.1
        have hg₀W : g₀ ∈ W := W.sub_mem x.2 y.2
        have hg₀_ne : g₀ ≠ 0 := fun h0 => hxy_ne (Subtype.ext (sub_eq_zero.mp h0))
        have hg₀S : ∀ i ∈ S, g₀ i = 0 := by
          intro i hi
          have := congrFun hxy_pr ⟨i, hi⟩
          dsimp [pr] at this
          exact sub_eq_zero.mpr this
        let T : Finset ι := Finset.univ.filter fun i => g₀ i ≠ 0
        have hT : T.Nonempty := by
          by_contra hTe
          rw [Finset.not_nonempty_iff_eq_empty] at hTe
          apply hg₀_ne
          ext i
          by_contra hi
          have : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [hTe] at this
          exact Finset.notMem_empty i this
        obtain ⟨k₀, hk₀T, hk₀_dom⟩ :=
          exists_valuation_dom O T hT g₀ (fun i hi => (Finset.mem_filter.mp hi).2)
        have hgk₀_ne : g₀ k₀ ≠ 0 := (Finset.mem_filter.mp hk₀T).2
        have hg_memO : ∀ i : ι, (g₀ k₀)⁻¹ * g₀ i ∈ O := by
          intro i
          by_cases hiT : i ∈ T
          · exact hk₀_dom i hiT
          · have hi0 : g₀ i = 0 := by
              by_contra hne
              exact hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            simp [hi0, O.zero_mem]
        let g : ι → O := fun i => ⟨(g₀ k₀)⁻¹ * g₀ i, hg_memO i⟩
        have hgW : (fun i => (g i : K)) ∈ W := by
          have heq : (fun i => (g i : K)) = (g₀ k₀)⁻¹ • g₀ := by
            ext i
            rfl
          rw [heq]
          exact W.smul_mem _ hg₀W
        have hgS : ∀ i ∈ S, g i = 0 := by
          intro i hi
          apply Subtype.ext
          simp [g, hg₀S i hi]
        have hgk₀ : g k₀ = 1 := by
          apply Subtype.ext
          simp [g, inv_mul_cancel₀ hgk₀_ne]
        have hk₀_notS : k₀ ∉ S := fun hk₀S => hgk₀_ne (hg₀S k₀ hk₀S)
        have hπfk₀ : π (f k₀) = 0 := by
          by_contra hne
          exact hk₀_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hne⟩)
        refine ⟨f + g, W.add_mem hfW hgW, ?_⟩
        have hsub : insert k₀ S ⊆ Finset.univ.filter fun i => π ((f + g) i) ≠ 0 := by
          intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · simp [Pi.add_apply, map_add, hπfk₀, hgk₀]
          · have hfi : π (f i) ≠ 0 := (Finset.mem_filter.mp hiS).2
            simp [Pi.add_apply, hgS i hiS, hfi]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hk₀_notS] at hcard
        omega
  exact hstep (Module.finrank K W) le_rfl

/-- **Characteristic-0 Mod-2 Slice-Rank Rigidity:**
Over any field `K` of characteristic `0` (such as `ℚ` or `ℂ`), if an integer tensor `T_int`
satisfies `T_int ≡ ghz3Tensor (mod 2)`, then NO slice decomposition of `(T_int : K)` over `K`
— even allowing denominators `2^m` or arbitrary irrational/complex cancellations — can use
fewer than `d` slices (`d ≤ a + b + c`). -/
theorem mod2_charZero_field_sliceRank_ge (K : Type*) [Field K] [CharZero K]
    {d a b c : ℕ} (T_int : PlacedTensor ℤ (Fin 3) (fun _ => d))
    (hmod : ∀ idx, (T_int idx : ZMod 2) = ghz3Tensor (ZMod 2) d idx)
    (sd : SliceDecomp (fun idx => (T_int idx : K)) a b c) : d ≤ a + b + c := by
  obtain ⟨O, h2m⟩ := exists_valuationSubring_two_mem_maximalIdeal K
  let m := IsLocalRing.maximalIdeal O
  let : Field (O ⧸ m) := Ideal.Quotient.field m
  let π : O →+* (O ⧸ m) := Ideal.Quotient.mk m
  have hπ2 : π (2 : O) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2m
  have hπT : ∀ idx, π (T_int idx : O) =
      if idx 0 = idx 1 ∧ idx 1 = idx 2 then (1 : O ⧸ m) else 0 := by
    intro idx
    have hdiff0 : ((T_int idx - ghz3Tensor ℤ d idx : ℤ) : ZMod 2) = 0 := by
      have hghz : (ghz3Tensor ℤ d idx : ZMod 2) = ghz3Tensor (ZMod 2) d idx := by
        simp [ghz3Tensor]
      simp [Int.cast_sub, hmod idx, hghz]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hdiff0
    have hO : (T_int idx : O) - (ghz3Tensor ℤ d idx : O) = (2 : O) * (t : O) := by
      exact_mod_cast ht
    have hπdiff := congrArg π hO
    rw [map_sub, map_mul, hπ2, zero_mul, sub_eq_zero] at hπdiff
    rw [hπdiff]
    dsimp [ghz3Tensor]
    split_ifs <;> simp
  let Φ : (Fin d → K) →ₗ[K] (Fin c → K) :=
    { toFun := fun f γ => ∑ k : Fin d, sd.w γ k * f k
      map_add' := fun f g => by ext γ; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext γ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring }
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_pi K, Fintype.card_fin] at hrn
  have hrange_le : Module.finrank K ↥Φ.range ≤ c := by
    calc
      Module.finrank K ↥Φ.range ≤ Module.finrank K (Fin c → K) := Submodule.finrank_le Φ.range
      _ = c := by rw [Module.finrank_pi K, Fintype.card_fin]
  have hker_ge : d - c ≤ Module.finrank K Φ.ker := by omega
  obtain ⟨f, hf_ker, hsupp_ge⟩ := exists_valSubring_mem_residue_support_ge_finrank O Φ.ker
  have hf_zero : ∀ γ : Fin c, ∑ k : Fin d, sd.w γ k * (f k : K) = 0 := by
    intro γ
    have := congrFun hf_ker γ
    simpa [Φ] using this
  let S : Finset (Fin d) := Finset.univ.filter fun i => π (f i) ≠ 0
  let M_O : Matrix (Fin d) (Fin d) O :=
    Matrix.of fun i j => ∑ k : Fin d, (T_int (idx3d i j k) : O) * f k
  let M_S : Matrix {i : Fin d // i ∈ S} {i : Fin d // i ∈ S} O :=
    Matrix.of fun r col => M_O r.1 col.1
  have hMS_map : M_S.map π = Matrix.diagonal fun r : {i : Fin d // i ∈ S} => π (f r.1) := by
    ext r col
    simp only [Matrix.map_apply, M_S, M_O, Matrix.of_apply, map_sum, map_mul, hπT,
      Matrix.diagonal_apply]
    by_cases hrc : r = col
    · subst hrc
      rw [ite_eq_left rfl, Finset.sum_eq_single r.1]
      · simp [idx3d]
      · intro k _ hkr
        have hne : (idx3d r.1 r.1 k 1) ≠ (idx3d r.1 r.1 k 2) := by simpa [idx3d] using hkr.symm
        simp [hne]
      · intro hr; exact absurd (Finset.mem_univ r.1) hr
    · have hne_val : r.1 ≠ col.1 := fun h => hrc (Subtype.ext h)
      rw [ite_eq_right hrc]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne01 : (idx3d r.1 col.1 k 0) ≠ (idx3d r.1 col.1 k 1) := by simpa [idx3d] using hne_val
      simp [hne01]
  have hdet_O : M_S.det ≠ 0 := by
    intro h0
    have hπdet : π M_S.det = (M_S.map π).det := RingHom.map_det π M_S
    rw [h0, map_zero, hMS_map, Matrix.det_diagonal] at hπdet
    have hprod_ne : (∏ r : {i : Fin d // i ∈ S}, π (f r.1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => (Finset.mem_filter.mp r.2).2
    exact hprod_ne hπdet.symm
  let M_K : Matrix (Fin d) (Fin d) K := M_O.map O.subtype
  let M_SK : Matrix {i : Fin d // i ∈ S} {i : Fin d // i ∈ S} K := M_S.map O.subtype
  have hdet_K : M_SK.det ≠ 0 := by
    have hEq : M_SK.det = O.subtype M_S.det := (RingHom.map_det O.subtype M_S).symm
    rw [hEq]
    exact fun h0 => hdet_O (O.subtype_injective (by simpa using h0))
  have hS_le_SK : S.card ≤ M_SK.rank := by
    have hinv : M_SK⁻¹ * M_SK = 1 := Matrix.nonsing_inv_mul M_SK (isUnit_iff_ne_zero.mpr hdet_K)
    have h1 : (1 : Matrix {i : Fin d // i ∈ S} {i : Fin d // i ∈ S} K).rank = S.card := by
      rw [Matrix.rank_one, Fintype.card_coe]
    have hr := Matrix.rank_mul_le_right M_SK⁻¹ M_SK
    rw [hinv, h1] at hr
    exact hr
  let P : Matrix {i : Fin d // i ∈ S} (Fin d) K :=
    Matrix.of fun r j => if r.1 = j then 1 else 0
  let Q : Matrix (Fin d) {i : Fin d // i ∈ S} K :=
    Matrix.of fun i col => if i = col.1 then 1 else 0
  have hPMQ : P * M_K * Q = M_SK := by
    ext r col
    simp only [Matrix.mul_apply, P, Q, M_SK, M_S, Matrix.map_apply, Matrix.of_apply]
    have hrow : ∀ x : Fin d, (∑ y : Fin d, (if r.1 = y then (1 : K) else 0) * M_K y x) =
        M_K r.1 x := by
      intro x
      rw [Finset.sum_eq_single r.1]
      · simp
      · intro y _ hyr; simp [hyr.symm]
      · intro hr; exact absurd (Finset.mem_univ r.1) hr
    simp_rw [hrow]
    rw [Finset.sum_eq_single col.1]
    · simp [M_K]
    · intro x _ hxc; simp [hxc]
    · intro hc; exact absurd (Finset.mem_univ col.1) hc
  have hSK_le_K : M_SK.rank ≤ M_K.rank := by
    rw [← hPMQ]
    exact le_trans (Matrix.rank_mul_le_left (P * M_K) Q) (Matrix.rank_mul_le_right P M_K)
  let L : Matrix (Fin d) (Fin (a + b)) K :=
    Matrix.of fun i t =>
      if h : t.val < a then sd.u ⟨t.val, h⟩ i
      else ∑ k : Fin d, sd.B ⟨t.val - a, by omega⟩ i k * (f k : K)
  let R : Matrix (Fin (a + b)) (Fin d) K :=
    Matrix.of fun t j =>
      if h : t.val < a then ∑ k : Fin d, sd.A ⟨t.val, h⟩ j k * (f k : K)
      else sd.v ⟨t.val - a, by omega⟩ j
  have hMK_eq : ∀ i j : Fin d, M_K i j = ∑ k : Fin d, (T_int (idx3d i j k) : K) * (f k : K) := by
    intro i j
    simp [M_K, M_O, ValuationSubring.coe_subtype]
  have hMLR : M_K = L * R := by
    ext i j
    rw [hMK_eq, Matrix.mul_apply, Fin.sum_univ_add]
    have hA : (∑ α : Fin a, L i (Fin.castAdd b α) * R (Fin.castAdd b α) j) =
        ∑ α : Fin a, ∑ k : Fin d, (sd.u α i * sd.A α j k) * (f k : K) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [L, R, Matrix.of_apply, Fin.val_castAdd, dite_eq_left α.isLt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hB : (∑ β : Fin b, L i (Fin.natAdd a β) * R (Fin.natAdd a β) j) =
        ∑ β : Fin b, ∑ k : Fin d, (sd.v β j * sd.B β i k) * (f k : K) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      have hnot : ¬ a + β.val < a := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [L, R, Matrix.of_apply, Fin.val_natAdd, dite_eq_right hnot]
      have hβ : (⟨a + β.val - a, by omega⟩ : Fin b) = β := by
        ext; exact Nat.add_sub_cancel_left _ _
      rw [hβ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hA, hB]
    have hM_expand : (∑ k : Fin d, (T_int (idx3d i j k) : K) * (f k : K)) =
        (∑ k : Fin d, (∑ α : Fin a, sd.u α i * sd.A α j k) * (f k : K)) +
        (∑ k : Fin d, (∑ β : Fin b, sd.v β j * sd.B β i k) * (f k : K)) +
        (∑ k : Fin d, (∑ γ : Fin c, sd.w γ k * sd.C γ i j) * (f k : K)) := by
      simp_rw [sd.eq_sum, add_mul, Finset.sum_add_distrib]
    have hC_zero : (∑ k : Fin d, (∑ γ : Fin c, sd.w γ k * sd.C γ i j) * (f k : K)) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun γ _ => ?_
      have hpull : (∑ k : Fin d, sd.w γ k * sd.C γ i j * (f k : K)) =
          sd.C γ i j * ∑ k : Fin d, sd.w γ k * (f k : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hpull, hf_zero γ, mul_zero]
    rw [hM_expand, hC_zero, add_zero]
    congr 1
    · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have hrank_le : M_K.rank ≤ a + b := by
    rw [hMLR]
    exact le_trans (Matrix.rank_mul_le_left L R) (Matrix.rank_le_width L)
  have hS_eq : (Finset.univ.filter fun i => Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (f i) ≠ 0).card = S.card := rfl
  omega

/-- Local linear restrictions `PlacedTensor.restrict f` preserve slice-rank decompositions. -/
def SliceDecomp.restrict {R : Type*} [CommRing R] {d a b c : ℕ}
    {T : PlacedTensor R (Fin 3) (fun _ => d)}
    (f : ∀ _x : Fin 3, Matrix (Fin d) (Fin d) R)
    (sd : SliceDecomp T a b c) :
    SliceDecomp (PlacedTensor.restrict f T) a b c where
  u α i := ∑ i' : Fin d, f 0 i i' * sd.u α i'
  A α j k := ∑ j' : Fin d, ∑ k' : Fin d, f 1 j j' * f 2 k k' * sd.A α j' k'
  v β j := ∑ j' : Fin d, f 1 j j' * sd.v β j'
  B β i k := ∑ i' : Fin d, ∑ k' : Fin d, f 0 i i' * f 2 k k' * sd.B β i' k'
  w γ k := ∑ k' : Fin d, f 2 k k' * sd.w γ k'
  C γ i j := ∑ i' : Fin d, ∑ j' : Fin d, f 0 i i' * f 1 j j' * sd.C γ i' j'
  eq_sum i j k := by
    let e3 : ((x : Fin 3) → Fin d) ≃ Fin d × Fin d × Fin d :=
      { toFun := fun p => (p 0, p 1, p 2)
        invFun := fun t => idx3d t.1 t.2.1 t.2.2
        left_inv := fun p => by ext x; fin_cases x <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    unfold PlacedTensor.restrict
    rw [Fintype.sum_equiv e3 _ (fun t =>
      (f 0 i t.1 * f 1 j t.2.1 * f 2 k t.2.2) * T (idx3d t.1 t.2.1 t.2.2))]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, sd.eq_sum, mul_add, Finset.sum_add_distrib]
      have hpull4 : ∀ {m : ℕ} (g : Fin m → Fin d → Fin d → Fin d → R),
          (∑ i' : Fin d, ∑ j' : Fin d, ∑ k' : Fin d, ∑ t : Fin m, g t i' j' k') =
            ∑ t : Fin m, ∑ i' : Fin d, ∑ j' : Fin d, ∑ k' : Fin d, g t i' j' k' := by
        intro m g
        conv_lhs =>
          arg 2; ext i'
          arg 2; ext j'
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext i'
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      have hU : (∑ i' : Fin d, ∑ j' : Fin d, ∑ k' : Fin d,
            (f 0 i i' * f 1 j j' * f 2 k k') * ∑ α : Fin a, sd.u α i' * sd.A α j' k') =
          ∑ α : Fin a, (∑ i' : Fin d, f 0 i i' * sd.u α i') *
            (∑ j' : Fin d, ∑ k' : Fin d, f 1 j j' * f 2 k k' * sd.A α j' k') := by
        conv_lhs =>
          arg 2; ext i'; arg 2; ext j'; arg 2; ext k'
          rw [Finset.mul_sum]
        rw [hpull4]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        ring
      have hV : (∑ i' : Fin d, ∑ j' : Fin d, ∑ k' : Fin d,
            (f 0 i i' * f 1 j j' * f 2 k k') * ∑ β : Fin b, sd.v β j' * sd.B β i' k') =
          ∑ β : Fin b, (∑ j' : Fin d, f 1 j j' * sd.v β j') *
            (∑ i' : Fin d, ∑ k' : Fin d, f 0 i i' * f 2 k k' * sd.B β i' k') := by
        conv_lhs =>
          arg 2; ext i'; arg 2; ext j'; arg 2; ext k'
          rw [Finset.mul_sum]
        rw [hpull4]
        refine Finset.sum_congr rfl fun β _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        ring
      have hW : (∑ i' : Fin d, ∑ j' : Fin d, ∑ k' : Fin d,
            (f 0 i i' * f 1 j j' * f 2 k k') * ∑ γ : Fin c, sd.w γ k' * sd.C γ i' j') =
          ∑ γ : Fin c, (∑ k' : Fin d, f 2 k k' * sd.w γ k') *
            (∑ i' : Fin d, ∑ j' : Fin d, f 0 i i' * f 1 j j' * sd.C γ i' j') := by
        conv_lhs =>
          arg 2; ext i'; arg 2; ext j'; arg 2; ext k'
          rw [Finset.mul_sum]
        rw [hpull4]
        refine Finset.sum_congr rfl fun γ _ => ?_
        conv_lhs =>
          arg 2; ext i'
          rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        ring
      rw [hU, hV, hW]
    · intro p
      have hinv : e3.symm (e3 p) = p := e3.symm_apply_apply p
      rw [Fin.prod_univ_three]
      simp only [e3, Equiv.coe_fn_mk, idx3d]
      congr 2
      exact hinv.symm

private lemma twoErrorDecomp_mod2_congr {d q : ℕ}
    (dec : TwoErrorDecomp (ghz3Tensor ℂ d) 0 q) (hL : dec.L = 0) :
    ∀ idx, (dec.Z_int idx : ZMod 2) = ghz3Tensor (ZMod 2) d idx := by
  have hZ_eq_int : ∀ idx, dec.Z_int idx = ghz3Tensor ℤ d idx - (2 : ℤ) ^ q * dec.G_int idx := by
    intro idx
    have hLidx := congrFun hL idx
    simp only [TwoErrorDecomp.L, TwoErrorDecomp.Z, TwoErrorDecomp.G, Pi.zero_apply,
      CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul] at hLidx
    have hY_cast : ghz3Tensor ℂ d idx = (ghz3Tensor ℤ d idx : ℂ) := by
      simp [ghz3Tensor]
    rw [hY_cast] at hLidx
    have hC : (dec.Z_int idx : ℂ) = ((ghz3Tensor ℤ d idx - (2 : ℤ) ^ q * dec.G_int idx : ℤ) : ℂ) := by
      push_cast
      linear_combination -hLidx
    exact Int.cast_injective hC
  intro idx
  have h1 := congrArg (Int.castRingHom (ZMod 2)) (hZ_eq_int idx)
  have h2 : (((2 : ℤ) ^ q : ℤ) : ZMod 2) = 0 := by
    push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_pow dec.hq_pos.ne']
  have hghz : (ghz3Tensor ℤ d idx : ZMod 2) = ghz3Tensor (ZMod 2) d idx := by
    simp [ghz3Tensor]
  simpa [Int.coe_castRingHom, h2, hghz] using h1

/-- **Mod-2 Rational Slice-Rank Rigidity (Allowing `1/2^m` Denominators):**
For any `b = 0`, `q ≥ 1`, `L = 0` decomposition `ghz3Tensor ℂ d = Z + 2^q G_int`,
no rational slice decomposition of `dec.Z` over `ℚ` — even with arbitrary powers of `2`
in the slice denominators that cancel out in the sum — can use fewer than `d` slices. -/
theorem mod2_rational_sliceRank_ge (d q a b c : ℕ)
    (dec : TwoErrorDecomp (ghz3Tensor ℂ d) 0 q) (hL : dec.L = 0)
    (sd : SliceDecomp (fun idx => (dec.Z_int idx : ℚ)) a b c) :
    d ≤ a + b + c :=
  mod2_charZero_field_sliceRank_ge ℚ dec.Z_int (twoErrorDecomp_mod2_congr dec hL) sd

/-- **Full Complex Mod-2 Slice-Rank & Restriction Rigidity (Unconditional, Zero `sys`):**
For any `b = 0`, `q ≥ 1`, `L = 0` decomposition `ghz3Tensor ℂ d = Z + 2^q G_int`:
1. Every complex `SliceDecomp dec.Z a b c` over `ℂ` satisfies `d ≤ a + b + c`.
2. For every `d ≥ 4`, `dec.Z` cannot be obtained by ANY local linear restriction
   `PlacedTensor.restrict f (littleCW d)` over `ℂ` — regardless of `‖G‖_F`. -/
theorem mod2_complex_sliceRank_ge (d q : ℕ)
    (dec : TwoErrorDecomp (ghz3Tensor ℂ d) 0 q) (hL : dec.L = 0) :
    (∀ a b c, Nonempty (SliceDecomp dec.Z a b c) → d ≤ a + b + c) ∧
    (4 ≤ d → ¬ ∃ f : ∀ _x : Fin 3, Matrix (Fin d) (Fin d) ℂ,
      dec.Z = PlacedTensor.restrict f (littleCW d)) := by
  have hmod := twoErrorDecomp_mod2_congr dec hL
  have hZ_cast : dec.Z = fun idx => (dec.Z_int idx : ℂ) := by
    ext idx
    simp [TwoErrorDecomp.Z]
  have hsr : ∀ a b c, Nonempty (SliceDecomp dec.Z a b c) → d ≤ a + b + c := by
    rintro a b c ⟨sd⟩
    exact mod2_charZero_field_sliceRank_ge ℂ dec.Z_int hmod (hZ_cast ▸ sd)
  refine ⟨hsr, ?_⟩
  rintro hd4 ⟨f, hf⟩
  have sd_cw : SliceDecomp (PlacedTensor.restrict f (littleCW d)) 1 1 1 := by
    rw [← littleCW3_complex_eq]
    exact (littleCW3_has_sliceDecomp_three ℂ d).restrict f
  have hle : d ≤ 1 + 1 + 1 := hsr 1 1 1 ⟨hf ▸ sd_cw⟩
  omega

end ATG.Tier3
