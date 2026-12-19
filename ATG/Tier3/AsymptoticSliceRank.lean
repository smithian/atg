module

public import ATG.Tier3.ChevalleySliceRank
public import ATG.Geometry.HyperbolicPolygon

/-!
# Unconditional Asymptotic Tensor-Power `mod p^q` Slice-Rank Separation

This module discharges the abstract `CroftonSpectralSystem` hypothesis for the asymptotic
multipartite Coppersmith–Winograd vs. GHZ thresholds (`d* = 25` for `k = 3`, `d* = 253` for
`k = 4`, and `d* = 3121` for `k = 5`, matching the ideal `AdS₃ / ℍ²` curvature limit) on finite
tensor powers over `ℂ` modulo arbitrary prime powers `p^q` (`q ≥ 1`):

1. **`tprodPow` & `ghzK_tprodPow_eq`**: Iterative tensor powers `(T)^{⊗ m}` with zero casts
   (via `finProdFinEquiv`), identifying `(ghzKTensor R k d).tprodPow m = ghzKTensor R k (d ^ m)`.
2. **`modp_complex_sliceRank_ghzK_tprodPow_ge`**: Every `KSliceDecomp` of
   `(ghzKTensor ℂ k d).tprodPow m + p^q • G_int` over `ℂ` requires at least `d ^ m` slices.
3. **`littleCWK_tprodPow_mul_sliceRank_le` & `littleCW_cube_sliceRank_le`**: Via word expansion
   across `k^(k*t)` summands and pigeonhole on `w : Fin (k * t) → Fin k`, `(littleCWK k d)^{⊗(k*t)}`
   admits a complex `KSliceDecomp` of slice count `≤ (k^k * (d - 1)^(k - 1))^t` (and for `k = 3, m = 3`,
   exact sharpened bound `6 * (d - 1)^2 + 18 * (d - 1) + 3`).
4. **`unconditional_modp_cwK_pow_not_restrict_ghzK_pow`**: For ALL `t ≥ 1`, prime `p`, `q ≥ 1`, and
   `k^k * (d - 1)^(k - 1) < d^k`—instantiated unconditionally at `(k = 3, d = 25)` (plus `d ≥ 7` on
   `m = 3`), `(k = 4, d = 253)`, and `(k = 5, d = 3121)`—no sitewise `ℂ`-restriction of
   `(littleCWK k d)^{⊗(k*t)}` equals `(ghzKTensor ℂ k d)^{⊗(k*t)} + p^q • G_int`.
5. **`mpsRing_tprodPow_not_restrict_ghzK_modp`**: For all `m ≥ 1` and `r^2 < s`, the `k`-party
   perimeter EPR cycle `(C_k(r))^{⊗ m}` cannot `ℂ`-restrict to `(ghzKTensor ℂ k s)^{⊗ m} + p^q • G_int`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open ATG.Tier2 ATG.Geometry

namespace ATG.Tier3

/-!
## 1. Iterated Tensor Powers `tprodPow` & `k`-Party GHZ Identification
-/

/-- Recursive `m`-th sitewise tensor power `T^{⊗ m}` on `BondProfile (fun x => (n x) ^ m)`
(definitionally cast-free via `finProdFinEquiv`). -/
def PlacedTensor.tprodPow {R S : Type*} [CommSemiring R] [Fintype S] [DecidableEq S]
    {n : BondProfile S} (T : PlacedTensor R S n) :
    (m : ℕ) → PlacedTensor R S (fun x => (n x) ^ m)
  | 0 => fun _ => 1
  | m + 1 => PlacedTensor.tprod (PlacedTensor.tprodPow T m) T

lemma ghzK_tprodPow_eq (R : Type*) [CommRing R] {k d : ℕ} (hk : 0 < k) :
    ∀ m : ℕ, PlacedTensor.tprodPow (ghzKTensor R k d) m = ghzKTensor R k (d ^ m)
  | 0 => by
    ext idx
    have hzero : ∀ x : Fin (d ^ 0), x.val = 0 := fun x => by
      have hx := x.isLt
      simp only [pow_zero] at hx
      omega
    have hall : ∀ m : Fin k, idx m = idx ⟨0, hk⟩ :=
      fun m => Fin.ext ((hzero (idx m)).trans (hzero (idx ⟨0, hk⟩)).symm)
    simp only [PlacedTensor.tprodPow, ghzKTensor_eval hk idx, hall, implies_true, ↓reduceIte]
  | m + 1 => by
    ext idx
    simp only [PlacedTensor.tprodPow, PlacedTensor.tprod]
    rw [ghzK_tprodPow_eq R hk m]
    let idx₁ : Fin k → Fin (d ^ m) := fun x => (finProdFinEquiv.symm (idx x)).1
    let idx₂ : Fin k → Fin d := fun x => (finProdFinEquiv.symm (idx x)).2
    change ghzKTensor R k (d ^ m) idx₁ * ghzKTensor R k d idx₂ =
      ghzKTensor R k (d ^ (m + 1)) idx
    rw [ghzKTensor_eval hk idx₁, ghzKTensor_eval hk idx₂, ghzKTensor_eval hk idx]
    have hiff : ((∀ x : Fin k, idx₁ x = idx₁ ⟨0, hk⟩) ∧ (∀ x : Fin k, idx₂ x = idx₂ ⟨0, hk⟩)) ↔
        (∀ x : Fin k, idx x = idx ⟨0, hk⟩) := by
      constructor
      · rintro ⟨h1, h2⟩ x
        have hp : finProdFinEquiv.symm (idx x) = finProdFinEquiv.symm (idx ⟨0, hk⟩) :=
          Prod.ext (h1 x) (h2 x)
        exact finProdFinEquiv.symm.injective hp
      · intro h
        exact ⟨fun x => congrArg (fun z => (finProdFinEquiv.symm z).1) (h x),
               fun x => congrArg (fun z => (finProdFinEquiv.symm z).2) (h x)⟩
    by_cases h1 : ∀ x : Fin k, idx₁ x = idx₁ ⟨0, hk⟩ <;>
      by_cases h2 : ∀ x : Fin k, idx₂ x = idx₂ ⟨0, hk⟩
    · have ha : ∀ x : Fin k, idx x = idx ⟨0, hk⟩ := hiff.mp ⟨h1, h2⟩
      simp [h1, h2, ha]
    · have ha : ¬ ∀ x : Fin k, idx x = idx ⟨0, hk⟩ := fun h => h2 (hiff.mpr h).2
      simp [h1, h2, ha]
    · have ha : ¬ ∀ x : Fin k, idx x = idx ⟨0, hk⟩ := fun h => h1 (hiff.mpr h).1
      simp [h1, h2, ha]
    · have ha : ¬ ∀ x : Fin k, idx x = idx ⟨0, hk⟩ := fun h => h1 (hiff.mpr h).1
      simp [h1, h2, ha]

/-- **Unconditional Complex `mod p^q` Slice-Rank Lower Bound for `(ghzKTensor ℂ k d)^{⊗ m}`:** -/
theorem modp_complex_sliceRank_ghzK_tprodPow_ge (p : ℕ) (hp : p.Prime)
    {k d m q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (G_int : PlacedTensor ℤ (Fin k) (fun _ => d ^ m)) (r : Fin k → ℕ)
    (sd : KSliceDecomp
      (fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ k d) m idx + (p : ℂ) ^ q * (G_int idx : ℂ)) r) :
    d ^ m ≤ ∑ a : Fin k, r a := by
  have hk0 : 0 < k := by omega
  have hcast : ∀ idx : Fin k → Fin (d ^ m),
      (PlacedTensor.tprodPow (ghzKTensor ℂ k d) m idx) = (ghzKTensor ℤ k (d ^ m) idx : ℂ) := by
    intro idx
    rw [ghzK_tprodPow_eq ℂ hk0 m, ghzKTensor_eval hk0, ghzKTensor_eval hk0]
    split_ifs <;> simp
  have hsd' : KSliceDecomp
      (fun idx => (ghzKTensor ℤ k (d ^ m) idx : ℂ) + (p : ℂ) ^ q * (G_int idx : ℂ)) r := by
    convert sd using 1
    ext idx
    rw [hcast idx]
  exact modp_complex_sliceRank_ghzK_ge p hp hk hq G_int r hsd'

/-!
## 2. `KSliceDecomp` Algebraic Combinators (`add`, `sum`, `of_mode_support`)
-/

/-- Direct sum of two `KSliceDecomp`s on the same placed tensor shape adds their slice signatures. -/
def KSliceDecomp.add {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    {T₁ T₂ : PlacedTensor R (Fin k) n} {r₁ r₂ : Fin k → ℕ}
    (sd₁ : KSliceDecomp T₁ r₁) (sd₂ : KSliceDecomp T₂ r₂) :
    KSliceDecomp (fun idx => T₁ idx + T₂ idx) (fun m => r₁ m + r₂ m) where
  u m α i :=
    if h : α.val < r₁ m then sd₁.u m ⟨α.val, h⟩ i
    else sd₂.u m ⟨α.val - r₁ m, Nat.sub_lt_left_of_lt_add (not_lt.mp h) α.isLt⟩ i
  A m α jc :=
    if h : α.val < r₁ m then sd₁.A m ⟨α.val, h⟩ jc
    else sd₂.A m ⟨α.val - r₁ m, Nat.sub_lt_left_of_lt_add (not_lt.mp h) α.isLt⟩ jc
  eq_sum idx := by
    classical
    rw [sd₁.eq_sum idx, sd₂.eq_sum idx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsplit : ∀ f : Fin (r₁ m + r₂ m) → R,
        (∑ α : Fin (r₁ m + r₂ m), f α) =
          (∑ α : Fin (r₁ m), f ⟨α.val, Nat.lt_add_right _ α.isLt⟩) +
          (∑ α : Fin (r₂ m), f ⟨r₁ m + α.val, Nat.add_lt_add_left α.isLt _⟩) := by
      intro f
      exact Fin.sum_univ_add (a := r₁ m) (b := r₂ m) f
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [dite_eq_left α.isLt, dite_eq_left α.isLt]
    · refine Finset.sum_congr rfl fun α _ => ?_
      have hnot : ¬ (r₁ m + α.val < r₁ m) := by omega
      rw [dite_eq_right hnot, dite_eq_right hnot]
      simp

/-- Finite sums of `KSliceDecomp` witnesses yield a `KSliceDecomp` with summed slice counts. -/
theorem nonempty_kSliceDecomp_sum {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (T : ι → PlacedTensor R (Fin k) n) (r : ι → Fin k → ℕ)
    (hsd : ∀ i ∈ s, Nonempty (KSliceDecomp (T i) (r i))) :
    Nonempty (KSliceDecomp (fun idx => ∑ i ∈ s, T i idx) (fun m => ∑ i ∈ s, r i m)) := by
  induction s using Finset.induction_on with
  | empty =>
    have hr0 : (fun m : Fin k => ∑ _i ∈ (∅ : Finset ι), r _i m) = fun _ => 0 := by
      ext m; simp
    rw [hr0]
    refine ⟨⟨fun _ α => Fin.elim0 α, fun _ α => Fin.elim0 α, fun idx => by simp⟩⟩
  | @insert a t ha ih =>
    have hta : a ∈ insert a t := Finset.mem_insert_self a t
    have hrest : ∀ i ∈ t, Nonempty (KSliceDecomp (T i) (r i)) := fun i hi =>
      hsd i (Finset.mem_insert_of_mem hi)
    obtain ⟨sd_a⟩ := hsd a hta
    obtain ⟨sd_t⟩ := ih hrest
    refine ⟨?_⟩
    convert sd_a.add sd_t using 1
    · ext idx
      exact Finset.sum_insert ha
    · ext m
      exact Finset.sum_insert ha

/-- A tensor whose nonzero entries satisfy `idx a ∈ S_a` has a `KSliceDecomp` with `S_a.card`
slices in mode `a` and `0` in all other modes. -/
def KSliceDecomp.of_mode_support {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor R (Fin k) n) (a : Fin k) (S_a : Finset (Fin (n a)))
    (hsupp : ∀ idx, T idx ≠ 0 → idx a ∈ S_a) :
    KSliceDecomp T (fun m => if m = a then S_a.card else 0) :=
  let e : Fin S_a.card ≃ {j : Fin (n a) // j ∈ S_a} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S_a)).symm
  { u := fun m α i =>
      if hm : m = a then
        if i.val = (e (Fin.cast (ite_eq_left hm) α)).1.val then 1 else 0
      else 0
    A := fun m α jc =>
      if hm : m = a then
        T fun s =>
          if hs : s = a then Fin.cast (by subst hs; rfl) (e (Fin.cast (ite_eq_left hm) α)).1
          else jc ⟨s, by subst hm; exact hs⟩
      else 0
    eq_sum := fun idx => by
      classical
      rw [Finset.sum_eq_single a]
      · have heq_sum :
            (∑ α : Fin (if a = a then S_a.card else 0),
              (if hm : a = a then
                if (idx a).val = (e (Fin.cast (ite_eq_left hm) α)).1.val then (1 : R) else 0
               else 0) *
              (if hm : a = a then
                T fun s =>
                  if hs : s = a then Fin.cast (by subst hs; rfl) (e (Fin.cast (ite_eq_left hm) α)).1
                  else idx s
               else 0)) =
            ∑ α : Fin S_a.card,
              (if (idx a).val = (e α).1.val then (1 : R) else 0) *
                T fun s => if hs : s = a then Fin.cast (by subst hs; rfl) (e α).1
                  else idx s := by
          refine Fintype.sum_equiv (finCongr (ite_eq_left rfl)) _ _ fun α => ?_
          simp only [↓reduceDIte, finCongr_apply]
        rw [heq_sum]
        by_cases hmem : idx a ∈ S_a
        · let α₀ : Fin S_a.card := e.symm ⟨idx a, hmem⟩
          rw [Finset.sum_eq_single α₀]
          · have heα : (e α₀).1 = idx a :=
              congrArg Subtype.val (e.apply_symm_apply ⟨idx a, hmem⟩)
            simp only [heα, ↓reduceIte, one_mul]
            congr 1
            ext s
            by_cases hs : s = a
            · subst hs; simp
            · simp [hs]
          · intro α _ hne
            have hne_val : (idx a).val ≠ (e α).1.val := by
              intro heq
              apply hne
              apply e.injective
              rw [e.apply_symm_apply]
              exact Subtype.ext (Fin.ext heq.symm)
            simp [hne_val]
          · intro hm'; exact absurd (Finset.mem_univ α₀) hm'
        · have hT0 : T idx = 0 := by
            by_contra hne
            exact hmem (hsupp idx hne)
          rw [hT0]
          symm
          refine Finset.sum_eq_zero fun α _ => ?_
          have hne_val : (idx a).val ≠ (e α).1.val := by
            intro heq
            exact hmem (Fin.ext heq ▸ (e α).2)
          simp [hne_val]
      · intro m _ hm
        simp [hm]
      · intro hm'; exact absurd (Finset.mem_univ a) hm' }

/-!
## 3. Word Expansion & Pigeonhole Support Bound for `(littleCWK k d)^{⊗ (k * t)}`
-/

/-- Product of `m` summand choices `w : Fin m → Fin k` from `F : Fin k → PlacedTensor R S n`. -/
def PlacedTensor.tprodWords {R S : Type*} [CommSemiring R] [Fintype S] [DecidableEq S]
    {k : ℕ} {n : BondProfile S} (F : Fin k → PlacedTensor R S n) :
    (m : ℕ) → (Fin m → Fin k) → PlacedTensor R S (fun x => (n x) ^ m)
  | 0, _ => fun _ => 1
  | m + 1, w => PlacedTensor.tprod (PlacedTensor.tprodWords F m (w ∘ Fin.castSucc)) (F (w (Fin.last m)))

lemma tprod_sum_left {R S : Type*} [CommSemiring R] [Fintype S] [DecidableEq S]
    {ι : Type*} (s : Finset ι) {n₁ n₂ : BondProfile S}
    (T₁ : ι → PlacedTensor R S n₁) (T₂ : PlacedTensor R S n₂)
    (idx : (x : S) → Fin (n₁ x * n₂ x)) :
    PlacedTensor.tprod (fun idx₁ => ∑ i ∈ s, T₁ i idx₁) T₂ idx =
      ∑ i ∈ s, PlacedTensor.tprod (T₁ i) T₂ idx := by
  simp only [PlacedTensor.tprod, Finset.sum_mul]

lemma tprod_sum_right {R S : Type*} [CommSemiring R] [Fintype S] [DecidableEq S]
    {ι : Type*} (s : Finset ι) {n₁ n₂ : BondProfile S}
    (T₁ : PlacedTensor R S n₁) (T₂ : ι → PlacedTensor R S n₂)
    (idx : (x : S) → Fin (n₁ x * n₂ x)) :
    PlacedTensor.tprod T₁ (fun idx₂ => ∑ i ∈ s, T₂ i idx₂) idx =
      ∑ i ∈ s, PlacedTensor.tprod T₁ (T₂ i) idx := by
  simp only [PlacedTensor.tprod, Finset.mul_sum]

lemma tprodPow_sum {R S : Type*} [CommSemiring R] [Fintype S] [DecidableEq S]
    {k : ℕ} {n : BondProfile S} (F : Fin k → PlacedTensor R S n) :
    ∀ (m : ℕ) (idx : (x : S) → Fin ((n x) ^ m)),
      PlacedTensor.tprodPow (fun j => ∑ a : Fin k, F a j) m idx =
        ∑ w : Fin m → Fin k, PlacedTensor.tprodWords F m w idx
  | 0, idx => by
    have huniq : (Finset.univ : Finset (Fin 0 → Fin k)) = {fun i => Fin.elim0 i} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i
      exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    rfl
  | m + 1, idx => by
    dsimp only [PlacedTensor.tprodPow]
    have hL : PlacedTensor.tprod (PlacedTensor.tprodPow (fun j => ∑ a : Fin k, F a j) m)
        (fun j => ∑ a : Fin k, F a j) idx =
        ∑ u : Fin m → Fin k, ∑ a : Fin k,
          PlacedTensor.tprod (PlacedTensor.tprodWords F m u) (F a) idx := by
      dsimp only [PlacedTensor.tprod]
      simp_rw [tprodPow_sum F m, Finset.sum_mul, Finset.mul_sum]
    rw [hL]
    let e : (Fin m → Fin k) × Fin k ≃ (Fin (m + 1) → Fin k) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun w => (w ∘ Fin.castSucc, w (Fin.last m))
        left_inv := fun ⟨u, a⟩ => Prod.ext (by ext i; simp) (by simp)
        right_inv := fun w => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp }
    rw [← Equiv.sum_comp e (fun w => PlacedTensor.tprodWords F (m + 1) w idx),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    have he1 : e (u, a) ∘ Fin.castSucc = u := by ext i; simp [e]
    have he2 : e (u, a) (Fin.last m) = a := by simp [e]
    dsimp only [PlacedTensor.tprodWords]
    rw [he1, he2]

def finPowSuccEquiv (d m : ℕ) : Fin (d ^ m) × Fin d ≃ Fin (d ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ d m).symm)

/-- Mode-`a` support finset inside `Fin (d ^ m)` for word `w : Fin m → Fin k`. -/
def cwkWordSupport (k d : ℕ) (a : Fin k) :
    (m : ℕ) → (Fin m → Fin k) → Finset (Fin (d ^ m))
  | 0, _ => Finset.univ
  | m + 1, w =>
    let prev := cwkWordSupport k d a m (w ∘ Fin.castSucc)
    let tail : Finset (Fin d) :=
      if w (Fin.last m) = a then Finset.univ.filter fun j : Fin d => j.val = 0
      else Finset.univ.filter fun j : Fin d => 0 < j.val
    (prev ×ˢ tail).map (finPowSuccEquiv d m).toEmbedding

lemma cwkWordSupport_mem_of_ne_zero {k d : ℕ} (a : Fin k) :
    ∀ (m : ℕ) (w : Fin m → Fin k) (idx : Fin k → Fin (d ^ m)),
      PlacedTensor.tprodWords (fun m' => cwkBlock k d m') m w idx ≠ 0 →
        idx a ∈ cwkWordSupport k d a m w
  | 0, _, _, _ => Finset.mem_univ _
  | m + 1, w, idx, hne => by
    dsimp only [PlacedTensor.tprodWords, PlacedTensor.tprod] at hne
    have h1 : PlacedTensor.tprodWords (fun m' => cwkBlock k d m') m (w ∘ Fin.castSucc)
        (fun x => (finProdFinEquiv.symm (idx x)).1) ≠ 0 :=
      left_ne_zero_of_mul hne
    have h2 : cwkBlock k d (w (Fin.last m)) (fun x => (finProdFinEquiv.symm (idx x)).2) ≠ 0 :=
      right_ne_zero_of_mul hne
    have hprev := cwkWordSupport_mem_of_ne_zero a m (w ∘ Fin.castSucc) _ h1
    have htail : (finProdFinEquiv.symm (idx a)).2 ∈
        (if w (Fin.last m) = a then Finset.univ.filter fun j : Fin d => j.val = 0
         else Finset.univ.filter fun j : Fin d => 0 < j.val) := by
      dsimp [cwkBlock] at h2
      have hcond : ((finProdFinEquiv.symm (idx (w (Fin.last m)))).2).val = 0 ∧
          ∃ v, 0 < v ∧ ∀ s : Fin k, s ≠ w (Fin.last m) →
            ((finProdFinEquiv.symm (idx s)).2).val = v := by
        by_contra hnc
        exact h2 (ite_eq_right hnc)
      by_cases hwa : w (Fin.last m) = a
      · rw [ite_eq_left hwa]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hwa]
        exact hcond.1
      · rw [ite_eq_right hwa]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hcond.2 with ⟨v, hv, hall⟩
        rw [hall a (Ne.symm hwa)]
        exact hv
    unfold cwkWordSupport
    rw [Finset.mem_map]
    refine ⟨(finPowSuccEquiv d m).symm (idx a), ?_, (finPowSuccEquiv d m).apply_symm_apply _⟩
    exact Finset.mem_product.mpr ⟨hprev, htail⟩

private lemma filter_zero_card (d : ℕ) (hd : 1 ≤ d) :
    (Finset.univ.filter fun j : Fin d => j.val = 0).card = 1 := by
  have h : (Finset.univ.filter fun j : Fin d => j.val = 0) = {(⟨0, by omega⟩ : Fin d)} := by
    ext j
    simp [Fin.ext_iff]
  rw [h, Finset.card_singleton]

private lemma filter_pos_card (d : ℕ) (hd : 1 ≤ d) :
    (Finset.univ.filter fun j : Fin d => 0 < j.val).card = d - 1 := by
  have hcompl : (Finset.univ.filter fun j : Fin d => 0 < j.val) =
      (Finset.univ.filter fun j : Fin d => j.val = 0)ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    omega
  rw [hcompl, Finset.card_compl, Fintype.card_fin, filter_zero_card d hd]

lemma cwkWordSupport_card_le {k d : ℕ} (hd : 1 ≤ d) (a : Fin k) :
    ∀ (m : ℕ) (w : Fin m → Fin k),
      (cwkWordSupport k d a m w).card ≤
        (d - 1) ^ (Finset.univ.filter fun i : Fin m => w i ≠ a).card
  | 0, _ => by
    simp only [cwkWordSupport, Finset.card_univ, Fintype.card_fin, pow_zero,
      Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, le_refl]
  | m + 1, w => by
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) => w i ≠ a).card =
        (Finset.univ.filter fun i : Fin m => w i.castSucc ≠ a).card +
          (if w (Fin.last m) ≠ a then 1 else 0) := by
      let f_emb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
      have hpart : (Finset.univ.filter fun i : Fin (m + 1) => w i ≠ a) =
          (Finset.univ.filter fun i : Fin m => w i.castSucc ≠ a).map f_emb ∪
          (if w (Fin.last m) ≠ a then {Fin.last m} else ∅) := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, f_emb, Function.Embedding.coeFn_mk]
          split_ifs with hlast
          · simp [hlast, Fin.castSucc_ne_last]
          · simp [hlast, Fin.castSucc_ne_last]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, f_emb, Function.Embedding.coeFn_mk]
          split_ifs with hlast
          · simp [Fin.castSucc_inj, Fin.castSucc_ne_last j]
          · simp [Fin.castSucc_inj]
      have hdisj : Disjoint
          ((Finset.univ.filter fun i : Fin m => w i.castSucc ≠ a).map f_emb)
          (if w (Fin.last m) ≠ a then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          f_emb, Function.Embedding.coeFn_mk] at hx1
        rcases hx1 with ⟨j, _, rfl⟩
        split_ifs at hx2
        · simp only [Finset.mem_singleton] at hx2
          exact Fin.castSucc_ne_last j hx2
        · simp at hx2
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      split_ifs <;> simp
    have ih := cwkWordSupport_card_le hd a m (w ∘ Fin.castSucc)
    unfold cwkWordSupport
    dsimp only
    rw [Finset.card_map, Finset.card_product, hfilt]
    by_cases hwa : w (Fin.last m) = a
    · simp only [hwa, ↓reduceIte, filter_zero_card d hd, mul_one, ne_eq, not_true_eq_false, add_zero]
      exact ih
    · have hwa' : w (Fin.last m) ≠ a := hwa
      simp only [ite_eq_right hwa, filter_pos_card d hd, ite_eq_left hwa', pow_succ]
      exact Nat.mul_le_mul_right _ ih

private lemma exists_pigeonhole_mode {k t : ℕ} (hk : 1 ≤ k) (w : Fin (k * t) → Fin k) :
    ∃ a : Fin k, t ≤ (Finset.univ.filter fun i : Fin (k * t) => w i = a).card := by
  by_contra h
  push Not at h
  have hsum : ∑ a : Fin k, (Finset.univ.filter fun i : Fin (k * t) => w i = a).card <
      ∑ _a : Fin k, t := by
    refine Finset.sum_lt_sum (fun a _ => (h a).le) ⟨⟨0, hk⟩, Finset.mem_univ _, h ⟨0, hk⟩⟩
  have hfib : (∑ a : Fin k, (Finset.univ.filter fun i : Fin (k * t) => w i = a).card) =
      (Finset.univ : Finset (Fin (k * t))).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  rw [hfib, Finset.card_fin, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
  omega

/-- **General Pigeonhole Slice-Rank Upper Bound for `(littleCWK k d)^{⊗ (k * t)}`:**
For all `k ≥ 1`, `t ≥ 1`, `d ≥ 2`, `(littleCWK k d).tprodPow (k * t)` admits a `ℂ`-slice
decomposition of total slice rank at most `(k ^ k * (d - 1) ^ (k - 1)) ^ t`. -/
theorem littleCWK_tprodPow_mul_sliceRank_le (k d t : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    ∃ r : Fin k → ℕ,
      (∑ a : Fin k, r a) ≤ (k ^ k * (d - 1) ^ (k - 1)) ^ t ∧
      Nonempty (KSliceDecomp (PlacedTensor.tprodPow (littleCWK k d) (k * t)) r) := by
  have heq_sum : PlacedTensor.tprodPow (littleCWK k d) (k * t) =
      fun idx => ∑ w : Fin (k * t) → Fin k,
        PlacedTensor.tprodWords (fun m' => cwkBlock k d m') (k * t) w idx := by
    ext idx
    change PlacedTensor.tprodPow (fun j => ∑ m' : Fin k, cwkBlock k d m' j) (k * t) idx = _
    exact tprodPow_sum (fun m' => cwkBlock k d m') (k * t) idx
  let aOf (w : Fin (k * t) → Fin k) : Fin k :=
    Classical.choose (exists_pigeonhole_mode hk w)
  let rOf (w : Fin (k * t) → Fin k) : Fin k → ℕ :=
    fun m => if m = aOf w then (cwkWordSupport k d (aOf w) (k * t) w).card else 0
  have hrOf_bound : ∀ w : Fin (k * t) → Fin k,
      ∑ m : Fin k, rOf w m ≤ ((d - 1) ^ (k - 1)) ^ t := by
    intro w
    dsimp [rOf]
    rw [Finset.sum_eq_single (aOf w)]
    · simp only [↓reduceIte]
      have ha_spec := Classical.choose_spec (exists_pigeonhole_mode hk w)
      change t ≤ (Finset.univ.filter fun i : Fin (k * t) => w i = aOf w).card at ha_spec
      have hcomp : (Finset.univ.filter fun i : Fin (k * t) => w i ≠ aOf w).card =
          k * t - (Finset.univ.filter fun i : Fin (k * t) => w i = aOf w).card := by
        have hc : (Finset.univ.filter fun i : Fin (k * t) => w i ≠ aOf w) =
            (Finset.univ.filter fun i : Fin (k * t) => w i = aOf w)ᶜ := by
          ext i; simp [ne_eq]
        rw [hc, Finset.card_compl, Fintype.card_fin]
      have hle_exp : (Finset.univ.filter fun i : Fin (k * t) => w i ≠ aOf w).card ≤ (k - 1) * t := by
        rw [hcomp]
        have hkm1 : (k - 1) * t + t = k * t := by
          calc (k - 1) * t + t = (k - 1 + 1) * t := by ring
            _ = k * t := by rw [Nat.sub_add_cancel hk]
        omega
      have hd1_pos : 1 ≤ d - 1 := by omega
      calc (cwkWordSupport k d (aOf w) (k * t) w).card
          ≤ (d - 1) ^ (Finset.univ.filter fun i : Fin (k * t) => w i ≠ aOf w).card :=
            cwkWordSupport_card_le (by omega) (aOf w) (k * t) w
        _ ≤ (d - 1) ^ ((k - 1) * t) := Nat.pow_le_pow_right hd1_pos hle_exp
        _ = ((d - 1) ^ (k - 1)) ^ t := by rw [pow_mul]
    · intro m _ hm; simp [hm]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hsd_word : ∀ w ∈ (Finset.univ : Finset (Fin (k * t) → Fin k)),
      Nonempty (KSliceDecomp (PlacedTensor.tprodWords (fun m' => cwkBlock k d m') (k * t) w) (rOf w)) :=
    fun w _ =>
      ⟨KSliceDecomp.of_mode_support _ (aOf w) (cwkWordSupport k d (aOf w) (k * t) w)
        (fun idx hne => cwkWordSupport_mem_of_ne_zero (aOf w) (k * t) w idx hne)⟩
  obtain ⟨sd_sum⟩ := nonempty_kSliceDecomp_sum Finset.univ
    (fun w => PlacedTensor.tprodWords (fun m' => cwkBlock k d m') (k * t) w) rOf hsd_word
  refine ⟨fun m => ∑ w : Fin (k * t) → Fin k, rOf w m, ?_, ?_⟩
  · rw [Finset.sum_comm]
    calc (∑ w : Fin (k * t) → Fin k, ∑ m : Fin k, rOf w m)
        ≤ ∑ _w : Fin (k * t) → Fin k, ((d - 1) ^ (k - 1)) ^ t :=
          Finset.sum_le_sum fun w _ => hrOf_bound w
      _ = (Finset.univ : Finset (Fin (k * t) → Fin k)).card * ((d - 1) ^ (k - 1)) ^ t := by
          simp
      _ = (k ^ k) ^ t * ((d - 1) ^ (k - 1)) ^ t := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
      _ = (k ^ k * (d - 1) ^ (k - 1)) ^ t := by rw [mul_pow]
  · rw [heq_sum]
    exact ⟨sd_sum⟩

/-- Helper classifying the best slice mode on a 3-letter word `Fin 3 → Fin 3`. -/
private def bestMode3 (a b c : Fin 3) : Fin 3 :=
  if a = b ∨ a = c then a else if b = c then b else a

lemma littleCWK_three_eq_littleCW (d : ℕ) : littleCWK 3 d = littleCW d := by
  ext idx
  simp only [littleCWK, cwkBlock, littleCW, Fin.sum_univ_three]
  have hc0 : ((idx 0).val = 0 ∧ ∃ v, 0 < v ∧ ∀ s : Fin 3, s ≠ 0 → (idx s).val = v) ↔
      ((idx 0).val = 0 ∧ (idx 1).val = (idx 2).val ∧ 0 < (idx 1).val) := by
    constructor
    · rintro ⟨h0, v, hv, hall⟩
      have h1 := hall 1 (by decide)
      have h2 := hall 2 (by decide)
      exact ⟨h0, h1.trans h2.symm, h1 ▸ hv⟩
    · rintro ⟨h0, h12, h1pos⟩
      refine ⟨h0, (idx 1).val, h1pos, fun s hs => ?_⟩
      fin_cases s <;> [exact absurd rfl hs; rfl; exact h12.symm]
  have hc1 : ((idx 1).val = 0 ∧ ∃ v, 0 < v ∧ ∀ s : Fin 3, s ≠ 1 → (idx s).val = v) ↔
      ((idx 1).val = 0 ∧ (idx 0).val = (idx 2).val ∧ 0 < (idx 0).val) := by
    constructor
    · rintro ⟨h1, v, hv, hall⟩
      have h0 := hall 0 (by decide)
      have h2 := hall 2 (by decide)
      exact ⟨h1, h0.trans h2.symm, h0 ▸ hv⟩
    · rintro ⟨h1, h02, h0pos⟩
      refine ⟨h1, (idx 0).val, h0pos, fun s hs => ?_⟩
      fin_cases s <;> [rfl; exact absurd rfl hs; exact h02.symm]
  have hc2 : ((idx 2).val = 0 ∧ ∃ v, 0 < v ∧ ∀ s : Fin 3, s ≠ 2 → (idx s).val = v) ↔
      ((idx 2).val = 0 ∧ (idx 0).val = (idx 1).val ∧ 0 < (idx 0).val) := by
    constructor
    · rintro ⟨h2, v, hv, hall⟩
      have h0 := hall 0 (by decide)
      have h1 := hall 1 (by decide)
      exact ⟨h2, h0.trans h1.symm, h0 ▸ hv⟩
    · rintro ⟨h2, h01, h0pos⟩
      refine ⟨h2, (idx 0).val, h0pos, fun s hs => ?_⟩
      fin_cases s <;> [rfl; exact h01.symm; exact absurd rfl hs]
  rw [if_congr hc0 rfl rfl, if_congr hc1 rfl rfl, if_congr hc2 rfl rfl]
  by_cases h0 : (idx 0).val = 0 ∧ (idx 1).val = (idx 2).val ∧ 0 < (idx 1).val <;>
    by_cases h1 : (idx 1).val = 0 ∧ (idx 0).val = (idx 2).val ∧ 0 < (idx 0).val <;>
    by_cases h2 : (idx 2).val = 0 ∧ (idx 0).val = (idx 1).val ∧ 0 < (idx 0).val
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left (Or.inl h0)]; ring
  · exfalso; omega
  · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inr (Or.inl h1))]; ring
  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr (Or.inr h2))]; ring
  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right (fun h => h.elim h0 fun h' => h'.elim h1 h2)]; ring

/-- **Sharpened Cube Bound for `(littleCW d)^{⊗ 3}` (`6(d-1)² + 18(d-1) + 3`):** -/
theorem littleCW_cube_sliceRank_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ r : Fin 3 → ℕ,
      (∑ a : Fin 3, r a) ≤ 6 * (d - 1) ^ 2 + 18 * (d - 1) + 3 ∧
      Nonempty (KSliceDecomp (PlacedTensor.tprodPow (littleCW d) 3) r) := by
  have heq_sum : PlacedTensor.tprodPow (littleCW d) 3 =
      fun idx => ∑ w : Fin 3 → Fin 3,
        PlacedTensor.tprodWords (fun m' => cwkBlock 3 d m') 3 w idx := by
    rw [← littleCWK_three_eq_littleCW d]
    ext idx
    change PlacedTensor.tprodPow (fun j => ∑ m' : Fin 3, cwkBlock 3 d m' j) 3 idx = _
    exact tprodPow_sum (fun m' => cwkBlock 3 d m') 3 idx
  let aOf (w : Fin 3 → Fin 3) : Fin 3 := bestMode3 (w 0) (w 1) (w 2)
  let rOf (w : Fin 3 → Fin 3) : Fin 3 → ℕ :=
    fun m => if m = aOf w then (cwkWordSupport 3 d (aOf w) 3 w).card else 0
  have hrOf_bound : ∀ w : Fin 3 → Fin 3,
      ∑ m : Fin 3, rOf w m ≤
        (d - 1) ^ ((if w 0 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) +
          (if w 1 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) +
          (if w 2 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0)) := by
    intro w
    dsimp [rOf]
    rw [Finset.sum_eq_single (aOf w)]
    · simp only [↓reduceIte]
      have hcard : (Finset.univ.filter fun i : Fin 3 => w i ≠ aOf w).card =
          (if w 0 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) +
          (if w 1 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) +
          (if w 2 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) := by
        have hsum_ind : (Finset.univ.filter fun i : Fin 3 => w i ≠ aOf w).card =
            ∑ i : Fin 3, if w i ≠ aOf w then 1 else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hsum_ind, Fin.sum_univ_three]
      rw [← hcard]
      exact cwkWordSupport_card_le (by omega) (aOf w) 3 w
    · intro m _ hm; simp [hm]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hsd_word : ∀ w ∈ (Finset.univ : Finset (Fin 3 → Fin 3)),
      Nonempty (KSliceDecomp (PlacedTensor.tprodWords (fun m' => cwkBlock 3 d m') 3 w) (rOf w)) :=
    fun w _ =>
      ⟨KSliceDecomp.of_mode_support _ (aOf w) (cwkWordSupport 3 d (aOf w) 3 w)
        (fun idx hne => cwkWordSupport_mem_of_ne_zero (aOf w) 3 w idx hne)⟩
  obtain ⟨sd_sum⟩ := nonempty_kSliceDecomp_sum Finset.univ
    (fun w => PlacedTensor.tprodWords (fun m' => cwkBlock 3 d m') 3 w) rOf hsd_word
  let e3 : Fin 3 × Fin 3 × Fin 3 ≃ (Fin 3 → Fin 3) :=
    { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
      invFun := fun w => (w 0, w 1, w 2)
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun w => by ext i; fin_cases i <;> rfl }
  let g3 (a b c : Fin 3) : ℕ :=
    (d - 1) ^ ((if a ≠ bestMode3 a b c then 1 else 0) +
      (if b ≠ bestMode3 a b c then 1 else 0) +
      (if c ≠ bestMode3 a b c then 1 else 0))
  have hsum27 : (∑ w : Fin 3 → Fin 3,
      (d - 1) ^ ((if w 0 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) +
        (if w 1 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) +
        (if w 2 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0))) =
      6 * (d - 1) ^ 2 + 18 * (d - 1) + 3 := by
    rw [← Equiv.sum_comp e3 (fun w : Fin 3 → Fin 3 =>
        (d - 1) ^ ((if w 0 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) +
          (if w 1 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0) +
          (if w 2 ≠ bestMode3 (w 0) (w 1) (w 2) then 1 else 0))),
      Fintype.sum_prod_type]
    have heqv : ∀ a b c : Fin 3,
        (d - 1) ^ ((if e3 (a, b, c) 0 ≠ bestMode3 (e3 (a, b, c) 0) (e3 (a, b, c) 1) (e3 (a, b, c) 2)
            then 1 else 0) +
          (if e3 (a, b, c) 1 ≠ bestMode3 (e3 (a, b, c) 0) (e3 (a, b, c) 1) (e3 (a, b, c) 2)
            then 1 else 0) +
          (if e3 (a, b, c) 2 ≠ bestMode3 (e3 (a, b, c) 0) (e3 (a, b, c) 1) (e3 (a, b, c) 2)
            then 1 else 0)) = g3 a b c := fun _ _ _ => rfl
    simp_rw [heqv, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [g3, bestMode3, Fin.reduceEq, not_true_eq_false, ↓reduceIte, or_self, or_true,
      or_false, ne_eq, not_false_eq_true, one_ne_zero, zero_ne_one, pow_zero,
      pow_one, add_zero, zero_add]
    ring
  refine ⟨fun m => ∑ w : Fin 3 → Fin 3, rOf w m, ?_, ?_⟩
  · rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun w _ => hrOf_bound w).trans hsum27.le
  · rw [heq_sum]
    exact ⟨sd_sum⟩

/-!
## 4. Unconditional Tensor-Power `mod p^q` Separation & MPS Ring Rigidity
-/

/-- **Unconditional `mod p^q` Tensor-Power Separation (Zero `CroftonSpectralSystem` Hypothesis):**
Whenever `k ^ k * (d - 1) ^ (k - 1) < d ^ k`, for EVERY `t ≥ 1`, prime `p`, `q ≥ 1`, and integer
wraparound `G_int`, NO sitewise complex linear restriction of `(littleCWK k d)^{⊗ (k * t)}`
can equal `(ghzKTensor ℂ k d)^{⊗ (k * t)} + p^q • G_int`. -/
theorem unconditional_modp_cwK_pow_not_restrict_ghzK_pow
    (p : ℕ) (hp : p.Prime) {k d t q : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) (ht : 1 ≤ t) (hq : 1 ≤ q)
    (hgap : k ^ k * (d - 1) ^ (k - 1) < d ^ k)
    (G_int : PlacedTensor ℤ (Fin k) (fun _ => d ^ (k * t)))
    (f : ∀ _x : Fin k, Matrix (Fin (d ^ (k * t))) (Fin (d ^ (k * t))) ℂ) :
    PlacedTensor.restrict f (PlacedTensor.tprodPow (littleCWK k d) (k * t)) ≠
      fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ k d) (k * t) idx + (p : ℂ) ^ q * (G_int idx : ℂ) := by
  intro heq
  obtain ⟨r, hr_le, ⟨sd⟩⟩ := littleCWK_tprodPow_mul_sliceRank_le k d t (by omega) hd
  have hsd_res : KSliceDecomp
      (fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ k d) (k * t) idx + (p : ℂ) ^ q * (G_int idx : ℂ)) r := by
    rw [← heq]
    exact sd.restrict f
  have hge := modp_complex_sliceRank_ghzK_tprodPow_ge p hp hk hq G_int r hsd_res
  have hpow_lt : (k ^ k * (d - 1) ^ (k - 1)) ^ t < (d ^ k) ^ t :=
    Nat.pow_lt_pow_left hgap (by omega)
  rw [← pow_mul] at hpow_lt
  omega

/-- **Closed-Form Universal Tensor-Power Separation at `d*(k) = k^k - k + 1` (`∀ k ≥ 3, d ≥ d*(k)`):**
For every `k ≥ 3`, every `d ≥ idealCWThreshold k`, every `t ≥ 1`, prime `p`, `q ≥ 1`,
and any `G_int`, NO complex local linear restriction of `(littleCWK k d)^{⊗ (k * t)}` can
equal `(ghzKTensor ℂ k d)^{⊗ (k * t)} + p^q • G_int`. -/
theorem unconditional_modp_cwk_pow_at_idealThreshold
    (p : ℕ) (hp : p.Prime) {k d t q : ℕ}
    (hk : 3 ≤ k) (hd : idealCWThreshold k ≤ d) (ht : 1 ≤ t) (hq : 1 ≤ q)
    (G_int : PlacedTensor ℤ (Fin k) (fun _ => d ^ (k * t)))
    (f : ∀ _x : Fin k, Matrix (Fin (d ^ (k * t))) (Fin (d ^ (k * t))) ℂ) :
    PlacedTensor.restrict f (PlacedTensor.tprodPow (littleCWK k d) (k * t)) ≠
      fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ k d) (k * t) idx + (p : ℂ) ^ q * (G_int idx : ℂ) := by
  have hk2 : 2 ≤ k := by omega
  have hd2 : 2 ≤ d := by
    have hk3 : k ^ 3 ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk
    have hk2' : 9 ≤ k ^ 2 := by nlinarith
    have hpow : k + 1 ≤ k ^ 3 := by nlinarith
    dsimp [idealCWThreshold] at hd
    omega
  have hgap := (cwk_threshold_pow_iff hk hd2).mpr hd
  exact unconditional_modp_cwK_pow_not_restrict_ghzK_pow p hp hk2 hd2 ht hq hgap G_int f

/-- **Unconditional `k = 3`, `d* = 25` Tensor-Power Rigidity Over `ℂ` (`∀ t ≥ 1`, `mod p^q`):** -/
theorem unconditional_modp_cw3_pow_25
    (p : ℕ) (hp : p.Prime) {t q : ℕ} (ht : 1 ≤ t) (hq : 1 ≤ q)
    (G_int : PlacedTensor ℤ (Fin 3) (fun _ => 25 ^ (3 * t)))
    (f : ∀ _x : Fin 3, Matrix (Fin (25 ^ (3 * t))) (Fin (25 ^ (3 * t))) ℂ) :
    PlacedTensor.restrict f (PlacedTensor.tprodPow (littleCW 25) (3 * t)) ≠
      fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ 3 25) (3 * t) idx + (p : ℂ) ^ q * (G_int idx : ℂ) := by
  rw [← littleCWK_three_eq_littleCW 25]
  exact unconditional_modp_cwK_pow_not_restrict_ghzK_pow p hp (by norm_num) (by norm_num) ht hq
    (by norm_num) G_int f

/-- **Unconditional `k = 3`, `m = 3` Sharpened Separation (`7 ≤ d`, `mod p^q`):** -/
theorem unconditional_modp_cw3_cube_ge_7
    (p : ℕ) (hp : p.Prime) {d q : ℕ} (hd : 7 ≤ d) (hq : 1 ≤ q)
    (G_int : PlacedTensor ℤ (Fin 3) (fun _ => d ^ 3))
    (f : ∀ _x : Fin 3, Matrix (Fin (d ^ 3)) (Fin (d ^ 3)) ℂ) :
    PlacedTensor.restrict f (PlacedTensor.tprodPow (littleCW d) 3) ≠
      fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ 3 d) 3 idx + (p : ℂ) ^ q * (G_int idx : ℂ) := by
  intro heq
  obtain ⟨r, hr_le, ⟨sd⟩⟩ := littleCW_cube_sliceRank_le d (by omega)
  have hsd_res : KSliceDecomp
      (fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ 3 d) 3 idx + (p : ℂ) ^ q * (G_int idx : ℂ)) r := by
    rw [← heq]
    exact sd.restrict f
  have hge := modp_complex_sliceRank_ghzK_tprodPow_ge p hp (by norm_num) hq G_int r hsd_res
  have hm1 : 6 * (d - 1) ^ 2 + 18 * (d - 1) + 3 + 9 = 6 * d ^ 2 + 6 * d := by
    zify [show 1 ≤ d by omega]
    ring
  have hpoly : 6 * (d - 1) ^ 2 + 18 * (d - 1) + 3 < d ^ 3 := by
    nlinarith [show 7 ≤ d by omega]
  omega

/-- **Unconditional `k = 4`, `d* = 253` Ideal Hyperbolic Tensor-Power Rigidity (`∀ t ≥ 1`, `mod p^q`):** -/
theorem unconditional_modp_cw4_pow_253
    (p : ℕ) (hp : p.Prime) {t q : ℕ} (ht : 1 ≤ t) (hq : 1 ≤ q)
    (G_int : PlacedTensor ℤ (Fin 4) (fun _ => 253 ^ (4 * t)))
    (f : ∀ _x : Fin 4, Matrix (Fin (253 ^ (4 * t))) (Fin (253 ^ (4 * t))) ℂ) :
    PlacedTensor.restrict f (PlacedTensor.tprodPow (littleCWK 4 253) (4 * t)) ≠
      fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ 4 253) (4 * t) idx + (p : ℂ) ^ q * (G_int idx : ℂ) :=
  unconditional_modp_cwK_pow_not_restrict_ghzK_pow p hp (by norm_num) (by norm_num) ht hq
    (by norm_num) G_int f

/-- **Unconditional `k = 5`, `d* = 3121` Ideal Hyperbolic Pentagon Power Rigidity (`∀ t ≥ 1`, `mod p^q`):** -/
theorem unconditional_modp_cw5_pow_3121
    (p : ℕ) (hp : p.Prime) {t q : ℕ} (ht : 1 ≤ t) (hq : 1 ≤ q)
    (G_int : PlacedTensor ℤ (Fin 5) (fun _ => 3121 ^ (5 * t)))
    (f : ∀ _x : Fin 5, Matrix (Fin (3121 ^ (5 * t))) (Fin (3121 ^ (5 * t))) ℂ) :
    PlacedTensor.restrict f (PlacedTensor.tprodPow (littleCWK 5 3121) (5 * t)) ≠
      fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ 5 3121) (5 * t) idx + (p : ℂ) ^ q * (G_int idx : ℂ) :=
  unconditional_modp_cwK_pow_not_restrict_ghzK_pow p hp (by norm_num) (by norm_num) ht hq
    (by norm_num) G_int f

/-- The `k`-site perimeter EPR cycle / Matrix Product State ring tensor `C_k(r)` of bond
dimension `r * r` per vertex: each site `x` carries `(left_x, right_x) : Fin r × Fin r` with
`right_x = left_{x+1}` enforced around the cycle. -/
def mpsRing (k r : ℕ) (hk : 0 < k) : PlacedTensor ℂ (Fin k) (fun _ => r * r) :=
  fun idx =>
    ∏ x : Fin k,
      if (finProdFinEquiv.symm (idx x)).2 =
         (finProdFinEquiv.symm (idx (cyclicNext k hk x))).1
      then 1 else 0

lemma mpsRing_zero_eq_one (k r : ℕ) (hk : 0 < k) (hr : 1 ≤ r) :
    mpsRing k r hk (fun _ => ⟨0, by positivity⟩) = 1 := by
  dsimp [mpsRing]
  refine Finset.prod_eq_one fun x _ => ?_
  have hz : finProdFinEquiv.symm (⟨0, by positivity⟩ : Fin (r * r)) =
      (⟨0, hr⟩, ⟨0, hr⟩) := by
    apply finProdFinEquiv.injective
    rw [finProdFinEquiv.apply_symm_apply]
    ext
    simp
  simp [hz]

/-- **Unconditional MPS Ring vs. GHZ `mod p^q` Separation Across All Powers `m ≥ 1`:**
For any `k ≥ 2`, perimeter wire dimension `r`, GHZ bond dimension `s > r^2`, power `m ≥ 1`, prime
`p`, and `q ≥ 1`, no sitewise `ℂ`-restriction of `(mpsRing k r)^{⊗ m}` can equal
`(ghzKTensor ℂ k s)^{⊗ m} + p^q • G_int` (zero `CroftonSpectralSystem` hypothesis). -/
theorem mpsRing_tprodPow_not_restrict_ghzK_modp
    (p : ℕ) (hp : p.Prime) {k r s m q : ℕ}
    (hk : 2 ≤ k) (hs : r ^ 2 < s) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (G_int : PlacedTensor ℤ (Fin k) (fun _ => s ^ m))
    (f : ∀ _x : Fin k, Matrix (Fin (s ^ m)) (Fin ((r * r) ^ m)) ℂ) :
    PlacedTensor.restrict f (PlacedTensor.tprodPow (mpsRing k r (by omega)) m) ≠
      fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ k s) m idx + (p : ℂ) ^ q * (G_int idx : ℂ) := by
  intro heq
  let mode0 : Fin k := ⟨0, by omega⟩
  have sd0 : KSliceDecomp (PlacedTensor.tprodPow (mpsRing k r (by omega)) m)
      (fun a => if a = mode0 then (Finset.univ : Finset (Fin ((r * r) ^ m))).card else 0) :=
    KSliceDecomp.of_mode_support _ mode0 Finset.univ (fun idx _ => Finset.mem_univ _)
  have hsd_res : KSliceDecomp
      (fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ k s) m idx + (p : ℂ) ^ q * (G_int idx : ℂ))
      (fun a => if a = mode0 then (Finset.univ : Finset (Fin ((r * r) ^ m))).card else 0) := by
    rw [← heq]
    exact sd0.restrict f
  have hge := modp_complex_sliceRank_ghzK_tprodPow_ge p hp hk hq G_int _ hsd_res
  rw [Finset.sum_eq_single mode0] at hge
  · simp only [↓reduceIte, Finset.card_univ, Fintype.card_fin] at hge
    have hr2 : r * r = r ^ 2 := (sq r).symm
    have hlt : (r * r) ^ m < s ^ m := by
      rw [hr2]
      exact Nat.pow_lt_pow_left hs (by omega)
    omega
  · intro a _ ha; simp [ha]
  · intro hm0; exact absurd (Finset.mem_univ mode0) hm0

end ATG.Tier3
