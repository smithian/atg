module

public import ATG.Tier3.Mod2SliceRank
public import ATG.Geometry.HyperbolicQuad
public import Mathlib.LinearAlgebra.Projection

/-!
# Universal Chevalley Slice-Rank Reduction & Arbitrary-Order `p`-Adic Rigidity

This module establishes the general Chevalley valuation-subring reduction theorem for arbitrary
`k`-tensors across all characteristic-`0` fields `K` and all primes `p`:

1. `KSliceDecomp` & `VanishesOnSubspaces`: exact equivalence between `k`-mode slice-rank
   decompositions (`∑_{m} r_m` slices) and vanishing of `evalMultilinear` on a product of
   low-codimension subspaces `V_m ⊆ (Fin (n m) → F)`.
2. `reduceSubspace` & `finrank_reduceSubspace_ge`: projecting a `K`-subspace through an
   arbitrary valuation subring `O ⊆ K` with `(p : O) ∈ maximalIdeal O` preserves or increases
   dimension over the residue field `κ = O ⧸ maximalIdeal O` (`CharP κ p`).
3. `chevalley_sliceRank_reduction`: universal slice-rank drop inequality
   `sliceRank_K(T) ≥ sliceRank_κ(T mod p)` for ALL `CharZero K`, ALL primes `p`, and ALL
   integral `k`-tensors `T : PlacedTensor ℤ (Fin k) n`.
4. `chevalley_rational_sliceRank_reduction`: over `ℚ`, the residue field of any `O ⊆ ℚ` with
   `(p : O) ∈ maximalIdeal O` identifies directly with `ZMod p`, giving a `ZMod p` witness.
5. `tao_vanishesOnSubspaces_diagK_ge` & `tao_sliceRank_ghzK_ge`: Tao's support-shrinking slice
   rank lower bound `d ≤ ∑ m, r m` for any `k ≥ 2` and any nonzero-diagonal tensor over any field.
6. `modp_charZero_sliceRank_ghzK_ge`, `modp_complex_sliceRank_ghzK_ge`, and
   `modp_littleCW4_ne_restrict_ghz4`: unconditional `ℂ`-rigidity for `ghzKTensor` mod `p^q`
   and impossibility of approximating `Y₄ + p^q G` by any sitewise `ℂ`-restriction of `littleCW4 d`
   for `d ≥ 5`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open ATG.Tier2 ATG.Geometry

namespace ATG.Tier3

/-!
## 1. General `k`-Tensor Slice Decompositions & Subspace Vanishing Equivalence
-/

/-- Multilinear contraction `∑ idx, T idx * ∏ m, f m (idx m)` of a placed `k`-tensor
against test vectors `f m : Fin (n m) → R`. -/
def evalMultilinear {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor R (Fin k) n) (f : (m : Fin k) → Fin (n m) → R) : R :=
  ∑ idx : ((s : Fin k) → Fin (n s)), T idx * ∏ m : Fin k, f m (idx m)

lemma evalMultilinear_update_add {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor R (Fin k) n) (f : (m : Fin k) → Fin (n m) → R)
    (m₀ : Fin k) (u v : Fin (n m₀) → R) :
    evalMultilinear T (Function.update f m₀ (u + v)) =
      evalMultilinear T (Function.update f m₀ u) +
      evalMultilinear T (Function.update f m₀ v) := by
  classical
  simp only [evalMultilinear, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hprod : ∀ g : Fin (n m₀) → R,
      (∏ m : Fin k, Function.update f m₀ g m (idx m)) =
        g (idx m₀) * ∏ m ∈ Finset.univ.erase m₀, f m (idx m) := by
    intro g
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    rw [Function.update_of_ne hne]
  rw [hprod (u + v), hprod u, hprod v]
  simp only [Pi.add_apply]
  ring

lemma evalMultilinear_update_smul {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor R (Fin k) n) (f : (m : Fin k) → Fin (n m) → R)
    (m₀ : Fin k) (c : R) (u : Fin (n m₀) → R) :
    evalMultilinear T (Function.update f m₀ (c • u)) =
      c * evalMultilinear T (Function.update f m₀ u) := by
  classical
  simp only [evalMultilinear, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hprod : ∀ g : Fin (n m₀) → R,
      (∏ m : Fin k, Function.update f m₀ g m (idx m)) =
        g (idx m₀) * ∏ m ∈ Finset.univ.erase m₀, f m (idx m) := by
    intro g
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    rw [Function.update_of_ne hne]
  rw [hprod (c • u), hprod u]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma evalMultilinear_update_sub {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor R (Fin k) n) (f : (m : Fin k) → Fin (n m) → R)
    (m₀ : Fin k) (u v : Fin (n m₀) → R) :
    evalMultilinear T (Function.update f m₀ (u - v)) =
      evalMultilinear T (Function.update f m₀ u) -
      evalMultilinear T (Function.update f m₀ v) := by
  rw [sub_eq_add_neg, evalMultilinear_update_add]
  have hneg : (-1 : R) • v = -v := by ext i; simp
  rw [← hneg, evalMultilinear_update_smul]
  ring

lemma evalMultilinear_single {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor R (Fin k) n) (idx₀ : (s : Fin k) → Fin (n s)) :
    evalMultilinear T (fun s => Pi.single (idx₀ s) (1 : R)) = T idx₀ := by
  classical
  dsimp [evalMultilinear]
  rw [Finset.sum_eq_single idx₀]
  · simp
  · intro idx _ hne
    have hex : ∃ s : Fin k, idx s ≠ idx₀ s := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨s₀, hs₀⟩ := hex
    have hprod0 : (∏ m : Fin k, (Pi.single (idx₀ m) (1 : R) : Fin (n m) → R) (idx m)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])
    rw [hprod0, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ idx₀) hm

/-- Explicit `k`-tensor slice decomposition with `r m` mode-`m` slices for each `m : Fin k`. -/
structure KSliceDecomp {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor R (Fin k) n) (r : Fin k → ℕ) where
  u : (m : Fin k) → Fin (r m) → Fin (n m) → R
  A : (m : Fin k) → Fin (r m) → ((s : {s : Fin k // s ≠ m}) → Fin (n s.1)) → R
  eq_sum : ∀ idx : ((s : Fin k) → Fin (n s)),
    T idx = ∑ m : Fin k, ∑ α : Fin (r m),
      u m α (idx m) * A m α (fun s => idx s.1)

/-- Total number of slices in a slice-count signature `r : Fin k → ℕ`. -/
def totalSlices {k : ℕ} (r : Fin k → ℕ) : ℕ := ∑ m : Fin k, r m

/-- Any ring homomorphism maps a `KSliceDecomp` forward cleanly. -/
def KSliceDecomp.map {R S : Type*} [CommRing R] [CommRing S] {k : ℕ} {n : Fin k → ℕ}
    {T : PlacedTensor R (Fin k) n} {r : Fin k → ℕ}
    (φ : R →+* S) (sd : KSliceDecomp T r) :
    KSliceDecomp (fun idx => φ (T idx)) r where
  u m α i := φ (sd.u m α i)
  A m α c := φ (sd.A m α c)
  eq_sum idx := by
    have h := congrArg φ (sd.eq_sum idx)
    simpa [map_sum, map_mul] using h

/-- Sitewise local linear restrictions `PlacedTensor.restrict f T` preserve `KSliceDecomp r`. -/
def KSliceDecomp.restrict {R : Type*} [CommRing R] {k : ℕ} {n n' : Fin k → ℕ}
    {T : PlacedTensor R (Fin k) n} {r : Fin k → ℕ}
    (f : ∀ m : Fin k, Matrix (Fin (n' m)) (Fin (n m)) R)
    (sd : KSliceDecomp T r) :
    KSliceDecomp (PlacedTensor.restrict f T) r where
  u m α j := ∑ i : Fin (n m), f m j i * sd.u m α i
  A m α jc := ∑ ic : ((s : {s : Fin k // s ≠ m}) → Fin (n s.1)),
    (∏ s : {s : Fin k // s ≠ m}, f s.1 (jc s) (ic s)) * sd.A m α ic
  eq_sum j := by
    classical
    simp only [PlacedTensor.restrict]
    let hsplit (m : Fin k) :
        ((s : Fin k) → Fin (n s)) ≃
          Fin (n m) × ((s : {s : Fin k // s ≠ m}) → Fin (n s.1)) :=
      { toFun := fun idx => (idx m, fun s => idx s.1)
        invFun := fun p s => if h : s = m then Fin.cast (by subst h; rfl) p.1 else p.2 ⟨s, h⟩
        left_inv := fun idx => by
          ext s
          by_cases h : s = m
          · subst h; simp
          · simp [h]
        right_inv := fun p => Prod.ext (by simp) (by ext s; simp [s.2]) }
    have hprod_split (m : Fin k) (i : (s : Fin k) → Fin (n s)) :
        (∏ s : Fin k, f s (j s) (i s)) =
          f m (j m) (i m) * ∏ s : {s : Fin k // s ≠ m}, f s.1 (j s.1) (i s.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      congr 1
      refine Finset.prod_bij (fun s hs => ⟨s, (Finset.mem_erase.mp hs).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ s₂ _ _ h => Subtype.ext_iff.mp h)
        (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    calc
      ∑ i : ((s : Fin k) → Fin (n s)), (∏ s : Fin k, f s (j s) (i s)) * T i
          = ∑ i : ((s : Fin k) → Fin (n s)),
              (∏ s : Fin k, f s (j s) (i s)) *
                ∑ m : Fin k, ∑ α : Fin (r m), sd.u m α (i m) * sd.A m α (fun s => i s.1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sd.eq_sum i]
      _ = ∑ m : Fin k, ∑ α : Fin (r m), ∑ i : ((s : Fin k) → Fin (n s)),
            (∏ s : Fin k, f s (j s) (i s)) * (sd.u m α (i m) * sd.A m α (fun s => i s.1)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m : Fin k, ∑ α : Fin (r m),
            (∑ iₘ : Fin (n m), f m (j m) iₘ * sd.u m α iₘ) *
              (∑ ic : ((s : {s : Fin k // s ≠ m}) → Fin (n s.1)),
                (∏ s : {s : Fin k // s ≠ m}, f s.1 (j s.1) (ic s)) * sd.A m α ic) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Equiv.sum_comp (hsplit m).symm _ |>.symm.trans ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun iₘ _ => Finset.sum_congr rfl fun ic _ => ?_
            have him : ((hsplit m).symm (iₘ, ic)) m = iₘ := by
              dsimp [hsplit]; simp
            have hic : ∀ s : {s : Fin k // s ≠ m},
                ((hsplit m).symm (iₘ, ic)) s.1 = ic s := fun s => by
              dsimp [hsplit]; simp [s.2]
            rw [hprod_split m _, him]
            simp_rw [hic]
            ring

/-- Sawin–Tao subspace vanishing formulation of slice rank `≤ ∑ m, r m` over a field `F`. -/
def VanishesOnSubspaces {F : Type*} [Field F] {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor F (Fin k) n) (r : Fin k → ℕ) : Prop :=
  ∃ V : (m : Fin k) → Submodule F (Fin (n m) → F),
    (∀ m : Fin k, n m ≤ Module.finrank F (V m) + r m) ∧
    ∀ f : (m : Fin k) → (Fin (n m) → F),
      (∀ m : Fin k, f m ∈ V m) → evalMultilinear T f = 0

/-- Forward equivalence: every `KSliceDecomp T r` witnesses `VanishesOnSubspaces T r`. -/
theorem kSliceDecomp_implies_vanishesOnSubspaces {F : Type*} [Field F] {k : ℕ} {n : Fin k → ℕ}
    {T : PlacedTensor F (Fin k) n} {r : Fin k → ℕ} (sd : KSliceDecomp T r) :
    VanishesOnSubspaces T r := by
  classical
  let Φ : (m : Fin k) → (Fin (n m) → F) →ₗ[F] (Fin (r m) → F) := fun m =>
    { toFun := fun g α => ∑ j : Fin (n m), sd.u m α j * g j
      map_add' := fun g₁ g₂ => by ext α; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        ext α
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  refine ⟨fun m => LinearMap.ker (Φ m), ?_, ?_⟩
  · intro m
    have hrn := LinearMap.finrank_range_add_finrank_ker (Φ m)
    have hpi : Module.finrank F (Fin (n m) → F) = n m := by
      rw [Module.finrank_pi F, Fintype.card_fin]
    have hrange : Module.finrank F ↥(LinearMap.range (Φ m)) ≤ r m := by
      calc Module.finrank F ↥(LinearMap.range (Φ m))
          ≤ Module.finrank F (Fin (r m) → F) := Submodule.finrank_le _
        _ = r m := by rw [Module.finrank_pi F, Fintype.card_fin]
    dsimp only
    omega
  · intro f hf
    have hzero : ∀ m α, ∑ j : Fin (n m), sd.u m α j * f m j = 0 := by
      intro m α
      have := congrFun (hf m) α
      simpa [Φ] using this
    dsimp [evalMultilinear]
    have hsum : (∑ idx : ((s : Fin k) → Fin (n s)), T idx * ∏ m : Fin k, f m (idx m)) =
        ∑ m : Fin k, ∑ α : Fin (r m), ∑ idx : ((s : Fin k) → Fin (n s)),
          (sd.u m α (idx m) * sd.A m α (fun s => idx s.1)) * ∏ s : Fin k, f s (idx s) := by
      simp_rw [sd.eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [hsum]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun α _ => ?_
    let hsplit : ((s : Fin k) → Fin (n s)) ≃
        Fin (n m) × ((s : {s : Fin k // s ≠ m}) → Fin (n s.1)) :=
      { toFun := fun idx => (idx m, fun s => idx s.1)
        invFun := fun p s => if h : s = m then Fin.cast (by subst h; rfl) p.1 else p.2 ⟨s, h⟩
        left_inv := fun idx => by
          ext s
          by_cases h : s = m
          · subst h; simp
          · simp [h]
        right_inv := fun p => Prod.ext (by simp) (by ext s; simp [s.2]) }
    have hinner : ∀ (j : Fin (n m)) (ic : (s : {s : Fin k // s ≠ m}) → Fin (n s.1)),
        (sd.u m α (((hsplit.symm (j, ic))) m) *
          sd.A m α (fun s => ((hsplit.symm (j, ic))) s.1)) *
            (∏ s : Fin k, f s (((hsplit.symm (j, ic))) s)) =
          (sd.u m α j * f m j) *
            (sd.A m α ic * ∏ s : {s : Fin k // s ≠ m}, f s.1 (ic s)) := by
      intro j ic
      have hm : (hsplit.symm (j, ic)) m = j := by simp [hsplit]
      have hc : (fun s : {s : Fin k // s ≠ m} => (hsplit.symm (j, ic)) s.1) = ic := by
        ext s; simp [hsplit, s.2]
      have hp : (∏ s : Fin k, f s ((hsplit.symm (j, ic)) s)) =
          f m j * ∏ s : {s : Fin k // s ≠ m}, f s.1 (ic s) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), hm]
        congr 1
        refine Finset.prod_bij (fun s hs => ⟨s, (Finset.mem_erase.mp hs).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun s₁ s₂ _ _ h => Subtype.ext_iff.mp h)
          (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
          (fun s hs => by simp [hsplit, (Finset.mem_erase.mp hs).1])
      rw [hm, hc, hp]
      ring
    rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hzero m α, zero_mul]

/-- Backward equivalence: `VanishesOnSubspaces T r` constructs an explicit `KSliceDecomp T r`
via complementary subspaces and multilinear telescoping. -/
theorem vanishesOnSubspaces_implies_kSliceDecomp {F : Type*} [Field F] {k : ℕ} {n : Fin k → ℕ}
    {T : PlacedTensor F (Fin k) n} {r : Fin k → ℕ}
    (hv : VanishesOnSubspaces T r) :
    Nonempty (KSliceDecomp T r) := by
  classical
  rcases hv with ⟨V, hcodim, hvan⟩
  have hcomp : ∀ m : Fin k, ∃ U : Submodule F (Fin (n m) → F), IsCompl (V m) U :=
    fun m => Submodule.exists_isCompl (V m)
  choose U hU using hcomp
  let projV : (m : Fin k) → (Fin (n m) → F) →ₗ[F] (Fin (n m) → F) := fun m =>
    (V m).subtype.comp (LinearMap.fst F (V m) (U m) ∘ₗ
      ↑(Submodule.prodEquivOfIsCompl (V m) (U m) (hU m)).symm)
  let projU : (m : Fin k) → (Fin (n m) → F) →ₗ[F] U m := fun m =>
    LinearMap.snd F (V m) (U m) ∘ₗ
      ↑(Submodule.prodEquivOfIsCompl (V m) (U m) (hU m)).symm
  have hdecomp : ∀ (m : Fin k) (x : Fin (n m) → F),
      x = projV m x + (projU m x : Fin (n m) → F) := by
    intro m x
    exact ((Submodule.prodEquivOfIsCompl (V m) (U m) (hU m)).apply_symm_apply x).symm
  have hVmem : ∀ (m : Fin k) (x : Fin (n m) → F), projV m x ∈ V m :=
    fun m x => (LinearMap.fst F (V m) (U m)
      ((Submodule.prodEquivOfIsCompl (V m) (U m) (hU m)).symm x)).2
  have hUrank : ∀ m : Fin k, Module.finrank F (U m) ≤ r m := by
    intro m
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (V m) (U m)
    rw [(hU m).sup_eq_top, (hU m).inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi F, Fintype.card_fin] at hsum
    have hco := hcodim m
    omega
  let b : (m : Fin k) → Module.Basis (Fin (Module.finrank F (U m))) F (U m) := fun m =>
    Module.finBasis F (U m)
  let uFn : (m : Fin k) → Fin (r m) → Fin (n m) → F := fun m α j =>
    if h : α.val < Module.finrank F (U m) then
      (b m).repr (projU m (Pi.single j (1 : F))) ⟨α.val, h⟩
    else 0
  let AFn : (m : Fin k) → Fin (r m) → ((s : {s : Fin k // s ≠ m}) → Fin (n s.1)) → F :=
    fun m α jc =>
      if h : α.val < Module.finrank F (U m) then
        evalMultilinear T fun s =>
          if hs : s.val < m.val then
            have hne : s ≠ m := Fin.ne_of_lt hs
            projV s (Pi.single (jc ⟨s, hne⟩) (1 : F))
          else if heq : s = m then
            (by subst heq; rfl : (Fin (n m) → F) = (Fin (n s) → F)) ▸
              ((b m ⟨α.val, h⟩ : U m) : Fin (n m) → F)
          else
            Pi.single (jc ⟨s, heq⟩) (1 : F)
      else 0
  refine ⟨⟨uFn, AFn, ?_⟩⟩
  intro idx
  let f : (m : Fin k) → (Fin (n m) → F) := fun s => Pi.single (idx s) (1 : F)
  let H : ℕ → F := fun t =>
    evalMultilinear T (fun s => if s.val < t then projV s (f s) else f s)
  have hH0 : H 0 = T idx := by
    simpa [H, f] using evalMultilinear_single T idx
  have hHk : H k = 0 := by
    apply hvan
    intro s
    simp [s.isLt, hVmem s (f s)]
  have hdiff : ∀ t (ht : t < k),
      H t - H (t + 1) =
        ∑ α : Fin (r ⟨t, ht⟩), uFn ⟨t, ht⟩ α (idx ⟨t, ht⟩) *
          AFn ⟨t, ht⟩ α (fun s => idx s.1) := by
    intro t ht
    let m : Fin k := ⟨t, ht⟩
    let base : (s : Fin k) → (Fin (n s) → F) := fun s =>
      if s.val < t then projV s (f s) else f s
    have hHt_eq : H t = evalMultilinear T (Function.update base m (f m)) := by
      dsimp only [H]
      congr 1
      funext s
      by_cases hsm : s = m
      · subst hsm
        simp [base, m]
      · simp [Function.update_of_ne hsm, base]
    have hHt1_eq : H (t + 1) = evalMultilinear T (Function.update base m (projV m (f m))) := by
      dsimp only [H]
      congr 1
      funext s
      by_cases hsm : s = m
      · subst hsm
        have hs_lt : m.val < t + 1 := Nat.lt_succ_self t
        simp [base, m, hs_lt]
      · have hs_lt_iff : (s.val < t + 1) ↔ (s.val < t) := by
          have : s.val ≠ t := fun h => hsm (Fin.ext h)
          omega
        simp [Function.update_of_ne hsm, base, hs_lt_iff]
    rw [hHt_eq, hHt1_eq, ← evalMultilinear_update_sub]
    have hsub_eq : f m - projV m (f m) = (projU m (f m) : Fin (n m) → F) := by
      have := hdecomp m (f m)
      exact sub_eq_of_eq_add' this
    rw [hsub_eq]
    have hUexp : (projU m (f m) : Fin (n m) → F) =
        ∑ β : Fin (Module.finrank F (U m)),
          ((b m).repr (projU m (f m)) β) • ((b m β : U m) : Fin (n m) → F) := by
      have hsum := congrArg (fun x : U m => (x : Fin (n m) → F))
        ((b m).sum_repr (projU m (f m))).symm
      rw [Submodule.coe_sum] at hsum
      simpa using hsum
    rw [hUexp]
    have hsum_step : ∀ (S : Finset (Fin (Module.finrank F (U m))))
        (c : Fin (Module.finrank F (U m)) → F)
        (v : Fin (Module.finrank F (U m)) → Fin (n m) → F),
        evalMultilinear T (Function.update base m (∑ β ∈ S, c β • v β)) =
          ∑ β ∈ S, c β * evalMultilinear T (Function.update base m (v β)) := by
      intro S c v
      induction S using Finset.induction_on with
      | empty =>
        have hz : (0 : Fin (n m) → F) = (0 : F) • (0 : Fin (n m) → F) := by simp
        simp only [Finset.sum_empty]
        rw [hz, evalMultilinear_update_smul, zero_mul]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, evalMultilinear_update_add,
          evalMultilinear_update_smul, ih]
    rw [hsum_step]
    let emb : Fin (Module.finrank F (U m)) ↪ Fin (r m) :=
      ⟨fun β => ⟨β.val, lt_of_lt_of_le β.isLt (hUrank m)⟩,
       fun β₁ β₂ h => Fin.ext (congrArg (Fin.val : Fin (r m) → ℕ) h)⟩
    have hemb :
        (∑ β : Fin (Module.finrank F (U m)),
          (b m).repr (projU m (f m)) β *
            evalMultilinear T (Function.update base m ((b m β : U m) : Fin (n m) → F))) =
        ∑ α ∈ Finset.univ.map emb, uFn m α (idx m) * AFn m α (fun s => idx s.1) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hlt : (emb β).val < Module.finrank F (U m) := β.isLt
      have hidx_eq : (⟨(emb β).val, hlt⟩ : Fin (Module.finrank F (U m))) = β := Fin.ext rfl
      have hu : uFn m (emb β) (idx m) = (b m).repr (projU m (f m)) β := by
        dsimp [uFn, f]
        rw [dite_eq_left hlt, hidx_eq]
      have hA : AFn m (emb β) (fun s => idx s.1) =
          evalMultilinear T (Function.update base m ((b m β : U m) : Fin (n m) → F)) := by
        simp only [AFn, hlt, dite_true, hidx_eq]
        congr 1
        funext s
        by_cases hsm : s = m
        · subst hsm
          rw [dite_eq_right (Nat.lt_irrefl _), dite_eq_left rfl, Function.update_self]
        · have hslt : s.val < m.val ↔ s.val < t := Iff.rfl
          simp [base, hslt, hsm, f]
      rw [hu, hA]
    rw [hemb]
    refine Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun α _ hα => ?_
    have hge : ¬ α.val < Module.finrank F (U m) := by
      intro hlt
      apply hα
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨α.val, hlt⟩, Fin.ext rfl⟩
    simp [uFn, hge]
  have htel : T idx = ∑ t ∈ Finset.range k, (H t - H (t + 1)) := by
    have hs := Finset.sum_range_sub' H k
    rw [hH0, hHk, sub_zero] at hs
    exact hs.symm
  rw [htel, ← Fin.sum_univ_eq_sum_range (fun i => H i - H (i + 1))]
  exact Finset.sum_congr rfl fun m _ => hdiff m.val m.isLt

/-!
## 2. Chevalley Valuation Subring Reduction for Arbitrary Primes `p`
-/

/-- By Chevalley's extension theorem, every field `K` of characteristic `0` admits a valuation
subring `O ⊆ K` containing any prime `p` in its maximal ideal. -/
theorem exists_valuationSubring_prime_mem_maximalIdeal (K : Type*) [Field K] [CharZero K]
    (p : ℕ) (hp : p.Prime) :
    ∃ O : ValuationSubring K, (p : O) ∈ IsLocalRing.maximalIdeal O := by
  let A : Subring K := (Int.castRingHom K).range
  let pA : A := ⟨(p : K), ⟨(p : ℤ), by simp⟩⟩
  let I : Ideal A := Ideal.span ({pA} : Set A)
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    dsimp only [I] at h1
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨n, hn⟩
    obtain ⟨k, hk⟩ := n.2
    have hval := congrArg Subtype.val hn
    change (1 : K) = (p : K) * (n : K) at hval
    rw [← hk] at hval
    have hK : ((1 : ℤ) : K) = (((p : ℤ) * k : ℤ) : K) := by
      simpa [Int.coe_castRingHom] using hval
    have hZ : (1 : ℤ) = (p : ℤ) * k := Int.cast_injective hK
    have hp1 : (p : ℤ) ∣ 1 := ⟨k, hZ⟩
    have hp_le : p ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos hp1
    exact absurd hp_le (not_le.mpr hp.one_lt)
  obtain ⟨O, _, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨O, ?_⟩
  have hp_mem : (p : K) ∈ (O.nonunits : Set K) :=
    hsub ⟨pA, Ideal.subset_span rfl, rfl⟩
  rw [← O.image_maximalIdeal] at hp_mem
  rcases hp_mem with ⟨y, hy_max, hy_val⟩
  have hy_eq : (p : O) = y := Subtype.ext (by simpa using hy_val.symm)
  rw [hy_eq]
  exact hy_max

/-- If `(p : O) ∈ maximalIdeal O` for prime `p`, the residue field `O ⧸ maximalIdeal O`
has characteristic `p`. -/
lemma charP_valuation_quotient {K : Type*} [Field K] (O : ValuationSubring K)
    (p : ℕ) (hp : p.Prime) (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) :
    CharP (O ⧸ IsLocalRing.maximalIdeal O) p := by
  let m := IsLocalRing.maximalIdeal O
  let : Field (O ⧸ m) := Ideal.Quotient.field m
  let π : O →+* (O ⧸ m) := Ideal.Quotient.mk m
  have hπp : ((p : ℕ) : O ⧸ m) = 0 := by
    have h0 : π (p : O) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpm
    simpa [map_natCast] using h0
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    by_contra hndvd
    have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hndvd
    have hbez : ((Nat.gcd p n : ℕ) : ℤ) = (p : ℤ) * Int.gcdA p n + (n : ℤ) * Int.gcdB p n :=
      Int.gcd_eq_gcd_ab p n
    rw [hcop] at hbez
    have hcast := congrArg (Int.castRingHom (O ⧸ m)) hbez
    simp only [Nat.cast_one, map_one, map_add, map_mul, map_natCast, hπp, hn, zero_mul, add_zero] at hcast
    exact one_ne_zero hcast
  · rintro ⟨k, rfl⟩
    simp [Nat.cast_mul, hπp]

/-- Residue-field image `reduceSubspace O V` of a subspace `V ⊆ (ι → K)` through a valuation
subring `O ⊆ K`. -/
def reduceSubspace {K : Type*} [Field K] (O : ValuationSubring K)
    {ι : Type*} (V : Submodule K (ι → K)) :
    Submodule (O ⧸ IsLocalRing.maximalIdeal O) (ι → O ⧸ IsLocalRing.maximalIdeal O) where
  carrier := { g | ∃ v : ι → O, (fun i => (v i : K)) ∈ V ∧
      g = fun i => Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (v i) }
  add_mem' := by
    rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
    refine ⟨v₁ + v₂, ?_, funext fun i => by simp [map_add]⟩
    have hsum : (fun i => ((v₁ + v₂) i : K)) =
        (fun i => (v₁ i : K)) + (fun i => (v₂ i : K)) := by
      ext i; simp [Pi.add_apply]
    rw [hsum]
    exact V.add_mem hv₁ hv₂
  zero_mem' := ⟨0, by convert V.zero_mem, funext fun _ => by simp⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨fun i => c₀ * v i, ?_, funext fun i => by simp [map_mul]⟩
    have hsm : (fun i => ((c₀ * v i : O) : K)) = (c₀ : K) • (fun i => (v i : K)) := by
      ext i; rfl
    rw [hsm]
    exact V.smul_mem _ hv

private lemma exists_valuation_dom' {K : Type*} [Field K] (O : ValuationSubring K)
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

private lemma exists_finset_injective_on_submodule {F : Type*} [Field F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (W : Submodule F (ι → F)) :
    ∃ S : Finset ι, S.card ≤ Module.finrank F W ∧
      ∀ g ∈ W, (∀ i ∈ S, g i = 0) → g = 0 := by
  let vanishOn (S : Finset ι) : Submodule F (ι → F) :=
    { carrier := { g | ∀ i ∈ S, g i = 0 }
      add_mem' := fun hg₁ hg₂ i hi => by simp [hg₁ i hi, hg₂ i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ hg i hi => by simp [hg i hi] }
  have hrec : ∀ d : ℕ, ∀ S : Finset ι,
      Module.finrank F ↥(W ⊓ vanishOn S) ≤ d →
      ∃ T : Finset ι, S ⊆ T ∧ T.card ≤ S.card + d ∧
        ∀ g ∈ W ⊓ vanishOn T, g = 0 := by
    intro d
    induction d with
    | zero =>
      intro S hd
      have hbot : W ⊓ vanishOn S = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
      refine ⟨S, Finset.Subset.rfl, by omega, fun g hg => ?_⟩
      rw [hbot] at hg
      exact hg
    | succ d ih =>
      intro S hd
      by_cases hzero : ∀ g ∈ W ⊓ vanishOn S, g = 0
      · exact ⟨S, Finset.Subset.rfl, by omega, hzero⟩
      · push Not at hzero
        obtain ⟨g, hg_mem, hg_ne⟩ := hzero
        have hex : ∃ i₀ : ι, g i₀ ≠ 0 := by
          by_contra h
          push Not at h
          exact hg_ne (funext h)
        obtain ⟨i₀, hi₀_ne⟩ := hex
        have hi₀_notS : i₀ ∉ S := fun hS => hi₀_ne (hg_mem.2 i₀ hS)
        let S' := insert i₀ S
        have hlt_sub : W ⊓ vanishOn S' < W ⊓ vanishOn S := by
          rw [lt_iff_le_and_ne]
          constructor
          · intro x hx
            exact ⟨hx.1, fun i hi => hx.2 i (Finset.mem_insert_of_mem hi)⟩
          · intro heq
            have : g ∈ W ⊓ vanishOn S' := heq ▸ hg_mem
            exact hi₀_ne (this.2 i₀ (Finset.mem_insert_self i₀ S))
        have hlt_rank : Module.finrank F ↥(W ⊓ vanishOn S') <
            Module.finrank F ↥(W ⊓ vanishOn S) :=
          Submodule.finrank_lt_finrank_of_lt hlt_sub
        obtain ⟨T, hST, hTcard, hTzero⟩ := ih S' (by omega)
        have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hi₀_notS
        refine ⟨T, (Finset.subset_insert i₀ S).trans hST, ?_, hTzero⟩
        omega
  obtain ⟨T, _, hTcard, hTzero⟩ := hrec (Module.finrank F W) ∅ (by
    have hle : W ⊓ vanishOn ∅ ≤ W := inf_le_left
    exact Submodule.finrank_mono hle)
  refine ⟨T, by simpa using hTcard, fun g hgW hgT => hTzero g ⟨hgW, hgT⟩⟩

/-- Dimension non-drop under Chevalley reduction:
`Module.finrank K V ≤ Module.finrank (O ⧸ maximalIdeal O) (reduceSubspace O V)`. -/
theorem finrank_reduceSubspace_ge {K : Type*} [Field K] (O : ValuationSubring K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Submodule K (ι → K)) :
    Module.finrank K V ≤
      letI : Field (O ⧸ IsLocalRing.maximalIdeal O) :=
        Ideal.Quotient.field (IsLocalRing.maximalIdeal O)
      Module.finrank (O ⧸ IsLocalRing.maximalIdeal O) (reduceSubspace O V) := by
  let m := IsLocalRing.maximalIdeal O
  let : Field (O ⧸ m) := Ideal.Quotient.field m
  let π : O →+* (O ⧸ m) := Ideal.Quotient.mk m
  by_contra hlt
  have hlt' : Module.finrank (O ⧸ m) (reduceSubspace O V) < Module.finrank K V :=
    not_le.mp hlt
  obtain ⟨S, hScard, hSinj⟩ := exists_finset_injective_on_submodule (reduceSubspace O V)
  have hSlt : S.card < Module.finrank K V := lt_of_le_of_lt hScard hlt'
  let pr : ↥V →ₗ[K] ({i : ι // i ∈ S} → K) :=
    { toFun := fun x i => x.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnot_inj : ¬ Function.Injective pr := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi K, Fintype.card_coe S] at hle
    exact absurd hle (not_le.mpr hSlt)
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨x, y, hxy_pr, hxy_ne⟩ := hnot_inj
  let g₀ : ι → K := x.1 - y.1
  have hg₀V : g₀ ∈ V := V.sub_mem x.2 y.2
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
    exists_valuation_dom' O T hT g₀ (fun i hi => (Finset.mem_filter.mp hi).2)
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
  have hgV : (fun i => (g i : K)) ∈ V := by
    have heq : (fun i => (g i : K)) = (g₀ k₀)⁻¹ • g₀ := by ext i; rfl
    rw [heq]
    exact V.smul_mem _ hg₀V
  have hg_red : (fun i => π (g i)) ∈ reduceSubspace O V := ⟨g, hgV, rfl⟩
  have hg_van : ∀ i ∈ S, π (g i) = 0 := by
    intro i hi
    have hgi0 : g i = 0 := Subtype.ext (by simp [g, hg₀S i hi])
    simp [hgi0]
  have hzero := hSinj (fun i => π (g i)) hg_red hg_van
  have hgk₀ : g k₀ = 1 := Subtype.ext (by simp [g, inv_mul_cancel₀ hgk₀_ne])
  have hk₀_eq0 := congrFun hzero k₀
  rw [hgk₀, map_one] at hk₀_eq0
  exact one_ne_zero hk₀_eq0

/-- **Universal Chevalley Slice-Rank Reduction Theorem:**
For **every** characteristic-`0` field `K`, **every** prime `p`, **every** order `k` and bond
profile `n : Fin k → ℕ`, and **every** integer tensor `T : PlacedTensor ℤ (Fin k) n`,
any `K`-slice decomposition `sd` of `T` with slice signature `r` produces a valuation subring
`O ⊆ K` (`CharP (O ⧸ maximalIdeal O) p`) over whose residue field `T mod p` STILL admits a
slice decomposition of the exact same signature `r`! -/
theorem chevalley_sliceRank_reduction (K : Type*) [Field K] [CharZero K]
    (p : ℕ) (hp : p.Prime) {k : ℕ} {n : Fin k → ℕ}
    (T : PlacedTensor ℤ (Fin k) n) (r : Fin k → ℕ)
    (sd : KSliceDecomp (fun idx => (T idx : K)) r) :
    ∃ O : ValuationSubring K, (p : O) ∈ IsLocalRing.maximalIdeal O ∧
      @Nonempty (KSliceDecomp (fun idx => (T idx : O ⧸ IsLocalRing.maximalIdeal O)) r) := by
  obtain ⟨O, hpm⟩ := exists_valuationSubring_prime_mem_maximalIdeal K p hp
  let m := IsLocalRing.maximalIdeal O
  let : Field (O ⧸ m) := Ideal.Quotient.field m
  let π : O →+* (O ⧸ m) := Ideal.Quotient.mk m
  refine ⟨O, hpm, ?_⟩
  obtain ⟨V, hcodim, hvan⟩ := kSliceDecomp_implies_vanishesOnSubspaces sd
  apply vanishesOnSubspaces_implies_kSliceDecomp (F := O ⧸ m)
  refine ⟨fun s => reduceSubspace O (V s), ?_, ?_⟩
  · intro s
    change n s ≤ Module.finrank (O ⧸ m) ↥(reduceSubspace O (V s)) + r s
    have hfin := finrank_reduceSubspace_ge O (V s)
    have hfin' : Module.finrank K ↥(V s) ≤
        Module.finrank (O ⧸ m) ↥(reduceSubspace O (V s)) := by
      simpa [m] using hfin
    have hco := hcodim s
    omega
  · intro g hg
    have hlift : ∀ s : Fin k, ∃ v : Fin (n s) → O,
        (fun i => (v i : K)) ∈ V s ∧ g s = fun i => π (v i) := fun s => hg s
    choose v hvV hvg using hlift
    have hK0 : evalMultilinear (fun idx => (T idx : K)) (fun s i => (v s i : K)) = 0 :=
      hvan (fun s i => (v s i : K)) hvV
    have hO0 : evalMultilinear (fun idx => (T idx : O)) v = 0 := by
      apply O.subtype_injective
      simpa [evalMultilinear, map_sum, map_mul, map_prod] using hK0
    have hκ0 := congrArg π hO0
    have heq : π (evalMultilinear (fun idx => (T idx : O)) v) =
        evalMultilinear (fun idx => (T idx : O ⧸ m)) g := by
      simp only [evalMultilinear, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hT : π (T idx : O) = (T idx : O ⧸ m) := by simp
      have hprod : (∏ s : Fin k, π (v s (idx s))) = ∏ s : Fin k, g s (idx s) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [hvg s]
      rw [hT, hprod]
    rw [heq, map_zero] at hκ0
    exact hκ0

/-- **Rational Chevalley Reduction to `ZMod p`:**
Over `K = ℚ`, every valuation subring `O ⊆ ℚ` with `(p : O) ∈ maximalIdeal O` has residue
field isomorphic to `ZMod p`, so any `ℚ`-slice decomposition of `T` descends directly to `ZMod p`. -/
theorem chevalley_rational_sliceRank_reduction (p : ℕ) (hp : p.Prime)
    {k : ℕ} {n : Fin k → ℕ} (T : PlacedTensor ℤ (Fin k) n) (r : Fin k → ℕ)
    (sd : KSliceDecomp (fun idx => (T idx : ℚ)) r) :
    Nonempty (KSliceDecomp (fun idx => (T idx : ZMod p)) r) := by
  obtain ⟨O, hpm, ⟨sd_res⟩⟩ := chevalley_sliceRank_reduction ℚ p hp T r sd
  let m := IsLocalRing.maximalIdeal O
  let : Field (O ⧸ m) := Ideal.Quotient.field m
  let : CharP (O ⧸ m) p := charP_valuation_quotient O p hp hpm
  let : Fact p.Prime := ⟨hp⟩
  let π : O →+* (O ⧸ m) := Ideal.Quotient.mk m
  let ψ : ZMod p →+* (O ⧸ m) := ZMod.castHom dvd_rfl (O ⧸ m)
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨xO, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx_eq : (xO : ℚ) = ((xO : ℚ).num : ℚ) / ((xO : ℚ).den : ℚ) :=
      (Rat.num_div_den (xO : ℚ)).symm
    have hden_pos : 0 < (xO : ℚ).den := Rat.den_pos _
    have hnot_dvd : ¬ (p ∣ (xO : ℚ).den) := by
      intro hdvd
      rcases hdvd with ⟨b, hb⟩
      have hcop : Nat.Coprime (xO : ℚ).num.natAbs (xO : ℚ).den := (xO : ℚ).reduced
      have hp_not_num : ¬ ((p : ℤ) ∣ (xO : ℚ).num) := by
        intro hnum
        have hpdvd1 : p ∣ Nat.gcd (xO : ℚ).num.natAbs (xO : ℚ).den :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hnum) ⟨b, hb⟩
        rw [hcop] at hpdvd1
        exact absurd (Nat.le_of_dvd one_pos hpdvd1) (not_le.mpr hp.one_lt)
      have hcopZ : IsCoprime (p : ℤ) (xO : ℚ).num :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by
          change Nat.gcd (p : ℤ).natAbs (xO : ℚ).num.natAbs = 1
          rw [Int.natAbs_natCast]
          exact hp.coprime_iff_not_dvd.mpr fun h => hp_not_num (Int.natCast_dvd.mpr h))
      obtain ⟨u, v, huv⟩ := hcopZ
      have hp_inv_eq : (p : ℚ)⁻¹ = (u : ℚ) + (v : ℚ) * (b : ℚ) * (xO : ℚ) := by
        have hden_ne : ((xO : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hb_eq : ((xO : ℚ).den : ℚ) = (p : ℚ) * (b : ℚ) := by exact_mod_cast hb
        have hb_ne : (b : ℚ) ≠ 0 := by
          intro hb0
          rw [hb0, mul_zero] at hb_eq
          exact hden_ne hb_eq
        have huvQ : (u : ℚ) * (p : ℚ) + (v : ℚ) * ((xO : ℚ).num : ℚ) = 1 := by
          exact_mod_cast huv
        rw [hx_eq, hb_eq]
        field_simp [hp_ne, hb_ne]
        linarith [huvQ]
      have hp_inv_mem : (p : ℚ)⁻¹ ∈ O := by
        rw [hp_inv_eq]
        have huO : (u : ℚ) ∈ O := show ((u : O) : ℚ) ∈ O from (u : O).2
        have hvO : (v : ℚ) ∈ O := show ((v : O) : ℚ) ∈ O from (v : O).2
        have hbO : (b : ℚ) ∈ O := show (((b : ℤ) : O) : ℚ) ∈ O from ((b : ℤ) : O).2
        exact add_mem huO (mul_mem (mul_mem hvO hbO) xO.2)
      have h1O : (1 : O) = (p : O) * ⟨(p : ℚ)⁻¹, hp_inv_mem⟩ := by
        apply Subtype.ext
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        simp [mul_inv_cancel₀ hp_ne]
      have h1m : (1 : O) ∈ m := by
        rw [h1O]
        exact m.mul_mem_right _ hpm
      exact absurd (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
        (Ideal.IsMaximal.ne_top (IsLocalRing.maximalIdeal.isMaximal O))
    have hden_ne_zmod : (((xO : ℚ).den : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      exact hnot_dvd ((ZMod.natCast_eq_zero_iff (xO : ℚ).den p).mp h0)
    let z : ZMod p := ((xO : ℚ).num : ZMod p) * (((xO : ℚ).den : ZMod p))⁻¹
    refine ⟨z, ?_⟩
    have hden_ne_res : (((xO : ℚ).den : ℕ) : O ⧸ m) ≠ 0 := by
      intro h0
      exact hnot_dvd ((CharP.cast_eq_zero_iff (O ⧸ m) p (xO : ℚ).den).mp h0)
    have hmul_eq : (((xO : ℚ).den : ℕ) : O ⧸ m) * ψ z = (((xO : ℚ).den : ℕ) : O ⧸ m) * π xO := by
      have hz_eq : ψ z = ((((xO : ℚ).num : ZMod p) : ZMod p) |> ψ) * ψ ((((xO : ℚ).den : ZMod p))⁻¹) := by
        dsimp [z]; rw [map_mul]
      have hinv : ψ (((xO : ℚ).den : ZMod p)) * ψ ((((xO : ℚ).den : ZMod p))⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hden_ne_zmod, map_one]
      have hcast_den : ψ ((xO : ℚ).den : ZMod p) = (((xO : ℚ).den : ℕ) : O ⧸ m) := by simp [ψ]
      have hcast_num : ψ ((xO : ℚ).num : ZMod p) = (((xO : ℚ).num : ℤ) : O ⧸ m) := by simp [ψ]
      have hlhs : (((xO : ℚ).den : ℕ) : O ⧸ m) * ψ z = (((xO : ℚ).num : ℤ) : O ⧸ m) := by
        have h1 : (((xO : ℚ).den : ℕ) : O ⧸ m) * ψ (((xO : ℚ).den : ZMod p)⁻¹) = 1 := by
          rw [← hcast_den, ← map_mul, mul_inv_cancel₀ hden_ne_zmod, map_one]
        dsimp [z]
        rw [map_mul, mul_comm (ψ ((xO : ℚ).num : ZMod p)), ← mul_assoc, h1, one_mul, hcast_num]
      have hO_eq : (((xO : ℚ).den : ℕ) : O) * xO = ((xO : ℚ).num : O) := by
        apply Subtype.ext
        push_cast
        rw [mul_comm]
        exact Rat.mul_den_eq_num (xO : ℚ)
      have hrhs : (((xO : ℚ).den : ℕ) : O ⧸ m) * π xO = (((xO : ℚ).num : ℤ) : O ⧸ m) := by
        have hp := congrArg π hO_eq
        simpa [map_mul, map_natCast, map_intCast] using hp
      exact hlhs.trans hrhs.symm
    exact mul_left_cancel₀ hden_ne_res hmul_eq
  let e : ZMod p ≃+* (O ⧸ m) := RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩
  refine ⟨sd_res.map e.symm.toRingHom |> fun sd' => ?_⟩
  convert sd' using 1
  ext idx
  simp

/-!
## 3. Arbitrary `k ≥ 2` Weighted Diagonal Tao Slice-Rank Lower Bound
-/

/-- A diagonal `k`-tensor `∑_{j=0}^{d-1} w j • (e_j^{⊗ k})` with weights `w : Fin d → R`. -/
def diagKTensor (R : Type*) [CommRing R] (k d : ℕ) (w : Fin d → R) :
    PlacedTensor R (Fin k) (fun _ => d) :=
  fun idx => ∑ j : Fin d, if ∀ m : Fin k, idx m = j then w j else 0

/-- The canonical `k`-party GHZ (diagonal identity) tensor `D_{0,...,k-1}(d)`. -/
def ghzKTensor (R : Type*) [CommRing R] (k d : ℕ) :
    PlacedTensor R (Fin k) (fun _ => d) :=
  diagKTensor R k d (fun _ => 1)

lemma ghzKTensor_eval {R : Type*} [CommRing R] {k d : ℕ} (hk : 0 < k)
    (idx : Fin k → Fin d) :
    ghzKTensor R k d idx = if ∀ m : Fin k, idx m = idx ⟨0, hk⟩ then 1 else 0 := by
  dsimp [ghzKTensor, diagKTensor]
  by_cases hall : ∀ m : Fin k, idx m = idx ⟨0, hk⟩
  · rw [ite_eq_left hall, Finset.sum_eq_single (idx ⟨0, hk⟩)]
    · simp [hall]
    · intro j _ hj
      rw [ite_eq_right]
      intro h
      exact hj (h ⟨0, hk⟩).symm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hall]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    intro h
    apply hall
    intro m
    exact (h m).trans (h ⟨0, hk⟩).symm

lemma evalMultilinear_diagKTensor {R : Type*} [CommRing R] {k d : ℕ}
    (w : Fin d → R) (f : (m : Fin k) → Fin d → R) :
    evalMultilinear (diagKTensor R k d w) f = ∑ j : Fin d, w j * ∏ m : Fin k, f m j := by
  dsimp [evalMultilinear, diagKTensor]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (fun _ => j)]
  · simp
  · intro idx _ hne
    rw [ite_eq_right (fun h => hne (funext h)), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma rank_diagonal_subset {F : Type*} [Field F] {d : ℕ}
    (p : Fin d → F) (S : Finset (Fin d)) (hS : ∀ j : Fin d, p j ≠ 0 ↔ j ∈ S) :
    (Matrix.diagonal p).rank = S.card := by
  let M := Matrix.diagonal p
  have hle : M.rank ≤ S.card := by
    let L : Matrix (Fin d) {j : Fin d // j ∈ S} F := fun i j => if i = j.1 then p j.1 else 0
    let R : Matrix {j : Fin d // j ∈ S} (Fin d) F := fun j i => if j.1 = i then 1 else 0
    have hMR : M = L * R := by
      ext i k
      rw [Matrix.mul_apply]
      dsimp only [M, Matrix.diagonal_apply, L, R]
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left rfl]
        by_cases hiS : i ∈ S
        · rw [Finset.sum_eq_single ⟨i, hiS⟩]
          · simp
          · intro j _ hj
            have : j.1 ≠ i := fun h => hj (Subtype.ext h)
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hp0 : p i = 0 := by
            by_contra hne; exact hiS ((hS i).mp hne)
          rw [hp0]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : i ≠ j.1 := fun h => hiS (h ▸ j.2)
          simp [hne]
      · rw [ite_eq_right hik]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i = j.1
        · have hjk : j.1 ≠ k := fun h => hik (hij.trans h)
          simp [hjk]
        · simp [hij]
    calc M.rank = (L * R).rank := by rw [hMR]
      _ ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card {j : Fin d // j ∈ S} := Matrix.rank_le_card_width L
      _ = S.card := Fintype.card_coe S
  let L' : Matrix {j : Fin d // j ∈ S} (Fin d) F := fun j i => if i = j.1 then (p j.1)⁻¹ else 0
  let R' : Matrix (Fin d) {j : Fin d // j ∈ S} F := fun i j => if i = j.1 then 1 else 0
  have hLMR : L' * M * R' = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single j₁.1]
    · have hMR_eval : (M * R') j₁.1 j₂ = p j₁.1 * (if j₁.1 = j₂.1 then 1 else 0) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j₁.1]
        · simp [M, R']
        · intro k _ hk
          simp [M, hk.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hp_ne : p j₁.1 ≠ 0 := (hS j₁.1).mpr j₁.2
      simp only [L', ↓reduceIte, hMR_eval]
      by_cases hj : j₁ = j₂
      · subst hj; simp [inv_mul_cancel₀ hp_ne]
      · have hjv : j₁.1 ≠ j₂.1 := fun h => hj (Subtype.ext h)
        simp [hj, hjv]
    · intro i _ hi
      simp [L', hi]
    · intro hm; exact absurd (Finset.mem_univ j₁.1) hm
  have hge : S.card ≤ M.rank := by
    have h1 : (1 : Matrix {j : Fin d // j ∈ S} {j : Fin d // j ∈ S} F).rank = S.card := by
      rw [Matrix.rank_one, Fintype.card_coe]
    calc S.card = (L' * M * R').rank := by rw [hLMR, h1]
      _ ≤ (L' * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- **Tao's Generalized `k`-Tensor Slice-Rank Theorem (`k ≥ 2`, Any Field, Nonzero Diagonal):**
Any `VanishesOnSubspaces` certificate for `diagKTensor F k d w` (`w j ≠ 0`) requires
total slice count at least `d` (`d ≤ ∑ m, r m`). -/
theorem tao_vanishesOnSubspaces_diagK_ge {F : Type*} [Field F] {k d : ℕ} (hk : 2 ≤ k)
    (w : Fin d → F) (hw : ∀ j : Fin d, w j ≠ 0) (r : Fin k → ℕ)
    (hv : VanishesOnSubspaces (diagKTensor F k d w) r) :
    d ≤ ∑ m : Fin k, r m := by
  classical
  rcases hv with ⟨V₀, hcodim₀, hvan₀⟩
  let V : (m : Fin k) → Submodule F (Fin d → F) := fun m => V₀ m
  have hcodim : ∀ m : Fin k, d ≤ Module.finrank F ↥(V m) + r m := hcodim₀
  have hvan : ∀ f : (m : Fin k) → (Fin d → F),
      (∀ m : Fin k, f m ∈ V m) → evalMultilinear (diagKTensor F k d w) f = 0 := hvan₀
  have hstep : ∀ t : ℕ, (ht : t ≤ k - 2) →
      ∃ (S : Finset (Fin d)) (v : (m : Fin t) → Fin d → F),
        (∀ m : Fin t, v m ∈ V ⟨m.val, by omega⟩) ∧
        d ≤ S.card + ∑ m : Fin t, r ⟨m.val, by omega⟩ ∧
        ∀ j : Fin d, ((∏ m : Fin t, v m j) ≠ 0 ↔ j ∈ S) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Finset.univ, fun m => Fin.elim0 m, fun m => Fin.elim0 m, ?_, ?_⟩
      · simp
      · intro j; simp
    | succ t ih =>
      intro ht
      obtain ⟨S, v, hv_mem, hS_card, hS_supp⟩ := ih (Nat.le_of_succ_le ht)
      let m_cur : Fin k := ⟨t, by omega⟩
      let E_S : Submodule F (Fin d → F) :=
        { carrier := { g | ∀ j ∉ S, g j = 0 }
          add_mem' := fun hg₁ hg₂ j hj => by simp [hg₁ j hj, hg₂ j hj]
          zero_mem' := fun _ _ => rfl
          smul_mem' := fun c _ hg j hj => by simp [hg j hj] }
      let equivES : ↥E_S ≃ₗ[F] ({j : Fin d // j ∈ S} → F) :=
        { toFun := fun g j => g.1 j.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun h => ⟨fun j => if hj : j ∈ S then h ⟨j, hj⟩ else 0, fun j hj => by simp [hj]⟩
          left_inv := fun g => by
            ext j
            by_cases hj : j ∈ S
            · simp [hj]
            · simp [hj, g.2 j hj]
          right_inv := fun h => by
            ext j
            simp [j.2] }
      have hES_rank : Module.finrank F ↥E_S = S.card := by
        rw [LinearEquiv.finrank_eq equivES, Module.finrank_pi F, Fintype.card_coe]
      have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq (V m_cur) E_S
      rw [hES_rank] at hsup_inf
      have hsup_le : Module.finrank F ↥(V m_cur ⊔ E_S) ≤ d := by
        calc Module.finrank F ↥(V m_cur ⊔ E_S)
            ≤ Module.finrank F (Fin d → F) := Submodule.finrank_le _
          _ = d := by rw [Module.finrank_pi F, Fintype.card_fin]
      have hco_m := hcodim m_cur
      have hinf_ge : S.card - r m_cur ≤ Module.finrank F ↥(V m_cur ⊓ E_S) := by omega
      obtain ⟨g, hg_inf, hg_supp⟩ := exists_mem_support_card_ge_finrank (V m_cur ⊓ E_S)
      let S' : Finset (Fin d) := Finset.univ.filter fun j => g j ≠ 0
      refine ⟨S', fun m => if hm : m.val < t then v ⟨m.val, hm⟩ else g, ?_, ?_, ?_⟩
      · intro m
        by_cases hm : m.val < t
        · simp only [hm, dite_true]
          exact hv_mem ⟨m.val, hm⟩
        · have hm_eq : m.val = t := by omega
          simp only [hm, dite_false]
          have heq_m : (⟨m.val, (by omega : m.val < k)⟩ : Fin k) = m_cur := Fin.ext hm_eq
          rw [heq_m]
          exact hg_inf.1
      · have hsum_succ : (∑ m : Fin (t + 1), r ⟨m.val, by omega⟩) =
            (∑ m : Fin t, r ⟨m.val, by omega⟩) + r m_cur := by
          rw [Fin.sum_univ_castSucc]
          congr 1
        rw [hsum_succ]
        have : S.card - r m_cur ≤ S'.card := hinf_ge.trans hg_supp
        omega
      · intro j
        have hprod_split :
            (∏ m : Fin (t + 1), (if hm : m.val < t then v ⟨m.val, hm⟩ else g) j) =
              (∏ m : Fin t, v m j) * g j := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun m _ => ?_
            simp [m.isLt]
          · simp
        rw [hprod_split, mul_ne_zero_iff, hS_supp j]
        constructor
        · rintro ⟨_, hgj⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩
        · intro hjS'
          have hgj : g j ≠ 0 := (Finset.mem_filter.mp hjS').2
          have hjS : j ∈ S := by
            by_contra hnot
            exact hgj (hg_inf.2 j hnot)
          exact ⟨hjS, hgj⟩
  obtain ⟨S, v, hv_mem, hS_card, hS_supp⟩ := hstep (k - 2) le_rfl
  let m₁ : Fin k := ⟨k - 2, by omega⟩
  let m₂ : Fin k := ⟨k - 1, by omega⟩
  have hm₁₂ : m₁ ≠ m₂ := by intro h; have := congrArg Fin.val h; dsimp [m₁, m₂] at this; omega
  have hm_lt : ∀ m : Fin (k - 2), (⟨m.val, by omega⟩ : Fin k) ≠ m₁ ∧
      (⟨m.val, by omega⟩ : Fin k) ≠ m₂ := by
    intro m
    constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp [m₁, m₂] at this <;> omega
  let p : Fin d → F := fun j => w j * ∏ m : Fin (k - 2), v m j
  have hp_supp : ∀ j : Fin d, p j ≠ 0 ↔ j ∈ S := fun j => by
    dsimp [p]
    simp only [mul_eq_zero, ← ne_eq, hw j, false_or]
    exact hS_supp j
  let M : Matrix (Fin d) (Fin d) F := Matrix.diagonal p
  have hM_rank : M.rank = S.card := rank_diagonal_subset p S hp_supp
  have hvan_mat : ∀ x ∈ V m₁, ∀ y ∈ V m₂, dotProduct x (M.mulVec y) = 0 := by
    intro x hx y hy
    let f : (m : Fin k) → (Fin d → F) := fun m =>
      if hlt : m.val < k - 2 then v ⟨m.val, hlt⟩
      else if hm1 : m = m₁ then x
      else y
    have hf_mem : ∀ m : Fin k, f m ∈ V m := by
      intro m
      by_cases hlt : m.val < k - 2
      · simp only [f, hlt, dite_true]; exact hv_mem ⟨m.val, hlt⟩
      · by_cases hm1 : m = m₁
        · subst hm1; simp only [f, hlt, dite_false]; exact hx
        · have hm1_val : m.val ≠ k - 2 := fun h => hm1 (Fin.ext h)
          have hm2 : m = m₂ := by apply Fin.ext; change m.val = k - 1; omega
          subst hm2; simp only [f, hlt, dite_false, hm1]; exact hy
    have h0 := hvan f hf_mem
    rw [evalMultilinear_diagKTensor] at h0
    have hprod_eq : ∀ j : Fin d,
        w j * (∏ m : Fin k, f m j) = x j * (M.mulVec y j) := by
      intro j
      have hsplit : (∏ m : Fin k, f m j) =
          (∏ m : Fin (k - 2), v m j) * (x j * y j) := by
        have hk_eq : k = (k - 2) + 2 := by omega
        have heq_f : ∀ m : Fin k, f m j =
            if hlt : m.val < k - 2 then v ⟨m.val, hlt⟩ j
            else if m = m₁ then x j else y j := fun m => by
          dsimp [f]; split_ifs <;> rfl
        have hstep1 : (∏ m : Fin k, f m j) =
            (∏ m ∈ Finset.univ.erase m₂, f m j) * f m₂ j :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₂)).symm.trans (mul_comm _ _)
        have hstep2 : (∏ m ∈ Finset.univ.erase m₂, f m j) =
            (∏ m ∈ (Finset.univ.erase m₂).erase m₁, f m j) * f m₁ j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hm₁₂, Finset.mem_univ m₁⟩)).symm.trans
            (mul_comm _ _)
        have hpre : (∏ m ∈ (Finset.univ.erase m₂).erase m₁, f m j) =
            ∏ m : Fin (k - 2), v m j := by
          refine Finset.prod_bij (fun m hm => ⟨m.val, by
              have h1 := (Finset.mem_erase.mp hm).1
              have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
              have hm1v : m.val ≠ k - 2 := fun hh => h1 (Fin.ext hh)
              have hm2v : m.val ≠ k - 1 := fun hh => h2 (Fin.ext hh)
              omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a b _ _ hab => Fin.ext (congrArg (Fin.val : Fin (k - 2) → ℕ) hab))
            (fun b _ => ⟨⟨b.val, by omega⟩,
              Finset.mem_erase.mpr ⟨(hm_lt b).1, Finset.mem_erase.mpr ⟨(hm_lt b).2, Finset.mem_univ _⟩⟩,
              Fin.ext rfl⟩)
            (fun m hm => by
              have h1 := (Finset.mem_erase.mp hm).1
              have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
              have hlt : m.val < k - 2 := by
                have hm1v : m.val ≠ k - 2 := fun hh => h1 (Fin.ext hh)
                have hm2v : m.val ≠ k - 1 := fun hh => h2 (Fin.ext hh)
                omega
              simp [f, hlt])
        have hm1_val : f m₁ j = x j := by
          have : ¬ m₁.val < k - 2 := by dsimp [m₁]; omega
          simp [f, this]
        have hm2_val : f m₂ j = y j := by
          have : ¬ m₂.val < k - 2 := by dsimp [m₂]; omega
          simp [f, this, hm₁₂.symm]
        rw [hstep1, hstep2, hpre, hm1_val, hm2_val]
        ring
      rw [hsplit]
      simp [M, Matrix.mulVec_diagonal, p]
      ring
    simp only [dotProduct]
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ => (hprod_eq j).symm
  obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl (V m₁)
  obtain ⟨U₂, hU₂⟩ := Submodule.exists_isCompl (V m₂)
  have hU₁_rank : Module.finrank F U₁ ≤ r m₁ := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (V m₁) U₁
    rw [hU₁.sup_eq_top, hU₁.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi F, Fintype.card_fin] at hs
    have hco1 := hcodim m₁
    omega
  have hU₂_rank : Module.finrank F U₂ ≤ r m₂ := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (V m₂) U₂
    rw [hU₂.sup_eq_top, hU₂.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi F, Fintype.card_fin] at hs
    have hco2 := hcodim m₂
    omega
  let Tlin : (Fin d → F) →ₗ[F] (Fin d → F) := M.mulVecLin
  have hrange_eq : LinearMap.range Tlin =
      Submodule.map Tlin (V m₂) ⊔ Submodule.map Tlin U₂ := by
    rw [← Submodule.map_sup, hU₂.sup_eq_top, Submodule.map_top]
  have hV₂_le : Module.finrank F (Submodule.map Tlin (V m₂)) ≤ Module.finrank F U₁ := by
    let bU₁ := Module.finBasis F U₁
    let annProj : ↥(Submodule.map Tlin (V m₂)) →ₗ[F] (Fin (Module.finrank F U₁) → F) :=
      { toFun := fun z i => dotProduct (bU₁ i).1 z.1
        map_add' := fun z₁ z₂ => by ext i; simp [dotProduct_add]
        map_smul' := fun c z => by ext i; simp [dotProduct_smul] }
    have hinj : Function.Injective annProj := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      ext i
      rcases z with ⟨zval, y, hyV, rfl⟩
      have hb0 : ∀ k : Fin (Module.finrank F U₁), dotProduct (bU₁ k).1 (Tlin y) = 0 :=
        fun k => congrFun hz k
      have hu0 : ∀ u ∈ U₁, dotProduct u (Tlin y) = 0 := by
        intro u hu
        let u' : U₁ := ⟨u, hu⟩
        have hrepr : (∑ k : Fin (Module.finrank F U₁), bU₁.repr u' k • (bU₁ k).1) = u := by
          have := congrArg (fun x : U₁ => (x : Fin d → F)) (bU₁.sum_repr u')
          rw [Submodule.coe_sum] at this
          simpa using this
        rw [← hrepr, sum_dotProduct]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [smul_dotProduct, hb0 k, smul_zero]
      have hv0 : ∀ x ∈ V m₁, dotProduct x (Tlin y) = 0 := fun x hx => hvan_mat x hx y hyV
      have he_mem : (Pi.single i (1 : F) : Fin d → F) ∈ V m₁ ⊔ U₁ := by
        rw [hU₁.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨x, hx, u, hu, hxu⟩ := Submodule.mem_sup.mp he_mem
      have hdot : dotProduct (Pi.single i (1 : F)) (Tlin y) = 0 := by
        rw [← hxu, add_dotProduct, hv0 x hx, hu0 u hu, add_zero]
      simpa using hdot
    calc Module.finrank F (Submodule.map Tlin (V m₂))
        ≤ Module.finrank F (Fin (Module.finrank F U₁) → F) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = Module.finrank F U₁ := by rw [Module.finrank_pi F, Fintype.card_fin]
  have hU₂_le : Module.finrank F (Submodule.map Tlin U₂) ≤ Module.finrank F U₂ :=
    Submodule.finrank_map_le Tlin U₂
  have hM_le : M.rank ≤ r m₁ + r m₂ := by
    rw [← Matrix.finrank_range_mulVecLin]
    change Module.finrank F (LinearMap.range Tlin) ≤ r m₁ + r m₂
    rw [hrange_eq]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.map Tlin (V m₂)) (Submodule.map Tlin U₂)
    omega
  have hsum_all : (∑ m : Fin k, r m) =
      (∑ m : Fin (k - 2), r ⟨m.val, by omega⟩) + r m₁ + r m₂ := by
    have heq_sub : (∑ m : Fin (k - 2), r ⟨m.val, by omega⟩) =
        ∑ m ∈ (Finset.univ.erase m₂).erase m₁, r m := by
      symm
      refine Finset.sum_bij (fun m hm => ⟨m.val, by
          have h1 := (Finset.mem_erase.mp hm).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          have hm1v : m.val ≠ k - 2 := fun hh => h1 (Fin.ext hh)
          have hm2v : m.val ≠ k - 1 := fun hh => h2 (Fin.ext hh)
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ hab => Fin.ext (congrArg (Fin.val : Fin (k - 2) → ℕ) hab))
        (fun b _ => ⟨⟨b.val, by omega⟩,
          Finset.mem_erase.mpr ⟨(hm_lt b).1, Finset.mem_erase.mpr ⟨(hm_lt b).2, Finset.mem_univ _⟩⟩,
          Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [heq_sub]
    have h1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ m₂)
    have h2 := Finset.add_sum_erase (Finset.univ.erase m₂) r
      (Finset.mem_erase.mpr ⟨hm₁₂, Finset.mem_univ m₁⟩)
    omega
  rw [hsum_all]
  omega

/-- **Tao's Generalized `k`-Party GHZ Slice-Rank Lower Bound (`k ≥ 2`, Any Field):** -/
theorem tao_sliceRank_ghzK_ge {F : Type*} [Field F] {k d : ℕ} (hk : 2 ≤ k)
    (r : Fin k → ℕ) (sd : KSliceDecomp (ghzKTensor F k d) r) :
    d ≤ ∑ m : Fin k, r m :=
  tao_vanishesOnSubspaces_diagK_ge hk (fun _ => 1) (fun _ => one_ne_zero) r
    (kSliceDecomp_implies_vanishesOnSubspaces sd)

/-!
## 4. Universal `mod p^q` Rigidity & Complex `littleCW4` Obstruction
-/

/-- **Unconditional Characteristic-0 `mod p` `k`-Tensor Slice-Rank Rigidity:**
For any field `K` of characteristic `0`, any prime `p`, any `k ≥ 2`, and any integral `k`-tensor
`T_int ≡ ghzKTensor (mod p)`, every `K`-slice decomposition of `T_int` requires at least `d`
slices (`d ≤ ∑ m, r m`). -/
theorem modp_charZero_sliceRank_ghzK_ge (K : Type*) [Field K] [CharZero K]
    (p : ℕ) (hp : p.Prime) {k d : ℕ} (hk : 2 ≤ k)
    (T_int : PlacedTensor ℤ (Fin k) (fun _ => d))
    (hmod : ∀ idx, (T_int idx : ZMod p) = ghzKTensor (ZMod p) k d idx)
    (r : Fin k → ℕ) (sd : KSliceDecomp (fun idx => (T_int idx : K)) r) :
    d ≤ ∑ m : Fin k, r m := by
  obtain ⟨O, hpm, ⟨sd_res⟩⟩ := chevalley_sliceRank_reduction K p hp T_int r sd
  let m := IsLocalRing.maximalIdeal O
  let : Field (O ⧸ m) := Ideal.Quotient.field m
  let : CharP (O ⧸ m) p := charP_valuation_quotient O p hp hpm
  let : Fact p.Prime := ⟨hp⟩
  let ψ : ZMod p →+* (O ⧸ m) := ZMod.castHom dvd_rfl (O ⧸ m)
  have hcast : ∀ idx : Fin k → Fin d,
      (T_int idx : O ⧸ m) = ghzKTensor (O ⧸ m) k d idx := by
    intro idx
    have hψ : ψ (T_int idx : ZMod p) = ψ (ghzKTensor (ZMod p) k d idx) :=
      congrArg ψ (hmod idx)
    have hl : ψ (T_int idx : ZMod p) = (T_int idx : O ⧸ m) := by simp [ψ]
    have hr : ψ (ghzKTensor (ZMod p) k d idx) = ghzKTensor (O ⧸ m) k d idx := by
      simp [ghzKTensor, diagKTensor]
    exact hl.symm.trans (hψ.trans hr)
  have hsd' : KSliceDecomp (ghzKTensor (O ⧸ m) k d) r := by
    convert sd_res using 1
    ext idx
    exact (hcast idx).symm
  exact tao_sliceRank_ghzK_ge hk r hsd'

/-- **General Prime `mod p` `Fin 3` `SliceDecomp` Rigidity Over Any Characteristic-0 Field:** -/
theorem mod_prime_charZero_field_sliceRank_ge (K : Type*) [Field K] [CharZero K]
    (p : ℕ) (hp : p.Prime) {d a b c : ℕ}
    (T_int : PlacedTensor ℤ (Fin 3) (fun _ => d))
    (hmod : ∀ idx, (T_int idx : ZMod p) = ghz3Tensor (ZMod p) d idx)
    (sd : SliceDecomp (fun idx => (T_int idx : K)) a b c) :
    d ≤ a + b + c := by
  let r : Fin 3 → ℕ := ![a, b, c]
  have hr0 : r 0 = a := rfl
  have hr1 : r 1 = b := rfl
  have hr2 : r 2 = c := rfl
  let uFn : (m : Fin 3) → Fin (r m) → Fin d → K
    | ⟨0, _⟩ => sd.u
    | ⟨1, _⟩ => sd.v
    | ⟨2, _⟩ => sd.w
  let AFn : (m : Fin 3) → Fin (r m) → ((s : {s : Fin 3 // s ≠ m}) → Fin d) → K
    | 0 => fun α jc => sd.A α (jc ⟨1, by decide⟩) (jc ⟨2, by decide⟩)
    | 1 => fun β jc => sd.B β (jc ⟨0, by decide⟩) (jc ⟨2, by decide⟩)
    | 2 => fun γ jc => sd.C γ (jc ⟨0, by decide⟩) (jc ⟨1, by decide⟩)
  let ksd : KSliceDecomp (fun idx => (T_int idx : K)) r :=
    ⟨uFn, AFn, fun idx => by
      have hid : idx = idx3d (idx 0) (idx 1) (idx 2) := by
        ext s; fin_cases s <;> rfl
      have h0 : (T_int idx : K) = (T_int (idx3d (idx 0) (idx 1) (idx 2)) : K) := by
        rw [← hid]
      rw [h0, sd.eq_sum (idx 0) (idx 1) (idx 2), Fin.sum_univ_three]
      rfl⟩
  have hmodK : ∀ idx : Fin 3 → Fin d, (T_int idx : ZMod p) = ghzKTensor (ZMod p) 3 d idx := by
    intro idx
    rw [hmod idx, ghzKTensor_eval (by norm_num)]
    dsimp [ghz3Tensor]
    have hiff : (idx 0 = idx 1 ∧ idx 1 = idx 2) ↔ (∀ m : Fin 3, idx m = idx ⟨0, by norm_num⟩) := by
      constructor
      · rintro ⟨h01, h12⟩ m; fin_cases m <;> [rfl; exact h01.symm; exact h12.symm.trans h01.symm]
      · intro h; exact ⟨(h 0).trans (h 1).symm, (h 1).trans (h 2).symm⟩
    simp [hiff]
  have hge := modp_charZero_sliceRank_ghzK_ge K p hp (k := 3) (d := d) (by norm_num) T_int hmodK r ksd
  rw [Fin.sum_univ_three] at hge
  simpa [r] using hge

/-- **Unconditional Complex `mod p^q` `k`-Party GHZ Slice-Rank Rigidity (`k ≥ 2`, `q ≥ 1`):** -/
theorem modp_complex_sliceRank_ghzK_ge (p : ℕ) (hp : p.Prime) {k d q : ℕ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) (G_int : PlacedTensor ℤ (Fin k) (fun _ => d)) (r : Fin k → ℕ)
    (sd : KSliceDecomp (fun idx => (ghzKTensor ℤ k d idx : ℂ) + (p : ℂ) ^ q * (G_int idx : ℂ)) r) :
    d ≤ ∑ m : Fin k, r m := by
  let T_int : PlacedTensor ℤ (Fin k) (fun _ => d) :=
    fun idx => ghzKTensor ℤ k d idx + (p : ℤ) ^ q * G_int idx
  have hmod : ∀ idx, (T_int idx : ZMod p) = ghzKTensor (ZMod p) k d idx := by
    intro idx
    simp [T_int, ghzKTensor, diagKTensor, zero_pow (by omega : q ≠ 0)]
  have hsd' : KSliceDecomp (fun idx => (T_int idx : ℂ)) r := by
    convert sd using 1
    ext idx
    dsimp [T_int]
    push_cast
    ring
  exact modp_charZero_sliceRank_ghzK_ge ℂ p hp hk T_int hmod r hsd'

/-- Explicit `1 + 1 + 1 + 1 = 4` slice decomposition of `littleCW4 d`. -/
def littleCW4_has_kSliceDecomp_four (d : ℕ) :
    KSliceDecomp (littleCW4 d) (fun _ => 1) where
  u _ _ j := if j.val = 0 then 1 else 0
  A m _ jc :=
    if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ m}, (jc s).val = v then 1 else 0
  eq_sum idx := by
    classical
    dsimp [littleCW4]
    rw [Fin.sum_univ_four]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have ht0 : (if (idx 0).val = 0 then (1 : ℂ) else 0) *
        (if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 0}, (idx s.1).val = v then (1 : ℂ) else 0) =
        if (idx 0).val = 0 ∧ 0 < (idx 1).val ∧ (idx 1).val = (idx 2).val ∧ (idx 2).val = (idx 3).val
        then 1 else 0 := by
      have heqv : (∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 0}, (idx s.1).val = v) ↔
          (0 < (idx 1).val ∧ (idx 1).val = (idx 2).val ∧ (idx 2).val = (idx 3).val) := by
        constructor
        · rintro ⟨v, hv, hall⟩
          have h1 : (idx 1).val = v := hall ⟨1, by decide⟩
          have h2 : (idx 2).val = v := hall ⟨2, by decide⟩
          have h3 : (idx 3).val = v := hall ⟨3, by decide⟩
          exact ⟨h1 ▸ hv, h1.trans h2.symm, h2.trans h3.symm⟩
        · rintro ⟨hpos, h12, h23⟩
          refine ⟨(idx 1).val, hpos, fun ⟨s, hs⟩ => ?_⟩
          fin_cases s
          · exact absurd rfl hs
          · rfl
          · exact h12.symm
          · exact (h12.trans h23).symm
      rw [if_congr heqv rfl rfl]
      by_cases h0 : (idx 0).val = 0 <;> by_cases hpos : 0 < (idx 1).val ∧ (idx 1).val = (idx 2).val ∧ (idx 2).val = (idx 3).val <;>
        simp [h0, hpos]
    have ht1 : (if (idx 1).val = 0 then (1 : ℂ) else 0) *
        (if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 1}, (idx s.1).val = v then (1 : ℂ) else 0) =
        if (idx 1).val = 0 ∧ 0 < (idx 0).val ∧ (idx 0).val = (idx 2).val ∧ (idx 2).val = (idx 3).val
        then 1 else 0 := by
      have heqv : (∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 1}, (idx s.1).val = v) ↔
          (0 < (idx 0).val ∧ (idx 0).val = (idx 2).val ∧ (idx 2).val = (idx 3).val) := by
        constructor
        · rintro ⟨v, hv, hall⟩
          have h0 : (idx 0).val = v := hall ⟨0, by decide⟩
          have h2 : (idx 2).val = v := hall ⟨2, by decide⟩
          have h3 : (idx 3).val = v := hall ⟨3, by decide⟩
          exact ⟨h0 ▸ hv, h0.trans h2.symm, h2.trans h3.symm⟩
        · rintro ⟨hpos, h02, h23⟩
          refine ⟨(idx 0).val, hpos, fun ⟨s, hs⟩ => ?_⟩
          fin_cases s
          · rfl
          · exact absurd rfl hs
          · exact h02.symm
          · exact (h02.trans h23).symm
      rw [if_congr heqv rfl rfl]
      by_cases h1 : (idx 1).val = 0 <;> by_cases hpos : 0 < (idx 0).val ∧ (idx 0).val = (idx 2).val ∧ (idx 2).val = (idx 3).val <;>
        simp [h1, hpos]
    have ht2 : (if (idx 2).val = 0 then (1 : ℂ) else 0) *
        (if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 2}, (idx s.1).val = v then (1 : ℂ) else 0) =
        if (idx 2).val = 0 ∧ 0 < (idx 0).val ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 3).val
        then 1 else 0 := by
      have heqv : (∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 2}, (idx s.1).val = v) ↔
          (0 < (idx 0).val ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 3).val) := by
        constructor
        · rintro ⟨v, hv, hall⟩
          have h0 : (idx 0).val = v := hall ⟨0, by decide⟩
          have h1 : (idx 1).val = v := hall ⟨1, by decide⟩
          have h3 : (idx 3).val = v := hall ⟨3, by decide⟩
          exact ⟨h0 ▸ hv, h0.trans h1.symm, h1.trans h3.symm⟩
        · rintro ⟨hpos, h01, h13⟩
          refine ⟨(idx 0).val, hpos, fun ⟨s, hs⟩ => ?_⟩
          fin_cases s
          · rfl
          · exact h01.symm
          · exact absurd rfl hs
          · exact (h01.trans h13).symm
      rw [if_congr heqv rfl rfl]
      by_cases h2 : (idx 2).val = 0 <;> by_cases hpos : 0 < (idx 0).val ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 3).val <;>
        simp [h2, hpos]
    have ht3 : (if (idx 3).val = 0 then (1 : ℂ) else 0) *
        (if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 3}, (idx s.1).val = v then (1 : ℂ) else 0) =
        if (idx 3).val = 0 ∧ 0 < (idx 0).val ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val
        then 1 else 0 := by
      have heqv : (∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 3}, (idx s.1).val = v) ↔
          (0 < (idx 0).val ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val) := by
        constructor
        · rintro ⟨v, hv, hall⟩
          have h0 : (idx 0).val = v := hall ⟨0, by decide⟩
          have h1 : (idx 1).val = v := hall ⟨1, by decide⟩
          have h2 : (idx 2).val = v := hall ⟨2, by decide⟩
          exact ⟨h0 ▸ hv, h0.trans h1.symm, h1.trans h2.symm⟩
        · rintro ⟨hpos, h01, h12⟩
          refine ⟨(idx 0).val, hpos, fun ⟨s, hs⟩ => ?_⟩
          fin_cases s
          · rfl
          · exact h01.symm
          · exact (h01.trans h12).symm
          · exact absurd rfl hs
      rw [if_congr heqv rfl rfl]
      by_cases h3 : (idx 3).val = 0 <;> by_cases hpos : 0 < (idx 0).val ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val <;>
        simp [h3, hpos]
    change _ =
      ((if (idx 0).val = 0 then (1 : ℂ) else 0) *
          (if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 0}, (idx s.1).val = v then 1 else 0) +
        (if (idx 1).val = 0 then 1 else 0) *
          (if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 1}, (idx s.1).val = v then 1 else 0) +
        (if (idx 2).val = 0 then 1 else 0) *
          (if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 2}, (idx s.1).val = v then 1 else 0) +
        (if (idx 3).val = 0 then 1 else 0) *
          (if ∃ v : ℕ, 0 < v ∧ ∀ s : {s : Fin 4 // s ≠ 3}, (idx s.1).val = v then 1 else 0))
    rw [ht0, ht1, ht2, ht3]
    by_cases hc0 : (idx 0).val = 0 ∧ 0 < (idx 1).val ∧
        (idx 1).val = (idx 2).val ∧ (idx 2).val = (idx 3).val
    · rw [ite_eq_left (Or.inl hc0), ite_eq_left hc0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    · by_cases hc1 : (idx 1).val = 0 ∧ 0 < (idx 0).val ∧
          (idx 0).val = (idx 2).val ∧ (idx 2).val = (idx 3).val
      · rw [ite_eq_left (Or.inr (Or.inl hc1)), ite_eq_right hc0, ite_eq_left hc1, ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
      · by_cases hc2 : (idx 2).val = 0 ∧ 0 < (idx 0).val ∧
            (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 3).val
        · rw [ite_eq_left (Or.inr (Or.inr (Or.inl hc2))), ite_eq_right hc0, ite_eq_right hc1, ite_eq_left hc2, ite_eq_right (by omega)]
          ring
        · by_cases hc3 : (idx 3).val = 0 ∧ 0 < (idx 0).val ∧
              (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val
          · rw [ite_eq_left (Or.inr (Or.inr (Or.inr hc3))), ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3]
            ring
          · rw [ite_eq_right (by tauto), ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
            ring

/-- **Unconditional `mod p^q` Complex Non-Degeneracy of `littleCW4` (`d ≥ 5`):**
For every prime `p`, `q ≥ 1`, `d ≥ 5`, and integral noise `G_int`, NO sitewise complex linear
restriction `PlacedTensor.restrict f (littleCW4 d)` can equal `Y₄ + p^q • G_int` over `ℂ`. -/
theorem modp_littleCW4_ne_restrict_ghz4 (p : ℕ) (hp : p.Prime) {d q : ℕ}
    (hd : 5 ≤ d) (hq : 1 ≤ q) (G_int : PlacedTensor ℤ (Fin 4) (fun _ => d))
    (f : ∀ _x : Fin 4, Matrix (Fin d) (Fin d) ℂ) :
    PlacedTensor.restrict f (littleCW4 d) ≠
      fun idx => (ghzKTensor ℤ 4 d idx : ℂ) + (p : ℂ) ^ q * (G_int idx : ℂ) := by
  intro heq
  have hsd : KSliceDecomp
      (fun idx => (ghzKTensor ℤ 4 d idx : ℂ) + (p : ℂ) ^ q * (G_int idx : ℂ))
      (fun _ => 1) := by
    rw [← heq]
    exact (littleCW4_has_kSliceDecomp_four d).restrict f
  have hge := modp_complex_sliceRank_ghzK_ge p hp (k := 4) (d := d) (q := q)
    (by norm_num) hq G_int (fun _ => 1) hsd
  simp at hge
  omega

/-- Alias using `PlacedTensor.sharedIndex Finset.univ d` directly matching Sprint B naming. -/
theorem mod_prime_cw4_not_restrict_ghz4 (p : ℕ) (hp : p.Prime) {d q : ℕ}
    (hd : 5 ≤ d) (hq : 1 ≤ q) (G_int : PlacedTensor ℤ (Fin 4) (fun _ => d)) :
    ¬ ∃ f : ∀ _x : Fin 4, Matrix (Fin d) (Fin d) ℂ,
      (fun idx =>
        (PlacedTensor.sharedIndex (R := ℂ) (Finset.univ : Finset (Fin 4)) d
          (fun x => Fin.cast (ite_eq_left (Finset.mem_univ x)).symm (idx x))) +
        (p : ℂ) ^ q * (G_int idx : ℂ)) =
      PlacedTensor.restrict f (littleCW4 d) := by
  rintro ⟨f, hf⟩
  have heq : (fun idx : Fin 4 → Fin d =>
      (ghzKTensor ℤ 4 d idx : ℂ) + (p : ℂ) ^ q * (G_int idx : ℂ)) =
      PlacedTensor.restrict f (littleCW4 d) := by
    rw [← hf]
    ext idx
    congr 1
    have hsi : PlacedTensor.sharedIndex (R := ℂ) (Finset.univ : Finset (Fin 4)) d
        (fun x => Fin.cast (ite_eq_left (Finset.mem_univ x)).symm (idx x)) =
        (ghzKTensor ℤ 4 d idx : ℂ) := by
      dsimp [PlacedTensor.sharedIndex]
      rw [ghzKTensor_eval (by norm_num)]
      push_cast
      by_cases hall : ∀ m : Fin 4, idx m = idx 0
      · rw [ite_eq_left hall, Finset.sum_eq_single (idx 0)]
        · simp [hall]
        · intro k _ hk
          rw [ite_eq_right]
          intro h
          have h0 := h 0 (Finset.mem_univ _)
          exact hk (Fin.ext (by simpa using h0.symm))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hall]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right]
        intro h
        apply hall
        intro m
        have hm := h m (Finset.mem_univ _)
        have h0 := h 0 (Finset.mem_univ _)
        exact Fin.ext (by simpa using hm.trans h0.symm)
    rw [hsi]
  exact modp_littleCW4_ne_restrict_ghz4 p hp hd hq G_int f heq.symm

end ATG.Tier3
