module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
open scoped BigOperators Matrix RealInnerProductSpace
open InnerProductSpace

namespace ATG.Tier1

/-!
## 1. Explicit Smith Normal Form Certificate over `ℤ`
Rather than trusting a black-box SNF function, we certify the unimodular equivalence
`P * M * Q = diag(d)` directly using `Matrix.GeneralLinearGroup _ ℤ`, which guarantees
`det P = ±1` and `det Q = ±1` over `ℤ`.
-/

/-- The rectangular `m × n` integer matrix placing `d : Fin r → ℕ` along the top-left diagonal. -/
def snfDiag {m n r : ℕ} (_hm : r ≤ m) (_hn : r ≤ n) (d : Fin r → ℕ) :
    Matrix (Fin m) (Fin n) ℤ :=
  fun i j =>
    if h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then
      (d ⟨i.val, h.2⟩ : ℤ)
    else 0

/-- An audit-transparent certificate that `M` has rank `r` and positive Smith invariant
factors `d₀ ∣ d₁ ∣ ... ∣ d_{r-1}`. Provably constructible from `Submodule.smithNormalForm`. -/
structure SNFCertificate {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (r : ℕ) (d : Fin r → ℕ) where
  hr_pos : 0 < r
  hm     : r ≤ m
  hn     : r ≤ n
  hpos   : ∀ i : Fin r, 0 < d i
  hdvd   : ∀ i j : Fin r, i ≤ j → d i ∣ d j
  P      : Matrix.GeneralLinearGroup (Fin m) ℤ
  Q      : Matrix.GeneralLinearGroup (Fin n) ℤ
  heq    : P.1 * M * Q.1 = snfDiag hm hn d

/-- Squared Frobenius norm of an `m × n` integer matrix as a real number. -/
def frobeniusNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ((M i j : ℝ) ^ 2)

/-- Product of all Smith invariant factors `Δ_SNF = ∏ᵢ dᵢ`. -/
def snfProduct {r : ℕ} (d : Fin r → ℕ) : ℕ :=
  ∏ i : Fin r, d i

/-!
## 2. Local Prime Profile & Bruhat–Tits Building Coordinates
At each prime `p`, the `p`-adic valuation tuple `a_p(i) = v_p(d_i)` satisfies
`a_p(0) ≤ a_p(1) ≤ ... ≤ a_p(r-1)` and defines a dominant coweight (chamber displacement)
in the Bruhat–Tits building of `GL_r(ℚ_p)` (modulo scalar center `PGL_r(ℚ_p)`).
-/

/-- The `p`-adic valuation exponent `a_{p,i} = v_p(d_i)` of the `i`-th Smith factor. -/
def snfValuation {r : ℕ} (d : Fin r → ℕ) (p : ℕ) (i : Fin r) : ℕ :=
  (d i).factorization p

/-- In `PGL_r(ℚ_p)`, the Bruhat–Tits tree/building radial chamber distance from the standard
`ℤ_p^r` lattice is the spread between extremal invariant-factor valuations `a_{p,r-1} - a_{p,0}`.
For `r = 2`, this is the exact combinatorial edge distance on the `(p+1)`-valent Bruhat–Tits tree. -/
def bruhatTitsSpan {r : ℕ} (hr : 0 < r) (d : Fin r → ℕ) (p : ℕ) : ℕ :=
  snfValuation d p ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ -
  snfValuation d p ⟨0, hr⟩

/-- ATG's local `p`-adic rank functional `L_p(M) = log₂ (∑_{i=1}^r p^{-a_{p,i}})`.
Notice that when `p ∤ Δ_SNF`, every `a_{p,i} = 0`, so `L_p(M) = log₂ r`. -/
def localScore {r : ℕ} (d : Fin r → ℕ) (p : ℕ) : ℝ :=
  Real.logb 2 (∑ i : Fin r, ((p : ℝ) ^ (-(snfValuation d p i : ℤ))))

/-- Local rank deficit at prime `p`: `δ_p(M) = log₂ r - L_p(M) ≥ 0`.
Supported strictly on the finite set of prime divisors of `snfProduct d`. -/
def localDeficit {r : ℕ} (d : Fin r → ℕ) (p : ℕ) : ℝ :=
  Real.logb 2 (r : ℝ) - localScore d p

/-- Finite support of primes dividing at least one Smith factor. -/
def activePrimes {r : ℕ} (d : Fin r → ℕ) : Finset ℕ :=
  (snfProduct d).primeFactors

/-!
## 3. Tier 1 Core Theorems (No custom axioms, pure Mathlib targets)
-/

private lemma snfProduct_pos {r : ℕ} {d : Fin r → ℕ} (hpos : ∀ i, 0 < d i) :
    0 < snfProduct d :=
  Finset.prod_pos fun i _ => hpos i

private lemma prime_term_pos {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
  zpow_pos (Nat.cast_pos.mpr hp.pos) _

private lemma prime_term_le_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))

private lemma localDeficit_nonneg {r : ℕ} {d : Fin r → ℕ}
    (hr : 0 < r) {p : ℕ} (hp : p.Prime) :
    0 ≤ localDeficit d p := by
  unfold localDeficit localScore
  have hsum_pos : 0 < ∑ i : Fin r, (p : ℝ) ^ (-(snfValuation d p i : ℤ)) :=
    Finset.sum_pos (fun i _ => prime_term_pos hp _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hsum_le : ∑ i : Fin r, (p : ℝ) ^ (-(snfValuation d p i : ℤ)) ≤ (r : ℝ) := by
    calc
      ∑ i : Fin r, (p : ℝ) ^ (-(snfValuation d p i : ℤ))
          ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ => prime_term_le_one hp _
      _ = (r : ℝ) := by simp
  exact sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num) hsum_pos hsum_le)

/-- Support lemma: outside `activePrimes d`, the local rank deficit vanishes identically. -/
theorem localDeficit_eq_zero_of_not_mem {r : ℕ} {d : Fin r → ℕ}
    (_hr : 0 < r) (hpos : ∀ i, 0 < d i) {p : ℕ} (hp : p.Prime)
    (hmem : p ∉ activePrimes d) :
    localDeficit d p = 0 := by
  have hprod_ne : snfProduct d ≠ 0 := (snfProduct_pos hpos).ne'
  have hndvd_prod : ¬ p ∣ snfProduct d := by
    intro hdvd
    exact hmem (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hprod_ne⟩)
  have hval_zero : ∀ i : Fin r, snfValuation d p i = 0 := by
    intro i
    have hndvd_i : ¬ p ∣ d i := fun hi =>
      hndvd_prod (hi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    exact Nat.factorization_eq_zero_of_not_dvd hndvd_i
  unfold localDeficit localScore
  simp [hval_zero]

/-- Bruhat–Tits nontriviality: on `GL_2`, a nonzero local rank deficit mod scalars detects
displacement off the base vertex of the Bruhat–Tits tree `𝒯_p`. -/
theorem localDeficit_pos_of_bruhatTitsSpan_pos {r : ℕ} {d : Fin r → ℕ}
    (hr : 0 < r) {p : ℕ} (hp : p.Prime) (hbt : 0 < bruhatTitsSpan hr d p) :
    0 < localDeficit d p := by
  unfold bruhatTitsSpan at hbt
  set i_top : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hval_pos : 0 < snfValuation d p i_top := by omega
  have htop_lt_one : (p : ℝ) ^ (-(snfValuation d p i_top : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpow : (1 : ℝ) < (p : ℝ) ^ snfValuation d p i_top :=
      one_lt_pow₀ hp1 hval_pos.ne'
    exact inv_lt_one_of_one_lt₀ hpow
  have hsum_pos : 0 < ∑ i : Fin r, (p : ℝ) ^ (-(snfValuation d p i : ℤ)) :=
    Finset.sum_pos (fun i _ => prime_term_pos hp _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ i : Fin r, (p : ℝ) ^ (-(snfValuation d p i : ℤ)) < (r : ℝ) := by
    calc
      ∑ i : Fin r, (p : ℝ) ^ (-(snfValuation d p i : ℤ))
          < ∑ _i : Fin r, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ => prime_term_le_one hp _)
          ⟨i_top, Finset.mem_univ i_top, htop_lt_one⟩
      _ = (r : ℝ) := by simp
  unfold localDeficit localScore
  exact sub_pos.mpr (Real.logb_lt_logb (by norm_num) hsum_pos hsum_lt)

/-!
### Helpers for `adelic_matrix_product_inequality`
-/

private lemma localDeficit_le_sum_val_mul_logb_div {r : ℕ} {d : Fin r → ℕ}
    (hr : 0 < r) {p : ℕ} (hp : p.Prime) :
    localDeficit d p ≤
      ((∑ i : Fin r, (snfValuation d p i : ℝ)) * Real.logb 2 (p : ℝ)) / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  let w : Fin r → ℝ := fun _ => (r : ℝ)⁻¹
  let z : Fin r → ℝ := fun i => (p : ℝ) ^ (-(snfValuation d p i : ℤ))
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ w i := fun _ _ => inv_nonneg.mpr hr_pos.le
  have hw_sum : ∑ i : Fin r, w i = 1 := by
    simp [w, hr_ne]
  have hz_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ z i := fun i _ =>
    (prime_term_pos hp _).le
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nonneg hw_sum hz_nonneg
  have hprod_pos : 0 < ∏ i : Fin r, z i ^ w i :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (prime_term_pos hp _) _
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hprod_pos hamgm
  have hsum_pos : 0 < ∑ i : Fin r, z i :=
    Finset.sum_pos (fun i _ => prime_term_pos hp _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hrhs : Real.logb 2 (∑ i : Fin r, w i * z i) =
      Real.logb 2 (∑ i : Fin r, z i) - Real.logb 2 (r : ℝ) := by
    have hfactor : ∑ i : Fin r, w i * z i = (∑ i : Fin r, z i) / (r : ℝ) := by
      simp [w, Finset.mul_sum, div_eq_mul_inv, mul_comm]
    rw [hfactor, Real.logb_div hsum_pos.ne' hr_ne]
  have hlhs : Real.logb 2 (∏ i : Fin r, z i ^ w i) =
      -(((∑ i : Fin r, (snfValuation d p i : ℝ)) * Real.logb 2 (p : ℝ)) / (r : ℝ)) := by
    have hprod_rw : ∏ i : Fin r, z i ^ w i =
        (p : ℝ) ^ (-((∑ i : Fin r, (snfValuation d p i : ℝ)) / (r : ℝ))) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hz_rpow : ∀ i : Fin r, z i ^ w i =
          (p : ℝ) ^ (-((snfValuation d p i : ℝ) / (r : ℝ))) := by
        intro i
        dsimp [z, w]
        rw [← Real.rpow_intCast (p : ℝ), ← Real.rpow_mul hp_pos.le]
        congr 1
        simp [div_eq_mul_inv, mul_comm]
      simp_rw [hz_rpow, ← Real.rpow_sum_of_pos hp_pos]
      congr 1
      simp [Finset.sum_neg_distrib, Finset.sum_div]
    rw [hprod_rw, Real.logb_rpow_eq_mul_logb_of_pos (Nat.cast_pos.mpr hp.pos)]
    ring
  rw [hlhs, hrhs] at hlog
  unfold localDeficit localScore
  change Real.logb 2 (r : ℝ) - Real.logb 2 (∑ i : Fin r, z i) ≤ _
  linarith

private lemma sum_activePrimes_localDeficit_le {r : ℕ} {d : Fin r → ℕ}
    (hr : 0 < r) (hpos : ∀ i, 0 < d i) :
    (∑ p ∈ activePrimes d, localDeficit d p) ≤ Real.logb 2 (snfProduct d : ℝ) / (r : ℝ) := by
  calc
    ∑ p ∈ activePrimes d, localDeficit d p
        ≤ ∑ p ∈ activePrimes d,
            ((∑ i : Fin r, (snfValuation d p i : ℝ)) * Real.logb 2 (p : ℝ)) / (r : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact localDeficit_le_sum_val_mul_logb_div hr (Nat.prime_of_mem_primeFactors hp)
    _ = (∑ p ∈ activePrimes d,
            (∑ i : Fin r, (snfValuation d p i : ℝ)) * Real.logb 2 (p : ℝ)) / (r : ℝ) := by
          rw [← Finset.sum_div]
    _ = Real.logb 2 (snfProduct d : ℝ) / (r : ℝ) := by
          congr 1
          have hprod_ne : snfProduct d ≠ 0 := (snfProduct_pos hpos).ne'
          have hfac_eq : ∀ p, (snfProduct d).factorization p = ∑ i : Fin r, snfValuation d p i := by
            intro p
            unfold snfProduct snfValuation
            rw [Nat.factorization_prod (fun i _ => (hpos i).ne')]
            simp
          have hlog_prod :
              Real.logb 2 (snfProduct d : ℝ) =
                Real.logb 2 ((∏ p ∈ (snfProduct d).primeFactors, p ^ (snfProduct d).factorization p : ℕ) : ℝ) := by
            congr 2
            exact (Nat.prod_factorization_pow_eq_self hprod_ne).symm
          rw [hlog_prod]
          push_cast
          rw [Real.logb_prod]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            rw [Real.logb_pow, hfac_eq p]
            push_cast
            ring
          · intro p hp
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)

private lemma exists_submatrix_det_ne_zero_of_left_inv {r m : ℕ}
    (L : Matrix (Fin r) (Fin m) ℤ) (U : Matrix (Fin m) (Fin r) ℤ)
    (hLU : L * U = 1) :
    ∃ I : Fin r ↪ Fin m, (U.submatrix I id).det ≠ 0 := by
  let Lq : Matrix (Fin r) (Fin m) ℚ := L.map (Int.castRingHom ℚ)
  let Uq : Matrix (Fin m) (Fin r) ℚ := U.map (Int.castRingHom ℚ)
  have hLUq : Lq * Uq = 1 := by
    ext i j
    simpa [Lq, Uq, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hLU i) j)
  have hspan : Submodule.span ℚ (Set.range (fun i : Fin m => Uq i)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin m, (∑ j : Fin r, x j * Lq j i) • Uq i := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        x k = ∑ j : Fin r, x j * (1 : Matrix (Fin r) (Fin r) ℚ) j k := by
          simp [Matrix.one_apply]
        _ = ∑ j : Fin r, x j * (Lq * Uq) j k := by rw [hLUq]
        _ = ∑ j : Fin r, x j * ∑ i : Fin m, Lq j i * Uq i k := by
          simp [Matrix.mul_apply]
        _ = ∑ j : Fin r, ∑ i : Fin m, (x j * Lq j i) * Uq i k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        _ = ∑ i : Fin m, ∑ j : Fin r, (x j * Lq j i) * Uq i k := Finset.sum_comm
        _ = ∑ i : Fin m, (∑ j : Fin r, x j * Lq j i) * Uq i k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, a, ha_inj, hsp, hli⟩ := exists_linearIndependent' (K := ℚ) (fun i : Fin m => Uq i)
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  have htop_s : Submodule.span ℚ (Set.range (fun k : κ => Uq (a k))) = ⊤ := hsp.trans hspan
  have hcard : Fintype.card κ = r := by
    let b := Module.Basis.span hli
    have htop_b : Submodule.span ℚ (Set.range (fun k : κ => Uq (a k))) = ⊤ := htop_s
    have hfr := Module.finrank_eq_card_basis (b.reindex (Equiv.refl κ))
    have hfr' : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun k : κ => Uq (a k)))) = Fintype.card κ :=
      Module.finrank_eq_card_basis b
    rw [htop_b, finrank_top, Module.finrank_fin_fun] at hfr'
    exact hfr'.symm
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin r → Fin m := fun k => a (e k)
  have hf_inj : Function.Injective f := ha_inj.comp e.injective
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro hdet0
  have hdetq0 : (Uq.submatrix f id).det = 0 := by
    have hmap := ((Int.castRingHom ℚ).map_det (U.submatrix f id)).symm
    change ((Int.castRingHom ℚ).mapMatrix (U.submatrix f id)).det = 0
    have hdet0' : (U.submatrix f id).det = 0 := hdet0
    rw [hmap, hdet0', map_zero]
  have hli_sub : LinearIndependent ℚ (fun k : Fin r => Uq.submatrix f id k) := by
    change LinearIndependent ℚ (fun k : Fin r => Uq (a (e k)))
    exact hli.comp e e.injective
  have hsp_sub : ⊤ ≤ Submodule.span ℚ (Set.range (fun k : Fin r => Uq.submatrix f id k)) := by
    have hrange : Set.range (fun k : Fin r => Uq.submatrix f id k) =
        Set.range (fun k : κ => Uq (a k)) := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨e k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨e.symm k, by ext j; simp [Matrix.submatrix_apply, f]⟩
    change ⊤ ≤ Submodule.span ℚ (Set.range (fun k : Fin r => Uq.submatrix f id k))
    rw [hrange, htop_s]
  let bsub : Module.Basis (Fin r) ℚ (Fin r → ℚ) := Module.Basis.mk hli_sub hsp_sub
  have hunit : IsUnit ((Pi.basisFun ℚ (Fin r)).det bsub) :=
    (Pi.basisFun ℚ (Fin r)).isUnit_det bsub
  have hdet_bsub : (Pi.basisFun ℚ (Fin r)).det bsub = (Uq.submatrix f id).det := by
    rw [Module.Basis.coe_mk, Pi.basisFun_det_apply]
    rfl
  rw [hdet_bsub] at hunit
  exact hunit.ne_zero hdetq0

private lemma hadamard_ineq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    A.det ^ 2 ≤ ∏ i : Fin r, ∑ j : Fin r, A i j ^ 2 := by
  by_cases hdet : A.det = 0
  · rw [hdet, zero_pow two_ne_zero]
    exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  let v : Fin r → EuclideanSpace ℝ (Fin r) := fun i => WithLp.toLp 2 (A i)
  let e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    EuclideanSpace.basisFun (Fin r) ℝ
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = Fintype.card (Fin r) := by
    simp
  let b : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    gramSchmidtOrthonormalBasis hdim v
  have hdet_eq : e.toBasis.det v = A.det := by
    rw [e.toBasis.det_apply]
    have hm : e.toBasis.toMatrix v = Aᵀ := by
      ext i j
      rfl
    rw [hm, Matrix.det_transpose]
  have hmul_det : b.toBasis.det v = b.toBasis.det e.toBasis * e.toBasis.det v := by
    rw [b.toBasis.det_apply, e.toBasis.det_apply, b.toBasis.det_apply]
    rw [← Matrix.det_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply]
    simp only [Module.Basis.toMatrix_apply]
    have hexp : v j = ∑ k : Fin r, e.toBasis.repr (v j) k • e.toBasis k :=
      (e.toBasis.sum_repr (v j)).symm
    have hsum_apply : ∀ (t : Finset (Fin r)) (f : Fin r → (Fin r →₀ ℝ)),
        (∑ k ∈ t, f k) i = ∑ k ∈ t, f k i := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    conv_lhs => rw [hexp, map_sum, hsum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
  have hgs : b.toBasis.det v = ∏ i : Fin r, ⟪b i, v i⟫ :=
    gramSchmidtOrthonormalBasis_det hdim v
  have hnorm_b_e : ‖b.toBasis.det e.toBasis‖ = 1 :=
    OrthonormalBasis.det_to_matrix_orthonormalBasis b e
  have hsq_det : A.det ^ 2 = (∏ i : Fin r, ⟪b i, v i⟫) ^ 2 := by
    have habs : |b.toBasis.det v| = |b.toBasis.det e.toBasis| * |e.toBasis.det v| := by
      rw [hmul_det, abs_mul]
    have h1 : |b.toBasis.det e.toBasis| = 1 := hnorm_b_e
    rw [h1, one_mul, hdet_eq, hgs] at habs
    have hsq := congrArg (· ^ 2) habs
    simpa [sq_abs] using hsq.symm
  rw [hsq_det, ← Finset.prod_pow]
  have hle_each : ∀ i : Fin r, ⟪b i, v i⟫ ^ 2 ≤ ∑ j : Fin r, A i j ^ 2 := by
    intro i
    have hcs := abs_real_inner_le_norm (b i) (v i)
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbi, one_mul] at hcs
    have hcs_sq : ⟪b i, v i⟫ ^ 2 ≤ ‖v i‖ ^ 2 := by
      rw [← sq_abs (⟪b i, v i⟫)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hvi_sq : ‖v i‖ ^ 2 = ∑ j : Fin r, A i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [v, Real.norm_eq_abs, sq_abs]
    exact hcs_sq.trans_eq hvi_sq
  have hprod_ind : ∀ t : Finset (Fin r),
      ∏ i ∈ t, ⟪b i, v i⟫ ^ 2 ≤ ∏ i ∈ t, ∑ j : Fin r, A i j ^ 2 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hle_each a) ih
        (Finset.prod_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact hprod_ind Finset.univ

/-- **The Exact Adelic Matrix Shadow Theorem:**
For every integer matrix `M` of rank `r` certified by Smith factors `d`, the sum over all primes
of local `p`-adic rank savings is non-negative, bounded above by `(log₂ Δ_SNF) / r` (via AM-GM
on `p^{-a_{p,i}}`), and paid for at the archimedean place by `log₂ (‖M‖_F / √r)` (via Hadamard's
inequality on a nonsingular `r × r` submatrix and weighted AM-GM on row squared norms). -/
theorem adelic_matrix_product_inequality {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ) (d : Fin r → ℕ) (cert : SNFCertificate M r d) :
    0 ≤ ∑ p ∈ activePrimes d, localDeficit d p ∧
    (∑ p ∈ activePrimes d, localDeficit d p) ≤
      Real.logb 2 (snfProduct d : ℝ) / (r : ℝ) ∧
    Real.logb 2 (snfProduct d : ℝ) / (r : ℝ) ≤
      Real.logb 2 (Real.sqrt (frobeniusNormSq M / (r : ℝ))) := by
  have hr := cert.hr_pos
  have hpos := cert.hpos
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun p hp => ?_
    exact localDeficit_nonneg hr (Nat.prime_of_mem_primeFactors hp)
  · exact sum_activePrimes_localDeficit_le hr hpos
  · -- Conjunct 3: `(log₂ Δ_SNF) / r ≤ log₂(√(‖M‖_F² / r))`
    let Pinv : Matrix (Fin m) (Fin m) ℤ := (cert.P⁻¹).1
    let Qinv : Matrix (Fin n) (Fin n) ℤ := (cert.Q⁻¹).1
    let U : Matrix (Fin m) (Fin r) ℤ := fun i k => Pinv i ⟨k.val, lt_of_lt_of_le k.isLt cert.hm⟩
    let L : Matrix (Fin r) (Fin m) ℤ := fun k i => cert.P.1 ⟨k.val, lt_of_lt_of_le k.isLt cert.hm⟩ i
    let V : Matrix (Fin r) (Fin n) ℤ := fun k j => Qinv ⟨k.val, lt_of_lt_of_le k.isLt cert.hn⟩ j
    let R : Matrix (Fin n) (Fin r) ℤ := fun j k => cert.Q.1 j ⟨k.val, lt_of_lt_of_le k.isLt cert.hn⟩
    have hM_eq : M = Pinv * snfDiag cert.hm cert.hn d * Qinv := by
      have h1 : Pinv * (cert.P.1 * M * cert.Q.1) * Qinv =
          Pinv * snfDiag cert.hm cert.hn d * Qinv := by
        rw [cert.heq]
      have hPinv : Pinv * cert.P.1 = 1 := by
        change (cert.P⁻¹ * cert.P).1 = (1 : Matrix.GeneralLinearGroup (Fin m) ℤ).1
        rw [inv_mul_cancel]
      have hQinv : cert.Q.1 * Qinv = 1 := by
        change (cert.Q * cert.Q⁻¹).1 = (1 : Matrix.GeneralLinearGroup (Fin n) ℤ).1
        rw [mul_inv_cancel]
      calc
        M = (Pinv * cert.P.1) * M * (cert.Q.1 * Qinv) := by rw [hPinv, hQinv, Matrix.one_mul, Matrix.mul_one]
        _ = Pinv * (cert.P.1 * M * cert.Q.1) * Qinv := by simp only [Matrix.mul_assoc]
        _ = Pinv * snfDiag cert.hm cert.hn d * Qinv := h1
    have hM_fact : M = U * Matrix.diagonal (fun k => (d k : ℤ)) * V := by
      rw [hM_eq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, snfDiag]
      have hleft : ∀ j' : Fin n,
          (∑ k : Fin m, Pinv i k *
            if h : (k : ℕ) = (j' : ℕ) ∧ (k : ℕ) < r then (d ⟨k.val, h.2⟩ : ℤ) else 0) =
          if hj' : (j' : ℕ) < r then Pinv i ⟨j'.val, lt_of_lt_of_le hj' cert.hm⟩ * (d ⟨j'.val, hj'⟩ : ℤ) else 0 := by
        intro j'
        by_cases hj' : (j' : ℕ) < r
        · rw [dite_eq_left hj']
          have hj'm : (j' : ℕ) < m := lt_of_lt_of_le hj' cert.hm
          rw [Finset.sum_eq_single ⟨j'.val, hj'm⟩]
          · simp [hj']
          · intro k _ hk
            have hk_ne : (k : ℕ) ≠ (j' : ℕ) := fun h => hk (Fin.ext h)
            simp [hk_ne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right hj']
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hk
          · exfalso; exact hj' (hk.1 ▸ hk.2)
          · simp
      simp_rw [hleft]
      trans (∑ k : Fin r, (U i k * (d k : ℤ)) * V k j)
      · have hsum_sub :
            (∑ j' : Fin n,
              (if hj' : (j' : ℕ) < r then Pinv i ⟨j'.val, lt_of_lt_of_le hj' cert.hm⟩ * (d ⟨j'.val, hj'⟩ : ℤ) else 0) *
                Qinv j' j) =
            ∑ k : Fin r, U i k * (d k : ℤ) * V k j := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun k : Fin r => (⟨k.val, lt_of_lt_of_le k.isLt cert.hn⟩ : Fin n)) Finset.univ))]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun k _ => ?_
              simp [U, V, k.isLt]
            · intro a _ b _ hab
              exact Fin.ext (Fin.mk.inj hab)
          · intro j' _ hj'mem
            by_cases hj' : (j' : ℕ) < r
            · exfalso
              apply hj'mem
              exact Finset.mem_image.mpr ⟨⟨j'.val, hj'⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · simp [hj']
        exact hsum_sub
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hLU : L * U = 1 := by
      have hP : cert.P.1 * Pinv = 1 := by
        change (cert.P * cert.P⁻¹).1 = (1 : Matrix.GeneralLinearGroup (Fin m) ℤ).1
        rw [mul_inv_cancel]
      ext a b
      have hab := congrFun (congrFun hP ⟨a.val, lt_of_lt_of_le a.isLt cert.hm⟩)
        ⟨b.val, lt_of_lt_of_le b.isLt cert.hm⟩
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [L, U, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hab
    have hVR : Rᵀ * Vᵀ = 1 := by
      have hQ : Qinv * cert.Q.1 = 1 := by
        change (cert.Q⁻¹ * cert.Q).1 = (1 : Matrix.GeneralLinearGroup (Fin n) ℤ).1
        rw [inv_mul_cancel]
      ext a b
      have hab := congrFun (congrFun hQ ⟨b.val, lt_of_lt_of_le b.isLt cert.hn⟩)
        ⟨a.val, lt_of_lt_of_le a.isLt cert.hn⟩
      have hab' : (∑ x : Fin n, cert.Q.1 x ⟨a.val, lt_of_lt_of_le a.isLt cert.hn⟩ *
          Qinv ⟨b.val, lt_of_lt_of_le b.isLt cert.hn⟩ x) =
          if (a : ℕ) = (b : ℕ) then (1 : ℤ) else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, eq_comm, mul_comm] using hab
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hLHS :
          (∑ x : Fin n, Rᵀ a x * Vᵀ x b) =
            ∑ x : Fin n, cert.Q.1 x ⟨a.val, lt_of_lt_of_le a.isLt cert.hn⟩ *
              Qinv ⟨b.val, lt_of_lt_of_le b.isLt cert.hn⟩ x := rfl
      rw [hLHS]
      simpa [Fin.ext_iff] using hab'
    obtain ⟨I, hI_det⟩ := exists_submatrix_det_ne_zero_of_left_inv L U hLU
    obtain ⟨J, hJ_det⟩ := exists_submatrix_det_ne_zero_of_left_inv Rᵀ Vᵀ hVR
    have hVJ_det : (V.submatrix id J).det ≠ 0 := by
      rw [← Matrix.det_transpose (V.submatrix id J)]
      exact hJ_det
    have hMsub : M.submatrix I J =
        U.submatrix I id * Matrix.diagonal (fun k => (d k : ℤ)) * V.submatrix id J := by
      ext a b
      have := congrArg (fun X : Matrix (Fin m) (Fin n) ℤ => X (I a) (J b)) hM_fact
      simpa [Matrix.submatrix_apply, Matrix.mul_apply] using this
    have hdet_sub : (M.submatrix I J).det =
        (U.submatrix I id).det * (snfProduct d : ℤ) * (V.submatrix id J).det := by
      rw [hMsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      simp [snfProduct]
    have hdet_ne : (M.submatrix I J).det ≠ 0 := by
      rw [hdet_sub]
      refine mul_ne_zero (mul_ne_zero hI_det ?_) hVJ_det
      exact_mod_cast (snfProduct_pos hpos).ne'
    have hsnf_le_det_sq : (snfProduct d : ℝ) ^ 2 ≤ ((M.submatrix I J).det : ℝ) ^ 2 := by
      have habs_int : (snfProduct d : ℤ) ≤ |(M.submatrix I J).det| := by
        have hdvd : (snfProduct d : ℤ) ∣ (M.submatrix I J).det := by
          rw [hdet_sub]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        have hdvd_abs : (snfProduct d : ℤ) ∣ |(M.submatrix I J).det| := by
          rcases abs_cases (M.submatrix I J).det with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs]
          · exact hdvd
          · exact dvd_neg.mpr hdvd
        exact Int.le_of_dvd (abs_pos.mpr hdet_ne) hdvd_abs
      have habs_real : (snfProduct d : ℝ) ≤ |((M.submatrix I J).det : ℝ)| := by
        exact_mod_cast habs_int
      rw [← sq_abs ((M.submatrix I J).det : ℝ)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) habs_real 2
    let A : Matrix (Fin r) (Fin r) ℝ := (M.submatrix I J).map (Int.castRingHom ℝ)
    have hA_det : A.det = ((M.submatrix I J).det : ℝ) := by
      change ((Int.castRingHom ℝ).mapMatrix (M.submatrix I J)).det = (Int.castRingHom ℝ) (M.submatrix I J).det
      rw [RingHom.map_det]
    have hhad := hadamard_ineq A
    rw [hA_det] at hhad
    let s : Fin r → ℝ := fun i => ∑ j : Fin r, A i j ^ 2
    have hs_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ s i := fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (r : ℝ)⁻¹) s
      (fun _ _ => inv_nonneg.mpr hr_pos.le) (by simp [hr_ne]) hs_nonneg
    have hprod_rpow : ∏ i : Fin r, s i = (∏ i : Fin r, s i ^ (r : ℝ)⁻¹) ^ (r : ℝ) := by
      have hpow_prod : ∀ (t : Finset (Fin r)),
          (∏ i ∈ t, s i ^ (r : ℝ)⁻¹) ^ (r : ℝ) = ∏ i ∈ t, (s i ^ (r : ℝ)⁻¹) ^ (r : ℝ) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow
            (Real.rpow_nonneg (hs_nonneg a (Finset.mem_univ a)) _)
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hs_nonneg i (Finset.mem_univ i)) _), ih]
      rw [hpow_prod Finset.univ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (hs_nonneg i (Finset.mem_univ i)), inv_mul_cancel₀ hr_ne, Real.rpow_one]
    have hprod_le_sum : ∏ i : Fin r, s i ≤ ((∑ i : Fin r, s i) / (r : ℝ)) ^ (r : ℝ) := by
      rw [hprod_rpow]
      have hLHS_nonneg : 0 ≤ ∏ i : Fin r, s i ^ (r : ℝ)⁻¹ :=
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hs_nonneg i (Finset.mem_univ i)) _
      have hRHS_eq : ∑ i : Fin r, (r : ℝ)⁻¹ * s i = (∑ i : Fin r, s i) / (r : ℝ) := by
        simp [Finset.mul_sum, div_eq_mul_inv, mul_comm]
      rw [hRHS_eq] at hamgm
      exact Real.rpow_le_rpow hLHS_nonneg hamgm hr_pos.le
    have hsum_le_frob : ∑ i : Fin r, s i ≤ frobeniusNormSq M := by
      have hA_eq : ∑ i : Fin r, s i = ∑ i : Fin r, ∑ j : Fin r, ((M (I i) (J j) : ℝ) ^ 2) := by
        simp [s, A]
      rw [hA_eq, frobeniusNormSq]
      have hsub_row : ∀ i : Fin r,
          ∑ j : Fin r, ((M (I i) (J j) : ℝ) ^ 2) ≤ ∑ j : Fin n, ((M (I i) j : ℝ) ^ 2) := by
        intro i
        calc
          ∑ j : Fin r, ((M (I i) (J j) : ℝ) ^ 2)
              = ∑ j ∈ Finset.image J Finset.univ, ((M (I i) j : ℝ) ^ 2) :=
            (Finset.sum_image (f := fun j : Fin n => ((M (I i) j : ℝ) ^ 2))
              (fun a _ b _ hab => J.injective hab)).symm
          _ ≤ ∑ j : Fin n, ((M (I i) j : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      calc
        ∑ i : Fin r, ∑ j : Fin r, ((M (I i) (J j) : ℝ) ^ 2)
            ≤ ∑ i : Fin r, ∑ j : Fin n, ((M (I i) j : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => hsub_row i
        _ = ∑ i ∈ Finset.image I Finset.univ, ∑ j : Fin n, ((M i j : ℝ) ^ 2) := by
          rw [Finset.sum_image (fun a _ b _ hab => I.injective hab)]
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, ((M i j : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_nonneg : 0 ≤ ∑ i : Fin r, s i :=
      Finset.sum_nonneg fun i hi => hs_nonneg i hi
    have hsnf_pos_r : (0 : ℝ) < (snfProduct d : ℝ) :=
      Nat.cast_pos.mpr (snfProduct_pos hpos)
    have hchain : (snfProduct d : ℝ) ^ 2 ≤ (frobeniusNormSq M / (r : ℝ)) ^ (r : ℝ) := by
      calc
        (snfProduct d : ℝ) ^ 2 ≤ ((M.submatrix I J).det : ℝ) ^ 2 := hsnf_le_det_sq
        _ ≤ ∏ i : Fin r, s i := hhad
        _ ≤ ((∑ i : Fin r, s i) / (r : ℝ)) ^ (r : ℝ) := hprod_le_sum
        _ ≤ (frobeniusNormSq M / (r : ℝ)) ^ (r : ℝ) := by
          exact Real.rpow_le_rpow (div_nonneg hsum_nonneg hr_pos.le)
            (div_le_div_of_nonneg_right hsum_le_frob hr_pos.le) hr_pos.le
    have hsnf_sq_pos : 0 < (snfProduct d : ℝ) ^ 2 := sq_pos_of_pos hsnf_pos_r
    have hfrob_div_pos : 0 < frobeniusNormSq M / (r : ℝ) := by
      by_contra hle
      push Not at hle
      have hpow_le : (frobeniusNormSq M / (r : ℝ)) ^ (r : ℝ) ≤ 0 := by
        have heq0 : frobeniusNormSq M / (r : ℝ) = 0 :=
          le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hr_pos.le)
        rw [heq0, Real.zero_rpow hr_ne]
      linarith
    have hlog_ineq := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsnf_sq_pos hchain
    rw [Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hfrob_div_pos] at hlog_ineq
    have hsqrt_log : Real.logb 2 (Real.sqrt (frobeniusNormSq M / (r : ℝ))) =
        (1 / 2 : ℝ) * Real.logb 2 (frobeniusNormSq M / (r : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hfrob_div_pos]
    rw [hsqrt_log]
    have hdiv : ((2 : ℕ) : ℝ) * Real.logb 2 (snfProduct d : ℝ) ≤
        (r : ℝ) * Real.logb 2 (frobeniusNormSq M / (r : ℝ)) := hlog_ineq
    have : Real.logb 2 (snfProduct d : ℝ) / (r : ℝ) ≤
        (1 / 2 : ℝ) * Real.logb 2 (frobeniusNormSq M / (r : ℝ)) := by
      rw [div_le_iff₀ hr_pos]
      push_cast at hdiv
      linarith
    exact this

/-!
## 4. Sanity Example: Toy Matrix `[[1, 1], [1, 1 + p]]`
-/

/-- Explicit SNF certificate for `M = [[1, 1], [1, 1 + p]]` with invariant factors `![1, p]`. -/
def toyMatrix_snfCert (p : ℕ) (hp : p.Prime) :
    SNFCertificate !![(1 : ℤ), 1; 1, 1 + (p : ℤ)] 2 ![1, p] where
  hr_pos := by decide
  hm := by decide
  hn := by decide
  hpos := fun i => by fin_cases i <;> [exact Nat.one_pos; exact hp.pos]
  hdvd := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all
  P := {
    val := !![(1 : ℤ), 0; -1, 1]
    inv := !![(1 : ℤ), 0; 1, 1]
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp
  }
  Q := {
    val := !![(1 : ℤ), -1; 0, 1]
    inv := !![(1 : ℤ), 1; 0, 1]
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp
  }
  heq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [snfDiag, Matrix.mul_apply]

theorem toyMatrix_bruhatTits_pos (p : ℕ) (hp : p.Prime) :
    0 < bruhatTitsSpan (by decide : 0 < 2) ![1, p] p ∧
    0 < localDeficit ![1, p] p := by
  have hbt : bruhatTitsSpan (by decide : 0 < 2) ![1, p] p = 1 := by
    simp [bruhatTitsSpan, snfValuation, hp.factorization_self]
  refine ⟨by omega, ?_⟩
  exact localDeficit_pos_of_bruhatTitsSpan_pos (by decide) hp (by omega)

end ATG.Tier1
