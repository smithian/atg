module

public import ATG

/-!
# ATG Palomar Solution Bridge

Discharges all five target theorems declared in `Challenge.lean` directly from the verified
`ATG` library using only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section
noncomputable section

namespace ATG.Geometry

open scoped BigOperators ENNReal Topology
open Classical Filter MeasureTheory ATG.Tier2 UpperHalfPlane

/-- Hyperbolic Crofton width wrapper matching `Challenge.lean`'s `hypCroftonWidth` signature. -/
def hypCroftonWidth (I : Finset UpperHalfPlane) : ℝ :=
  ((1 : ℝ) / ((2 : ℕ) : ℝ)) * (hypMu {w : ℝ × ℝ |
    (∃ x ∈ I, hypSide w x = false) ∧ (∃ y ∈ I, hypSide w y = true)}).toReal

/-- Calibration of `hypCroftonWidth` on pairs to `UpperHalfPlane` distance and full `SL(2, ℝ)`
invariance for finite sets. -/
theorem hypCroftonWidth_dist_and_sl2_invariance :
    (∀ z₁ z₂ : UpperHalfPlane,
      hypCroftonWidth ({z₁, z₂} : Finset UpperHalfPlane) = dist z₁ z₂) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (I : Finset UpperHalfPlane),
      hypCroftonWidth (I.image (fun z => g • z)) = hypCroftonWidth I) := by
  constructor
  · intro z₁ z₂
    change croftonDist z₁ z₂ = dist z₁ z₂
    exact hyp_croftonDist_eq_dist z₁ z₂
  · intro g I
    change croftonWidth (I.image (fun z => g • z)) = croftonWidth I
    exact hyp_croftonWidth_sl2 g I

end ATG.Geometry

namespace ATG

open scoped Classical
open UpperHalfPlane

/-- Joint non-vacuity witness across the four compared ATG pillars. -/
theorem nonvacuity_atg_challenge_bundle :
    (∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℕ)
      (_ : ATG.Tier1.SNFCertificate M 2 d),
      0 < ∑ p ∈ ATG.Tier1.activePrimes d, ATG.Tier1.localDeficit d p) ∧
    (ATG.Geometry.idealCWThreshold 3 = 25 ∧
      ATG.Geometry.idealCWThreshold 4 = 253 ∧
      ATG.Geometry.idealCWThreshold 5 = 3121) ∧
    (∃ (diag : ATG.Tier3.SharedIndexDiagram (Fin 4))
      (A : Fin 3 → Finset (Fin 4)),
      (∀ e ∈ diag, e.sites.card ≤ 3) ∧
      (∀ a b : Fin 3, a ≠ b → Disjoint (A a) (A b)) ∧
      0 < ATG.Tier3.diagramCutEntropy diag (ATG.Tier3.cyclicTotal (m := 1) A)) ∧
    (∃ z₁ z₂ : UpperHalfPlane,
      0 < ATG.Geometry.hypCroftonWidth ({z₁, z₂} : Finset UpperHalfPlane)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨!![(1 : ℤ), 1; 1, 1 + 2], ![1, 2],
      ATG.Tier1.toyMatrix_snfCert 2 Nat.prime_two, ?_⟩
    have hpos2 := (ATG.Tier1.toyMatrix_bruhatTits_pos 2 Nat.prime_two).2
    have hact : ATG.Tier1.activePrimes ![1, 2] = {2} := by
      have hprod : ATG.Tier1.snfProduct ![1, 2] = 2 := by
        simp [ATG.Tier1.snfProduct]
      rw [ATG.Tier1.activePrimes, hprod]
      exact Nat.prime_two.primeFactors
    rw [hact, Finset.sum_singleton]
    exact hpos2
  · norm_num [ATG.Geometry.idealCWThreshold]
  · let e0 : ATG.Tier3.Hyperedge (Fin 4) := ⟨{0, 3}, by simp, 2, by decide⟩
    let diag : ATG.Tier3.SharedIndexDiagram (Fin 4) := [e0]
    let A : Fin 3 → Finset (Fin 4) := fun i => {⟨i.val, by omega⟩}
    refine ⟨diag, A, ?_, ?_, ?_⟩
    · intro e he
      simp only [diag, List.mem_singleton] at he
      subst he
      simp [e0]
    · intro a b hab
      rw [Finset.disjoint_singleton]
      intro h
      exact hab (Fin.ext (by simpa using congrArg Fin.val h))
    · have h0in : (0 : Fin 4) ∈ ATG.Tier3.cyclicTotal (m := 1) A :=
        Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [A]⟩
      have h3not : (3 : Fin 4) ∉ ATG.Tier3.cyclicTotal (m := 1) A := by
        intro hm
        rcases Finset.mem_biUnion.mp hm with ⟨j, _, hj⟩
        have hv := congrArg Fin.val (Finset.mem_singleton.mp hj)
        dsimp at hv
        omega
      have hcr : ATG.Tier3.crossesCut e0 (ATG.Tier3.cyclicTotal (m := 1) A) = true := by
        simp only [ATG.Tier3.crossesCut, decide_eq_true_eq]
        exact ⟨⟨0, by simp [e0], h0in⟩, ⟨3, by simp [e0], h3not⟩⟩
      have hdim : ATG.Tier3.cutDim diag (ATG.Tier3.cyclicTotal (m := 1) A) = 2 := by
        simp [diag, ATG.Tier3.cutDim, hcr, e0]
      simp [ATG.Tier3.diagramCutEntropy, hdim]
  · let z₁ : UpperHalfPlane := ⟨Complex.I, by simp⟩
    let z₂ : UpperHalfPlane := ⟨(2 : ℂ) * Complex.I, by simp⟩
    refine ⟨z₁, z₂, ?_⟩
    rw [ATG.Geometry.hypCroftonWidth_dist_and_sl2_invariance.1 z₁ z₂]
    refine dist_pos.mpr fun h => ?_
    have him := congrArg (fun z : UpperHalfPlane => (z : ℂ).im) h
    dsimp [z₁, z₂] at him
    simp at him

end ATG
