module

public import ATG.Tier3.CroftonCutEnergy

/-!
# Complete 5-Party Holographic Entropy Cone (`𝒞₅`, All 8 Symmetry Orbits / 372 Facets)

This module proves that every hypergraph `diag : SharedIndexDiagram S` whose hyperedges have
arity `≤ 3` satisfies all **8 facet symmetry orbits** of the complete 5-region Holographic Entropy
Cone `𝒞₅` (Bao et al. 2015; Hernández Cuenca, *Phys. Rev. D* 100, 026004 (2019), Table 1):

1. `crossesCut_compl`, `cutDim_compl`, `diagramCutEntropy_compl`: cut-complement symmetry
   `S_cut(S \ A) = S_cut(A)`, which together with arbitrary disjoint regions `(A, B, C, D, E)`
   lifts the 8 representatives across the full `S₆` permutation group (all 372 facets).
2. `sharedIndexDiagram_cutEntropy_sa`: Orbit 1 (Subadditivity), holding unconditionally for ALL
   hyperedge arities.
3. `wireDiagram_C5_orbit1_sa` through `wireDiagram_C5_orbit8`, bundled in
   `wireDiagram_satisfies_complete_C5_cone`: all 8 facet orbits for `∀ e ∈ diag, e.sites.card ≤ 3`.
4. `ghz4_violates_C5_orbits_2_to_8`: explicit 4-party GHZ (`|e| = 4`) violation witnesses for each
   of the 7 non-subadditivity orbits (Orbits 2–8), showing `≤ 3` is the exact sharp arity bound.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical

namespace ATG.Tier3

/-!
## 1. Cut-Complement Symmetry (`S₆` Purifying Anchor Invariance)
-/

/-- A hyperedge crosses `(Finset.univ \ A, A)` if and only if it crosses `(A, Aᶜ)`. -/
theorem crossesCut_compl {S : Type} [Fintype S] [DecidableEq S]
    (e : Hyperedge S) (A : Finset S) :
    crossesCut e (Finset.univ \ A) = crossesCut e A := by
  apply Bool.eq_iff_iff.mpr
  simp only [crossesCut, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨y, hy, hyA⟩, ⟨x, hx, hxn⟩⟩
    exact ⟨⟨x, hx, not_not.mp hxn⟩, ⟨y, hy, hyA⟩⟩
  · rintro ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩
    exact ⟨⟨y, hy, hyA⟩, ⟨x, hx, not_not.mpr hxA⟩⟩

/-- Cut dimension is invariant under complementation `A ↔ Finset.univ \ A`. -/
theorem cutDim_compl {S : Type} [Fintype S] [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) :
    cutDim diag (Finset.univ \ A) = cutDim diag A := by
  induction diag with
  | nil => simp [cutDim]
  | cons e es ih =>
    change (if crossesCut e (Finset.univ \ A) = true then e.dim else 1) *
        cutDim es (Finset.univ \ A) =
      (if crossesCut e A = true then e.dim else 1) * cutDim es A
    rw [crossesCut_compl, ih]

/-- Bipartite cut entropy is invariant under complementation `A ↔ Finset.univ \ A`. -/
theorem diagramCutEntropy_compl {S : Type} [Fintype S] [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) :
    diagramCutEntropy diag (Finset.univ \ A) = diagramCutEntropy diag A := by
  simp only [diagramCutEntropy, cutDim_compl]

/-!
## 2. Orbit 1 (Subadditivity for Arbitrary Hypergraphs)
-/

private lemma diagramCutEntropy_eq_sum {S : Type} [DecidableEq S]
    (d : SharedIndexDiagram S) (X : Finset S) :
    diagramCutEntropy d X =
      (d.map fun e => if crossesCut e X = true then Real.logb 2 (e.dim : ℝ) else 0).sum := by
  unfold diagramCutEntropy
  simp only [Nat.cast_ofNat]
  induction d with
  | nil => simp [cutDim]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    change Real.logb 2 (((if crossesCut e X = true then e.dim else 1) * cutDim es X : ℕ) : ℝ) = _
    have hdim_pos : (0 : ℝ) < (e.dim : ℝ) := Nat.cast_pos.mpr e.hdim
    have hcut_pos : (0 : ℝ) < (cutDim es X : ℝ) := Nat.cast_pos.mpr (cutDim_pos es X)
    by_cases hcr : crossesCut e X = true
    · rw [hcr, ite_eq_left rfl, ite_eq_left rfl, Nat.cast_mul, Real.logb_mul hdim_pos.ne' hcut_pos.ne']
    · simp [hcr]

/-- **Holographic Entropy Cone — Orbit 1 (Subadditivity) for Arbitrary Diagrams:**
For any `diag : SharedIndexDiagram S` (without any arity restriction) and any `A, B : Finset S`,
`S_cut(A ∪ B) ≤ S_cut(A) + S_cut(B)`. -/
theorem sharedIndexDiagram_cutEntropy_sa {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (A B : Finset S) :
    diagramCutEntropy diag (A ∪ B) ≤
      diagramCutEntropy diag A + diagramCutEntropy diag B := by
  rw [diagramCutEntropy_eq_sum diag (A ∪ B), diagramCutEntropy_eq_sum diag A,
    diagramCutEntropy_eq_sum diag B]
  induction diag with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hlog_nn : 0 ≤ Real.logb 2 (e.dim : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt e.hdim)
    have hcr : crossesCut e (A ∪ B) = true → crossesCut e A = true ∨ crossesCut e B = true := by
      simp only [crossesCut, decide_eq_true_eq, Finset.mem_union]
      rintro ⟨⟨x, hx, hxAB⟩, ⟨y, hy, hyAB⟩⟩
      rcases hxAB with hxA | hxB
      · exact Or.inl ⟨⟨x, hx, hxA⟩, ⟨y, hy, fun hyA => hyAB (Or.inl hyA)⟩⟩
      · exact Or.inr ⟨⟨x, hx, hxB⟩, ⟨y, hy, fun hyB => hyAB (Or.inr hyB)⟩⟩
    have hstep : (if crossesCut e (A ∪ B) = true then Real.logb 2 (e.dim : ℝ) else 0) ≤
        (if crossesCut e A = true then Real.logb 2 (e.dim : ℝ) else 0) +
          (if crossesCut e B = true then Real.logb 2 (e.dim : ℝ) else 0) := by
      by_cases hAB : crossesCut e (A ∪ B) = true
      · rw [ite_eq_left hAB]
        rcases hcr hAB with hA | hB
        · rw [ite_eq_left hA]
          by_cases hB' : crossesCut e B = true <;> simp [hB', hlog_nn]
        · rw [ite_eq_left hB]
          by_cases hA' : crossesCut e A = true <;> simp [hA', hlog_nn]
      · rw [ite_eq_right hAB]
        split_ifs <;> linarith
    linarith

/-!
## 3. Shared 6-Bin Occupancy Engine for All 8 `𝒞₅` Facet Orbits
-/

private abbrev Mask5 := Bool × Bool × Bool × Bool × Bool

private def part6 {S : Type} [DecidableEq S]
    (A B C D E : Finset S) (x : S) : Fin 6 :=
  if x ∈ A then 0 else
  if x ∈ B then 1 else
  if x ∈ C then 2 else
  if x ∈ D then 3 else
  if x ∈ E then 4 else 5

private def regionMask {S : Type} (A B C D E : Finset S) (m : Mask5) : Finset S :=
  (if m.1 then A else ∅) ∪ (if m.2.1 then B else ∅) ∪ (if m.2.2.1 then C else ∅) ∪
    (if m.2.2.2.1 then D else ∅) ∪ (if m.2.2.2.2 then E else ∅)

private def maskCrosses (a b c d eb r : Bool) (m : Mask5) : Bool :=
  ((m.1 && a) || (m.2.1 && b) || (m.2.2.1 && c) || (m.2.2.2.1 && d) || (m.2.2.2.2 && eb)) &&
  (((!m.1) && a) || ((!m.2.1) && b) || ((!m.2.2.1) && c) || ((!m.2.2.2.1) && d) ||
    ((!m.2.2.2.2) && eb) || r)

private def count6Le3 (a b c d eb r : Bool) : Bool :=
  decide (a.toNat + b.toNat + c.toNat + d.toNat + eb.toNat + r.toNat ≤ 3)

private lemma crossesCut_regionMask {S : Type} [DecidableEq S]
    (e : Hyperedge S) (A B C D E : Finset S)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E)
    (m : Mask5) :
    let K := e.sites.image (part6 A B C D E)
    crossesCut e (regionMask A B C D E m) =
      maskCrosses (decide ((0 : Fin 6) ∈ K)) (decide ((1 : Fin 6) ∈ K))
        (decide ((2 : Fin 6) ∈ K)) (decide ((3 : Fin 6) ∈ K))
        (decide ((4 : Fin 6) ∈ K)) (decide ((5 : Fin 6) ∈ K)) m := by
  intro K
  rcases m with ⟨f0, f1, f2, f3, f4⟩
  have hmem_union : ∀ x : S, x ∈ regionMask A B C D E (f0, f1, f2, f3, f4) ↔
      (f0 = true ∧ x ∈ A) ∨ (f1 = true ∧ x ∈ B) ∨ (f2 = true ∧ x ∈ C) ∨
      (f3 = true ∧ x ∈ D) ∨ (f4 = true ∧ x ∈ E) := fun x => by
    dsimp only [regionMask]
    simp only [Finset.mem_union]
    cases f0 <;> cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> simp [or_assoc]
  have hidx_eq : ∀ x : S,
      (part6 A B C D E x = 0 ↔ x ∈ A) ∧
      (part6 A B C D E x = 1 ↔ x ∈ B) ∧
      (part6 A B C D E x = 2 ↔ x ∈ C) ∧
      (part6 A B C D E x = 3 ↔ x ∈ D) ∧
      (part6 A B C D E x = 4 ↔ x ∈ E) ∧
      (part6 A B C D E x = 5 ↔ x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ D ∧ x ∉ E) := fun x => by
    dsimp [part6]
    by_cases hxA : x ∈ A
    · have hB := Finset.disjoint_left.mp hAB hxA
      have hC := Finset.disjoint_left.mp hAC hxA
      have hD := Finset.disjoint_left.mp hAD hxA
      have hE := Finset.disjoint_left.mp hAE hxA
      simp [hxA, hB, hC, hD, hE]
    · by_cases hxB : x ∈ B
      · have hC := Finset.disjoint_left.mp hBC hxB
        have hD := Finset.disjoint_left.mp hBD hxB
        have hE := Finset.disjoint_left.mp hBE hxB
        simp [hxA, hxB, hC, hD, hE]
      · by_cases hxC : x ∈ C
        · have hD := Finset.disjoint_left.mp hCD hxC
          have hE := Finset.disjoint_left.mp hCE hxC
          simp [hxA, hxB, hxC, hD, hE]
        · by_cases hxD : x ∈ D
          · have hE := Finset.disjoint_left.mp hDE hxD
            simp [hxA, hxB, hxC, hxD, hE]
          · by_cases hxE : x ∈ E
            · simp [hxA, hxB, hxC, hxD, hxE]
            · simp [hxA, hxB, hxC, hxD, hxE]
  have hK : ∀ k : Fin 6, k ∈ K ↔ ∃ x ∈ e.sites, part6 A B C D E x = k := fun k => by
    simp [K, Finset.mem_image]
  apply Bool.eq_iff_iff.mpr
  simp only [maskCrosses, crossesCut, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  simp only [hmem_union, hK]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨x, hx_e, hux⟩
      rcases hux with ⟨hf, hx⟩ | ⟨hf, hx⟩ | ⟨hf, hx⟩ | ⟨hf, hx⟩ | ⟨hf, hx⟩
      · left; left; left; left; exact ⟨hf, x, hx_e, (hidx_eq x).1.mpr hx⟩
      · left; left; left; right; exact ⟨hf, x, hx_e, (hidx_eq x).2.1.mpr hx⟩
      · left; left; right; exact ⟨hf, x, hx_e, (hidx_eq x).2.2.1.mpr hx⟩
      · left; right; exact ⟨hf, x, hx_e, (hidx_eq x).2.2.2.1.mpr hx⟩
      · right; exact ⟨hf, x, hx_e, (hidx_eq x).2.2.2.2.1.mpr hx⟩
    · rintro ((((⟨hf, x, hx_e, hi⟩ | ⟨hf, x, hx_e, hi⟩) | ⟨hf, x, hx_e, hi⟩) | ⟨hf, x, hx_e, hi⟩) | ⟨hf, x, hx_e, hi⟩)
      · exact ⟨x, hx_e, Or.inl ⟨hf, (hidx_eq x).1.mp hi⟩⟩
      · exact ⟨x, hx_e, Or.inr (Or.inl ⟨hf, (hidx_eq x).2.1.mp hi⟩)⟩
      · exact ⟨x, hx_e, Or.inr (Or.inr (Or.inl ⟨hf, (hidx_eq x).2.2.1.mp hi⟩))⟩
      · exact ⟨x, hx_e, Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, (hidx_eq x).2.2.2.1.mp hi⟩)))⟩
      · exact ⟨x, hx_e, Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, (hidx_eq x).2.2.2.2.1.mp hi⟩)))⟩
  · constructor
    · rintro ⟨y, hy_e, hy_not⟩
      by_cases hyA : y ∈ A
      · have hf0 : (!f0) = true := by
          cases f0 <;> simp_all
        left; left; left; left; left; exact ⟨hf0, y, hy_e, (hidx_eq y).1.mpr hyA⟩
      · by_cases hyB : y ∈ B
        · have hf1 : (!f1) = true := by
            cases f1 <;> simp_all
          left; left; left; left; right; exact ⟨hf1, y, hy_e, (hidx_eq y).2.1.mpr hyB⟩
        · by_cases hyC : y ∈ C
          · have hf2 : (!f2) = true := by
              cases f2 <;> simp_all
            left; left; left; right; exact ⟨hf2, y, hy_e, (hidx_eq y).2.2.1.mpr hyC⟩
          · by_cases hyD : y ∈ D
            · have hf3 : (!f3) = true := by
                cases f3 <;> simp_all
              left; left; right; exact ⟨hf3, y, hy_e, (hidx_eq y).2.2.2.1.mpr hyD⟩
            · by_cases hyE : y ∈ E
              · have hf4 : (!f4) = true := by
                  cases f4 <;> simp_all
                left; right; exact ⟨hf4, y, hy_e, (hidx_eq y).2.2.2.2.1.mpr hyE⟩
              · right; exact ⟨y, hy_e, (hidx_eq y).2.2.2.2.2.mpr ⟨hyA, hyB, hyC, hyD, hyE⟩⟩
    · rintro (((((⟨hf, y, hy_e, hi⟩ | ⟨hf, y, hy_e, hi⟩) | ⟨hf, y, hy_e, hi⟩) | ⟨hf, y, hy_e, hi⟩) | ⟨hf, y, hy_e, hi⟩) | ⟨y, hy_e, hi⟩)
      · have hyA := (hidx_eq y).1.mp hi
        have hf0 : f0 = false := by cases f0 <;> simp at hf ⊢
        refine ⟨y, hy_e, ?_⟩
        rintro (⟨hft, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · rw [hf0] at hft; cases hft
        · exact Finset.disjoint_left.mp hAB hyA h
        · exact Finset.disjoint_left.mp hAC hyA h
        · exact Finset.disjoint_left.mp hAD hyA h
        · exact Finset.disjoint_left.mp hAE hyA h
      · have hyB := (hidx_eq y).2.1.mp hi
        have hf1 : f1 = false := by cases f1 <;> simp at hf ⊢
        refine ⟨y, hy_e, ?_⟩
        rintro (⟨_, h⟩ | ⟨hft, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · exact Finset.disjoint_right.mp hAB hyB h
        · rw [hf1] at hft; cases hft
        · exact Finset.disjoint_left.mp hBC hyB h
        · exact Finset.disjoint_left.mp hBD hyB h
        · exact Finset.disjoint_left.mp hBE hyB h
      · have hyC := (hidx_eq y).2.2.1.mp hi
        have hf2 : f2 = false := by cases f2 <;> simp at hf ⊢
        refine ⟨y, hy_e, ?_⟩
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨hft, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · exact Finset.disjoint_right.mp hAC hyC h
        · exact Finset.disjoint_right.mp hBC hyC h
        · rw [hf2] at hft; cases hft
        · exact Finset.disjoint_left.mp hCD hyC h
        · exact Finset.disjoint_left.mp hCE hyC h
      · have hyD := (hidx_eq y).2.2.2.1.mp hi
        have hf3 : f3 = false := by cases f3 <;> simp at hf ⊢
        refine ⟨y, hy_e, ?_⟩
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hft, _⟩ | ⟨_, h⟩)
        · exact Finset.disjoint_right.mp hAD hyD h
        · exact Finset.disjoint_right.mp hBD hyD h
        · exact Finset.disjoint_right.mp hCD hyD h
        · rw [hf3] at hft; cases hft
        · exact Finset.disjoint_left.mp hDE hyD h
      · have hyE := (hidx_eq y).2.2.2.2.1.mp hi
        have hf4 : f4 = false := by cases f4 <;> simp at hf ⊢
        refine ⟨y, hy_e, ?_⟩
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hft, _⟩)
        · exact Finset.disjoint_right.mp hAE hyE h
        · exact Finset.disjoint_right.mp hBE hyE h
        · exact Finset.disjoint_right.mp hCE hyE h
        · exact Finset.disjoint_right.mp hDE hyE h
        · rw [hf4] at hft; cases hft
      · have hn := (hidx_eq y).2.2.2.2.2.mp hi
        refine ⟨y, hy_e, ?_⟩
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · exact hn.1 h
        · exact hn.2.1 h
        · exact hn.2.2.1 h
        · exact hn.2.2.2.1 h
        · exact hn.2.2.2.2 h

private def maskWeight (a b c d eb r : Bool) (terms : List (ℕ × Mask5)) : ℕ :=
  (terms.map fun t => if maskCrosses a b c d eb r t.2 = true then t.1 else 0).sum

private lemma diagramCutEntropy_list_sum_eq {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (A B C D E : Finset S) (terms : List (ℕ × Mask5)) :
    (terms.map fun t => (t.1 : ℝ) * diagramCutEntropy diag (regionMask A B C D E t.2)).sum =
      (diag.map fun e => Real.logb 2 (e.dim : ℝ) *
        ((terms.map fun t =>
          if crossesCut e (regionMask A B C D E t.2) = true then (t.1 : ℝ) else 0).sum)).sum := by
  have hterm : ∀ e : Hyperedge S, ∀ d : SharedIndexDiagram S, ∀ X : Finset S,
      diagramCutEntropy (e :: d) X =
        (if crossesCut e X = true then Real.logb 2 (e.dim : ℝ) else 0) +
          diagramCutEntropy d X := by
    intro e d X
    unfold diagramCutEntropy
    simp only [Nat.cast_ofNat]
    change Real.logb 2 (((if crossesCut e X = true then e.dim else 1) * cutDim d X : ℕ) : ℝ) = _
    have hdim_pos : (0 : ℝ) < (e.dim : ℝ) := Nat.cast_pos.mpr e.hdim
    have hcut_pos : (0 : ℝ) < (cutDim d X : ℝ) := Nat.cast_pos.mpr (cutDim_pos d X)
    by_cases hcr : crossesCut e X = true
    · rw [hcr, ite_eq_left rfl, ite_eq_left rfl, Nat.cast_mul, Real.logb_mul hdim_pos.ne' hcut_pos.ne']
    · simp [hcr]
  induction diag with
  | nil =>
    simp [diagramCutEntropy, cutDim]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction terms with
    | nil => simp
    | cons t ts ih_t =>
      simp only [List.map_cons, List.sum_cons]
      rw [hterm e es (regionMask A B C D E t.2)]
      by_cases hcr : crossesCut e (regionMask A B C D E t.2) = true
      · rw [ite_eq_left hcr, ite_eq_left hcr]
        linarith
      · rw [ite_eq_right hcr, ite_eq_right hcr]
        linarith

private lemma diagramCutEntropy_mask_le {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E)
    (lhs rhs : List (ℕ × Mask5))
    (hbool : ∀ a b c d eb r : Bool,
      count6Le3 a b c d eb r = true → maskWeight a b c d eb r lhs ≤ maskWeight a b c d eb r rhs) :
    (lhs.map fun t => (t.1 : ℝ) * diagramCutEntropy diag (regionMask A B C D E t.2)).sum ≤
    (rhs.map fun t => (t.1 : ℝ) * diagramCutEntropy diag (regionMask A B C D E t.2)).sum := by
  rw [diagramCutEntropy_list_sum_eq diag A B C D E lhs,
      diagramCutEntropy_list_sum_eq diag A B C D E rhs]
  induction diag with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have he3 : e.sites.card ≤ 3 := hle3 e (by simp)
    have hlog_nn : 0 ≤ Real.logb 2 (e.dim : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt e.hdim)
    let K := e.sites.image (part6 A B C D E)
    let a : Bool := decide ((0 : Fin 6) ∈ K)
    let b : Bool := decide ((1 : Fin 6) ∈ K)
    let c : Bool := decide ((2 : Fin 6) ∈ K)
    let d : Bool := decide ((3 : Fin 6) ∈ K)
    let eb : Bool := decide ((4 : Fin 6) ∈ K)
    let r : Bool := decide ((5 : Fin 6) ∈ K)
    have hcount : count6Le3 a b c d eb r = true := by
      have hK_card : K.card ≤ 3 := Finset.card_image_le.trans he3
      have hsum_eq : a.toNat + b.toNat + c.toNat + d.toNat + eb.toNat + r.toNat = K.card := by
        have huniv : K.card = ∑ m : Fin 6, (if m ∈ K then 1 else 0) := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          simp
        have htoNat : ∀ x : Bool, x.toNat = if x = true then 1 else 0 := fun x => by cases x <;> rfl
        rw [huniv, Fin.sum_univ_six]
        simp only [a, b, c, d, eb, r, htoNat, decide_eq_true_eq, Fin.isValue]
      simp only [count6Le3, decide_eq_true_eq]
      omega
    have hnat := hbool a b c d eb r hcount
    have hreal : (maskWeight a b c d eb r lhs : ℝ) ≤ (maskWeight a b c d eb r rhs : ℝ) := by
      exact_mod_cast hnat
    have hsum_map : ∀ terms : List (ℕ × Mask5),
        (terms.map fun t =>
          if crossesCut e (regionMask A B C D E t.2) = true then (t.1 : ℝ) else 0).sum =
        (maskWeight a b c d eb r terms : ℝ) := by
      intro terms
      dsimp only [maskWeight]
      induction terms with
      | nil => simp
      | cons t ts ih_t =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih_t]
        rw [crossesCut_regionMask e A B C D E hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE t.2]
        split_ifs <;> simp
    rw [hsum_map lhs, hsum_map rhs]
    have hhead : Real.logb 2 (e.dim : ℝ) * (maskWeight a b c d eb r lhs : ℝ) ≤
        Real.logb 2 (e.dim : ℝ) * (maskWeight a b c d eb r rhs : ℝ) :=
      mul_le_mul_of_nonneg_left hreal hlog_nn
    have htail := ih (fun e' he' => hle3 e' (by simp [he']))
    linarith

/-!
## 4. All 8 Facet Symmetry Orbits of `𝒞₅` & Master Theorem
-/

private abbrev mA : Mask5 := (true, false, false, false, false)
private abbrev mB : Mask5 := (false, true, false, false, false)
private abbrev mC : Mask5 := (false, false, true, false, false)
private abbrev mD : Mask5 := (false, false, false, true, false)
private abbrev mE : Mask5 := (false, false, false, false, true)
private abbrev mAB : Mask5 := (true, true, false, false, false)
private abbrev mAC : Mask5 := (true, false, true, false, false)
private abbrev mAD : Mask5 := (true, false, false, true, false)
private abbrev mAE : Mask5 := (true, false, false, false, true)
private abbrev mBC : Mask5 := (false, true, true, false, false)
private abbrev mBD : Mask5 := (false, true, false, true, false)
private abbrev mBE : Mask5 := (false, true, false, false, true)
private abbrev mCE : Mask5 := (false, false, true, false, true)
private abbrev mDE : Mask5 := (false, false, false, true, true)
private abbrev mABC : Mask5 := (true, true, true, false, false)
private abbrev mABD : Mask5 := (true, true, false, true, false)
private abbrev mABE : Mask5 := (true, true, false, false, true)
private abbrev mACD : Mask5 := (true, false, true, true, false)
private abbrev mACE : Mask5 := (true, false, true, false, true)
private abbrev mADE : Mask5 := (true, false, false, true, true)
private abbrev mBCD : Mask5 := (false, true, true, true, false)
private abbrev mBCE : Mask5 := (false, true, true, false, true)
private abbrev mBDE : Mask5 := (false, true, false, true, true)
private abbrev mCDE : Mask5 := (false, false, true, true, true)
private abbrev mABCD : Mask5 := (true, true, true, true, false)
private abbrev mABCE : Mask5 := (true, true, true, false, true)
private abbrev mABDE : Mask5 := (true, true, false, true, true)
private abbrev mACDE : Mask5 := (true, false, true, true, true)
private abbrev mBCDE : Mask5 := (false, true, true, true, true)
private abbrev mABCDE : Mask5 := (true, true, true, true, true)

private def orbit3Lhs : List (ℕ × Mask5) := [(1, mA), (1, mBC), (1, mDE), (1, mABCDE)]
private def orbit3Rhs : List (ℕ × Mask5) := [(1, mABC), (1, mADE), (1, mBCDE)]

private def orbit4Lhs : List (ℕ × Mask5) :=
  [(1, mAB), (1, mAC), (1, mBD), (1, mCE), (1, mDE), (1, mABCDE)]
private def orbit4Rhs : List (ℕ × Mask5) :=
  [(1, mABC), (1, mABD), (1, mACE), (1, mBDE), (1, mCDE)]

private def orbit5Lhs : List (ℕ × Mask5) :=
  [(1, mAB), (1, mAC), (1, mAD), (1, mBE), (1, mCE), (1, mDE), (1, mBCD),
    (1, mABCE), (1, mABDE), (1, mACDE)]
private def orbit5Rhs : List (ℕ × Mask5) :=
  [(1, mABC), (1, mABD), (1, mABE), (1, mACD), (1, mACE), (1, mADE),
    (1, mBCE), (1, mBDE), (1, mCDE)]

private def orbit6Lhs : List (ℕ × Mask5) :=
  [(2, mAB), (2, mAC), (1, mAD), (1, mAE), (1, mBC), (2, mBD), (1, mCE), (1, mDE),
    (2, mABCD), (2, mABCE), (1, mABDE), (1, mACDE)]
private def orbit6Rhs : List (ℕ × Mask5) :=
  [(3, mABC), (3, mABD), (1, mABE), (1, mACD), (3, mACE), (1, mADE),
    (1, mBCD), (1, mBCE), (1, mBDE), (1, mCDE)]

private def orbit7Lhs : List (ℕ × Mask5) :=
  [(1, mAB), (1, mAC), (1, mAD), (1, mBC), (1, mBE), (1, mDE),
    (1, mABCD), (1, mABCE), (1, mABDE)]
private def orbit7Rhs : List (ℕ × Mask5) :=
  [(2, mABC), (1, mABD), (1, mABE), (1, mACD), (1, mADE), (1, mBCE), (1, mBDE)]

private def orbit8Lhs : List (ℕ × Mask5) :=
  [(1, mA), (1, mB), (1, mC), (1, mD), (1, mAE), (1, mDE),
    (1, mBCE), (1, mABDE), (1, mACDE)]
private def orbit8Rhs : List (ℕ × Mask5) :=
  [(1, mAD), (1, mBC), (1, mABE), (1, mACE), (1, mADE), (1, mBDE), (1, mCDE)]

private lemma orbit3_bool : ∀ a b c d eb r : Bool,
    count6Le3 a b c d eb r = true → maskWeight a b c d eb r orbit3Lhs ≤ maskWeight a b c d eb r orbit3Rhs := by
  decide

private lemma orbit4_bool : ∀ a b c d eb r : Bool,
    count6Le3 a b c d eb r = true → maskWeight a b c d eb r orbit4Lhs ≤ maskWeight a b c d eb r orbit4Rhs := by
  decide

private lemma orbit5_bool : ∀ a b c d eb r : Bool,
    count6Le3 a b c d eb r = true → maskWeight a b c d eb r orbit5Lhs ≤ maskWeight a b c d eb r orbit5Rhs := by
  decide

private lemma orbit6_bool : ∀ a b c d eb r : Bool,
    count6Le3 a b c d eb r = true → maskWeight a b c d eb r orbit6Lhs ≤ maskWeight a b c d eb r orbit6Rhs := by
  decide

private lemma orbit7_bool : ∀ a b c d eb r : Bool,
    count6Le3 a b c d eb r = true → maskWeight a b c d eb r orbit7Lhs ≤ maskWeight a b c d eb r orbit7Rhs := by
  decide

private lemma orbit8_bool : ∀ a b c d eb r : Bool,
    count6Le3 a b c d eb r = true → maskWeight a b c d eb r orbit8Lhs ≤ maskWeight a b c d eb r orbit8Rhs := by
  decide

/-- **𝒞₅ Orbit 1 (Subadditivity):** `S(AB) ≤ S(A) + S(B)`. -/
theorem wireDiagram_C5_orbit1_sa {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (A B : Finset S) :
    diagramCutEntropy diag (A ∪ B) ≤
      diagramCutEntropy diag A + diagramCutEntropy diag B :=
  sharedIndexDiagram_cutEntropy_sa diag A B

/-- **𝒞₅ Orbit 2 (3-Party MMI):** `S(A) + S(B) + S(C) + S(ABC) ≤ S(AB) + S(AC) + S(BC)`. -/
theorem wireDiagram_C5_orbit2_mmi {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C : Finset S} (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    diagramCutEntropy diag A + diagramCutEntropy diag B + diagramCutEntropy diag C +
        diagramCutEntropy diag (A ∪ B ∪ C) ≤
      diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (B ∪ C) := by
  have h := wireDiagram_cutDim_mmi diag hle3 hAB hBC hAC
  linarith

/-- **𝒞₅ Orbit 3 (5-Party Uplifted MMI):**
`S(A) + S(BC) + S(DE) + S(ABCDE) ≤ S(ABC) + S(ADE) + S(BCDE)`. -/
theorem wireDiagram_C5_orbit3_uplifted_mmi {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    diagramCutEntropy diag A + diagramCutEntropy diag (B ∪ C) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (A ∪ D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ D ∪ E) := by
  have h := diagramCutEntropy_mask_le diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    orbit3Lhs orbit3Rhs orbit3_bool
  simp only [orbit3Lhs, orbit3Rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_one, one_mul, add_zero] at h
  have hA : regionMask A B C D E mA = A := by ext x; simp [regionMask]
  have hBC : regionMask A B C D E mBC = B ∪ C := by ext x; simp [regionMask]
  have hDE : regionMask A B C D E mDE = D ∪ E := by ext x; simp [regionMask]
  have hABCDE : regionMask A B C D E mABCDE = A ∪ B ∪ C ∪ D ∪ E := by ext x; simp [regionMask]
  have hABC : regionMask A B C D E mABC = A ∪ B ∪ C := by ext x; simp [regionMask]
  have hADE : regionMask A B C D E mADE = A ∪ D ∪ E := by ext x; simp [regionMask]
  have hBCDE : regionMask A B C D E mBCDE = B ∪ C ∪ D ∪ E := by ext x; simp [regionMask]
  rw [hA, hBC, hDE, hABCDE, hABC, hADE, hBCDE] at h
  linarith

/-- **𝒞₅ Orbit 4 (5-Party Cyclic):**
`S(AB) + S(AC) + S(BD) + S(CE) + S(DE) + S(ABCDE) ≤ S(ABC) + S(ABD) + S(ACE) + S(BDE) + S(CDE)`. -/
theorem wireDiagram_C5_orbit4_cyclic {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (B ∪ D) + diagramCutEntropy diag (C ∪ E) +
        diagramCutEntropy diag (D ∪ E) + diagramCutEntropy diag (A ∪ B ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (A ∪ B ∪ D) +
        diagramCutEntropy diag (A ∪ C ∪ E) + diagramCutEntropy diag (B ∪ D ∪ E) +
        diagramCutEntropy diag (C ∪ D ∪ E) := by
  have h := diagramCutEntropy_mask_le diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    orbit4Lhs orbit4Rhs orbit4_bool
  simp only [orbit4Lhs, orbit4Rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_one, one_mul, add_zero] at h
  have rAB : regionMask A B C D E mAB = A ∪ B := by ext x; simp [regionMask]
  have rAC : regionMask A B C D E mAC = A ∪ C := by ext x; simp [regionMask]
  have rBD : regionMask A B C D E mBD = B ∪ D := by ext x; simp [regionMask]
  have rCE : regionMask A B C D E mCE = C ∪ E := by ext x; simp [regionMask]
  have rDE : regionMask A B C D E mDE = D ∪ E := by ext x; simp [regionMask]
  have rABCDE : regionMask A B C D E mABCDE = A ∪ B ∪ C ∪ D ∪ E := by ext x; simp [regionMask]
  have rABC : regionMask A B C D E mABC = A ∪ B ∪ C := by ext x; simp [regionMask]
  have rABD : regionMask A B C D E mABD = A ∪ B ∪ D := by ext x; simp [regionMask]
  have rACE : regionMask A B C D E mACE = A ∪ C ∪ E := by ext x; simp [regionMask]
  have rBDE : regionMask A B C D E mBDE = B ∪ D ∪ E := by ext x; simp [regionMask]
  have rCDE : regionMask A B C D E mCDE = C ∪ D ∪ E := by ext x; simp [regionMask]
  rw [rAB, rAC, rBD, rCE, rDE, rABCDE, rABC, rABD, rACE, rBDE, rCDE] at h
  linarith

/-- **𝒞₅ Orbit 5:**
`S(AB) + S(AC) + S(AD) + S(BE) + S(CE) + S(DE) + S(BCD) + S(ABCE) + S(ABDE) + S(ACDE) ≤
 S(ABC) + S(ABD) + S(ABE) + S(ACD) + S(ACE) + S(ADE) + S(BCE) + S(BDE) + S(CDE)`. -/
theorem wireDiagram_C5_orbit5 {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (A ∪ D) + diagramCutEntropy diag (B ∪ E) +
        diagramCutEntropy diag (C ∪ E) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ D) + diagramCutEntropy diag (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ D ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (A ∪ B ∪ D) +
        diagramCutEntropy diag (A ∪ B ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D) +
        diagramCutEntropy diag (A ∪ C ∪ E) + diagramCutEntropy diag (A ∪ D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ E) + diagramCutEntropy diag (B ∪ D ∪ E) +
        diagramCutEntropy diag (C ∪ D ∪ E) := by
  have h := diagramCutEntropy_mask_le diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    orbit5Lhs orbit5Rhs orbit5_bool
  simp only [orbit5Lhs, orbit5Rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_one, one_mul, add_zero] at h
  have rAB : regionMask A B C D E mAB = A ∪ B := by ext x; simp [regionMask]
  have rAC : regionMask A B C D E mAC = A ∪ C := by ext x; simp [regionMask]
  have rAD : regionMask A B C D E mAD = A ∪ D := by ext x; simp [regionMask]
  have rBE : regionMask A B C D E mBE = B ∪ E := by ext x; simp [regionMask]
  have rCE : regionMask A B C D E mCE = C ∪ E := by ext x; simp [regionMask]
  have rDE : regionMask A B C D E mDE = D ∪ E := by ext x; simp [regionMask]
  have rBCD : regionMask A B C D E mBCD = B ∪ C ∪ D := by ext x; simp [regionMask]
  have rABCE : regionMask A B C D E mABCE = A ∪ B ∪ C ∪ E := by ext x; simp [regionMask]
  have rABDE : regionMask A B C D E mABDE = A ∪ B ∪ D ∪ E := by ext x; simp [regionMask]
  have rACDE : regionMask A B C D E mACDE = A ∪ C ∪ D ∪ E := by ext x; simp [regionMask]
  have rABC : regionMask A B C D E mABC = A ∪ B ∪ C := by ext x; simp [regionMask]
  have rABD : regionMask A B C D E mABD = A ∪ B ∪ D := by ext x; simp [regionMask]
  have rABE : regionMask A B C D E mABE = A ∪ B ∪ E := by ext x; simp [regionMask]
  have rACD : regionMask A B C D E mACD = A ∪ C ∪ D := by ext x; simp [regionMask]
  have rACE : regionMask A B C D E mACE = A ∪ C ∪ E := by ext x; simp [regionMask]
  have rADE : regionMask A B C D E mADE = A ∪ D ∪ E := by ext x; simp [regionMask]
  have rBCE : regionMask A B C D E mBCE = B ∪ C ∪ E := by ext x; simp [regionMask]
  have rBDE : regionMask A B C D E mBDE = B ∪ D ∪ E := by ext x; simp [regionMask]
  have rCDE : regionMask A B C D E mCDE = C ∪ D ∪ E := by ext x; simp [regionMask]
  rw [rAB, rAC, rAD, rBE, rCE, rDE, rBCD, rABCE, rABDE, rACDE,
      rABC, rABD, rABE, rACD, rACE, rADE, rBCE, rBDE, rCDE] at h
  linarith

/-- **𝒞₅ Orbit 6:**
`2 S(AB) + 2 S(AC) + S(AD) + S(AE) + S(BC) + 2 S(BD) + S(CE) + S(DE) +
 2 S(ABCD) + 2 S(ABCE) + S(ABDE) + S(ACDE) ≤
 3 S(ABC) + 3 S(ABD) + S(ABE) + S(ACD) + 3 S(ACE) + S(ADE) + S(BCD) + S(BCE) + S(BDE) + S(CDE)`. -/
theorem wireDiagram_C5_orbit6 {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    2 * diagramCutEntropy diag (A ∪ B) + 2 * diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (A ∪ D) + diagramCutEntropy diag (A ∪ E) +
        diagramCutEntropy diag (B ∪ C) + 2 * diagramCutEntropy diag (B ∪ D) +
        diagramCutEntropy diag (C ∪ E) + diagramCutEntropy diag (D ∪ E) +
        2 * diagramCutEntropy diag (A ∪ B ∪ C ∪ D) + 2 * diagramCutEntropy diag (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ D ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D ∪ E) ≤
      3 * diagramCutEntropy diag (A ∪ B ∪ C) + 3 * diagramCutEntropy diag (A ∪ B ∪ D) +
        diagramCutEntropy diag (A ∪ B ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D) +
        3 * diagramCutEntropy diag (A ∪ C ∪ E) + diagramCutEntropy diag (A ∪ D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ D) + diagramCutEntropy diag (B ∪ C ∪ E) +
        diagramCutEntropy diag (B ∪ D ∪ E) + diagramCutEntropy diag (C ∪ D ∪ E) := by
  have h := diagramCutEntropy_mask_le diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    orbit6Lhs orbit6Rhs orbit6_bool
  simp only [orbit6Lhs, orbit6Rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_one, Nat.cast_ofNat, one_mul, add_zero] at h
  have rAB : regionMask A B C D E mAB = A ∪ B := by ext x; simp [regionMask]
  have rAC : regionMask A B C D E mAC = A ∪ C := by ext x; simp [regionMask]
  have rAD : regionMask A B C D E mAD = A ∪ D := by ext x; simp [regionMask]
  have rAE : regionMask A B C D E mAE = A ∪ E := by ext x; simp [regionMask]
  have rBC : regionMask A B C D E mBC = B ∪ C := by ext x; simp [regionMask]
  have rBD : regionMask A B C D E mBD = B ∪ D := by ext x; simp [regionMask]
  have rCE : regionMask A B C D E mCE = C ∪ E := by ext x; simp [regionMask]
  have rDE : regionMask A B C D E mDE = D ∪ E := by ext x; simp [regionMask]
  have rABCD : regionMask A B C D E mABCD = A ∪ B ∪ C ∪ D := by ext x; simp [regionMask]
  have rABCE : regionMask A B C D E mABCE = A ∪ B ∪ C ∪ E := by ext x; simp [regionMask]
  have rABDE : regionMask A B C D E mABDE = A ∪ B ∪ D ∪ E := by ext x; simp [regionMask]
  have rACDE : regionMask A B C D E mACDE = A ∪ C ∪ D ∪ E := by ext x; simp [regionMask]
  have rABC : regionMask A B C D E mABC = A ∪ B ∪ C := by ext x; simp [regionMask]
  have rABD : regionMask A B C D E mABD = A ∪ B ∪ D := by ext x; simp [regionMask]
  have rABE : regionMask A B C D E mABE = A ∪ B ∪ E := by ext x; simp [regionMask]
  have rACD : regionMask A B C D E mACD = A ∪ C ∪ D := by ext x; simp [regionMask]
  have rACE : regionMask A B C D E mACE = A ∪ C ∪ E := by ext x; simp [regionMask]
  have rADE : regionMask A B C D E mADE = A ∪ D ∪ E := by ext x; simp [regionMask]
  have rBCD : regionMask A B C D E mBCD = B ∪ C ∪ D := by ext x; simp [regionMask]
  have rBCE : regionMask A B C D E mBCE = B ∪ C ∪ E := by ext x; simp [regionMask]
  have rBDE : regionMask A B C D E mBDE = B ∪ D ∪ E := by ext x; simp [regionMask]
  have rCDE : regionMask A B C D E mCDE = C ∪ D ∪ E := by ext x; simp [regionMask]
  rw [rAB, rAC, rAD, rAE, rBC, rBD, rCE, rDE, rABCD, rABCE, rABDE, rACDE,
      rABC, rABD, rABE, rACD, rACE, rADE, rBCD, rBCE, rBDE, rCDE] at h
  linarith

/-- **𝒞₅ Orbit 7:**
`S(AB) + S(AC) + S(AD) + S(BC) + S(BE) + S(DE) + S(ABCD) + S(ABCE) + S(ABDE) ≤
 2 S(ABC) + S(ABD) + S(ABE) + S(ACD) + S(ADE) + S(BCE) + S(BDE)`. -/
theorem wireDiagram_C5_orbit7 {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (A ∪ D) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (B ∪ E) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ C ∪ D) + diagramCutEntropy diag (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ D ∪ E) ≤
      2 * diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (A ∪ B ∪ D) +
        diagramCutEntropy diag (A ∪ B ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D) +
        diagramCutEntropy diag (A ∪ D ∪ E) + diagramCutEntropy diag (B ∪ C ∪ E) +
        diagramCutEntropy diag (B ∪ D ∪ E) := by
  have h := diagramCutEntropy_mask_le diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    orbit7Lhs orbit7Rhs orbit7_bool
  simp only [orbit7Lhs, orbit7Rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_one, Nat.cast_ofNat, one_mul, add_zero] at h
  have rAB : regionMask A B C D E mAB = A ∪ B := by ext x; simp [regionMask]
  have rAC : regionMask A B C D E mAC = A ∪ C := by ext x; simp [regionMask]
  have rAD : regionMask A B C D E mAD = A ∪ D := by ext x; simp [regionMask]
  have rBC : regionMask A B C D E mBC = B ∪ C := by ext x; simp [regionMask]
  have rBE : regionMask A B C D E mBE = B ∪ E := by ext x; simp [regionMask]
  have rDE : regionMask A B C D E mDE = D ∪ E := by ext x; simp [regionMask]
  have rABCD : regionMask A B C D E mABCD = A ∪ B ∪ C ∪ D := by ext x; simp [regionMask]
  have rABCE : regionMask A B C D E mABCE = A ∪ B ∪ C ∪ E := by ext x; simp [regionMask]
  have rABDE : regionMask A B C D E mABDE = A ∪ B ∪ D ∪ E := by ext x; simp [regionMask]
  have rABC : regionMask A B C D E mABC = A ∪ B ∪ C := by ext x; simp [regionMask]
  have rABD : regionMask A B C D E mABD = A ∪ B ∪ D := by ext x; simp [regionMask]
  have rABE : regionMask A B C D E mABE = A ∪ B ∪ E := by ext x; simp [regionMask]
  have rACD : regionMask A B C D E mACD = A ∪ C ∪ D := by ext x; simp [regionMask]
  have rADE : regionMask A B C D E mADE = A ∪ D ∪ E := by ext x; simp [regionMask]
  have rBCE : regionMask A B C D E mBCE = B ∪ C ∪ E := by ext x; simp [regionMask]
  have rBDE : regionMask A B C D E mBDE = B ∪ D ∪ E := by ext x; simp [regionMask]
  rw [rAB, rAC, rAD, rBC, rBE, rDE, rABCD, rABCE, rABDE,
      rABC, rABD, rABE, rACD, rADE, rBCE, rBDE] at h
  linarith

/-- **𝒞₅ Orbit 8:**
`S(A) + S(B) + S(C) + S(D) + S(AE) + S(DE) + S(BCE) + S(ABDE) + S(ACDE) ≤
 S(AD) + S(BC) + S(ABE) + S(ACE) + S(ADE) + S(BDE) + S(CDE)`. -/
theorem wireDiagram_C5_orbit8 {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    diagramCutEntropy diag A + diagramCutEntropy diag B +
        diagramCutEntropy diag C + diagramCutEntropy diag D +
        diagramCutEntropy diag (A ∪ E) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ E) + diagramCutEntropy diag (A ∪ B ∪ D ∪ E) +
        diagramCutEntropy diag (A ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ D) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (A ∪ B ∪ E) + diagramCutEntropy diag (A ∪ C ∪ E) +
        diagramCutEntropy diag (A ∪ D ∪ E) + diagramCutEntropy diag (B ∪ D ∪ E) +
        diagramCutEntropy diag (C ∪ D ∪ E) := by
  have h := diagramCutEntropy_mask_le diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    orbit8Lhs orbit8Rhs orbit8_bool
  simp only [orbit8Lhs, orbit8Rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_one, one_mul, add_zero] at h
  have rA : regionMask A B C D E mA = A := by ext x; simp [regionMask]
  have rB : regionMask A B C D E mB = B := by ext x; simp [regionMask]
  have rC : regionMask A B C D E mC = C := by ext x; simp [regionMask]
  have rD : regionMask A B C D E mD = D := by ext x; simp [regionMask]
  have rAE : regionMask A B C D E mAE = A ∪ E := by ext x; simp [regionMask]
  have rDE : regionMask A B C D E mDE = D ∪ E := by ext x; simp [regionMask]
  have rBCE : regionMask A B C D E mBCE = B ∪ C ∪ E := by ext x; simp [regionMask]
  have rABDE : regionMask A B C D E mABDE = A ∪ B ∪ D ∪ E := by ext x; simp [regionMask]
  have rACDE : regionMask A B C D E mACDE = A ∪ C ∪ D ∪ E := by ext x; simp [regionMask]
  have rAD : regionMask A B C D E mAD = A ∪ D := by ext x; simp [regionMask]
  have rBC : regionMask A B C D E mBC = B ∪ C := by ext x; simp [regionMask]
  have rABE : regionMask A B C D E mABE = A ∪ B ∪ E := by ext x; simp [regionMask]
  have rACE : regionMask A B C D E mACE = A ∪ C ∪ E := by ext x; simp [regionMask]
  have rADE : regionMask A B C D E mADE = A ∪ D ∪ E := by ext x; simp [regionMask]
  have rBDE : regionMask A B C D E mBDE = B ∪ D ∪ E := by ext x; simp [regionMask]
  have rCDE : regionMask A B C D E mCDE = C ∪ D ∪ E := by ext x; simp [regionMask]
  rw [rA, rB, rC, rD, rAE, rDE, rBCE, rABDE, rACDE,
      rAD, rBC, rABE, rACE, rADE, rBDE, rCDE] at h
  linarith

/-- **Complete 5-Party Holographic Entropy Cone Theorem (`𝒞₅`, All 8 Orbits / 372 Facets):**
Every `SharedIndexDiagram S` built exclusively from `≤ 3`-terminal shared-index hyperedges
satisfies all 8 symmetry-orbit representatives (hence all 372 facets under `S₆` permutation +
complement symmetry `diagramCutEntropy_compl`) across any pairwise disjoint `A, B, C, D, E ⊆ S`. -/
theorem wireDiagram_satisfies_complete_C5_cone {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    (diagramCutEntropy diag (A ∪ B) ≤ diagramCutEntropy diag A + diagramCutEntropy diag B) ∧
    (diagramCutEntropy diag A + diagramCutEntropy diag B + diagramCutEntropy diag C +
        diagramCutEntropy diag (A ∪ B ∪ C) ≤
      diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (B ∪ C)) ∧
    (diagramCutEntropy diag A + diagramCutEntropy diag (B ∪ C) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (A ∪ D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ D ∪ E)) ∧
    (diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (B ∪ D) + diagramCutEntropy diag (C ∪ E) +
        diagramCutEntropy diag (D ∪ E) + diagramCutEntropy diag (A ∪ B ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (A ∪ B ∪ D) +
        diagramCutEntropy diag (A ∪ C ∪ E) + diagramCutEntropy diag (B ∪ D ∪ E) +
        diagramCutEntropy diag (C ∪ D ∪ E)) ∧
    (diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (A ∪ D) + diagramCutEntropy diag (B ∪ E) +
        diagramCutEntropy diag (C ∪ E) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ D) + diagramCutEntropy diag (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ D ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (A ∪ B ∪ D) +
        diagramCutEntropy diag (A ∪ B ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D) +
        diagramCutEntropy diag (A ∪ C ∪ E) + diagramCutEntropy diag (A ∪ D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ E) + diagramCutEntropy diag (B ∪ D ∪ E) +
        diagramCutEntropy diag (C ∪ D ∪ E)) ∧
    (2 * diagramCutEntropy diag (A ∪ B) + 2 * diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (A ∪ D) + diagramCutEntropy diag (A ∪ E) +
        diagramCutEntropy diag (B ∪ C) + 2 * diagramCutEntropy diag (B ∪ D) +
        diagramCutEntropy diag (C ∪ E) + diagramCutEntropy diag (D ∪ E) +
        2 * diagramCutEntropy diag (A ∪ B ∪ C ∪ D) + 2 * diagramCutEntropy diag (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ D ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D ∪ E) ≤
      3 * diagramCutEntropy diag (A ∪ B ∪ C) + 3 * diagramCutEntropy diag (A ∪ B ∪ D) +
        diagramCutEntropy diag (A ∪ B ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D) +
        3 * diagramCutEntropy diag (A ∪ C ∪ E) + diagramCutEntropy diag (A ∪ D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ D) + diagramCutEntropy diag (B ∪ C ∪ E) +
        diagramCutEntropy diag (B ∪ D ∪ E) + diagramCutEntropy diag (C ∪ D ∪ E)) ∧
    (diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (A ∪ C) +
        diagramCutEntropy diag (A ∪ D) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (B ∪ E) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ C ∪ D) + diagramCutEntropy diag (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy diag (A ∪ B ∪ D ∪ E) ≤
      2 * diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (A ∪ B ∪ D) +
        diagramCutEntropy diag (A ∪ B ∪ E) + diagramCutEntropy diag (A ∪ C ∪ D) +
        diagramCutEntropy diag (A ∪ D ∪ E) + diagramCutEntropy diag (B ∪ C ∪ E) +
        diagramCutEntropy diag (B ∪ D ∪ E)) ∧
    (diagramCutEntropy diag A + diagramCutEntropy diag B +
        diagramCutEntropy diag C + diagramCutEntropy diag D +
        diagramCutEntropy diag (A ∪ E) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (B ∪ C ∪ E) + diagramCutEntropy diag (A ∪ B ∪ D ∪ E) +
        diagramCutEntropy diag (A ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ D) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (A ∪ B ∪ E) + diagramCutEntropy diag (A ∪ C ∪ E) +
        diagramCutEntropy diag (A ∪ D ∪ E) + diagramCutEntropy diag (B ∪ D ∪ E) +
        diagramCutEntropy diag (C ∪ D ∪ E)) :=
  ⟨wireDiagram_C5_orbit1_sa diag A B,
   wireDiagram_C5_orbit2_mmi diag hle3 hAB hBC hAC,
   wireDiagram_C5_orbit3_uplifted_mmi diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE,
   wireDiagram_C5_orbit4_cyclic diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE,
   wireDiagram_C5_orbit5 diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE,
   wireDiagram_C5_orbit6 diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE,
   wireDiagram_C5_orbit7 diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE,
   wireDiagram_C5_orbit8 diag hle3 hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE⟩

/-!
## 5. Sharpness: `|e| = 4` (4-GHZ) Strictly Violates Every Non-SA Orbit (Orbits 2–8)
-/

private lemma singleEdge_diagramCutEntropy {d : ℕ} (_hd : 2 ≤ d)
    (sites X : Finset (Fin 6)) (hne : sites.Nonempty)
    (hcr : (∃ x ∈ sites, x ∈ X) ∧ (∃ y ∈ sites, y ∉ X)) :
    diagramCutEntropy ([⟨sites, hne, d, by omega⟩] : SharedIndexDiagram (Fin 6)) X =
      Real.logb 2 (d : ℝ) := by
  unfold diagramCutEntropy
  have hcr_b : crossesCut ⟨sites, hne, d, by omega⟩ X = true := by
    simp only [crossesCut, decide_eq_true_eq]
    exact hcr
  simp [cutDim, hcr_b]

/-- **Sharpness of `|e| ≤ 3` Across All 7 Holographic Non-SA Orbits (Orbits 2–8):**
While Orbit 1 (Subadditivity) holds for all hyperedge arities, every one of Orbits 2–8 is
strictly violated by an explicit 4-party GHZ hyperedge (`|sites| = 4`, `d ≥ 2`) on `Fin 6`. -/
theorem ghz4_violates_C5_orbits_2_to_8 (d : ℕ) (hd : 2 ≤ d) :
    let A : Finset (Fin 6) := {0}
    let B : Finset (Fin 6) := {1}
    let C : Finset (Fin 6) := {2}
    let D : Finset (Fin 6) := {3}
    let E : Finset (Fin 6) := {4}
    let s0123 : Finset (Fin 6) := {0, 1, 2, 3}
    let s0135 : Finset (Fin 6) := {0, 1, 3, 5}
    let s0235 : Finset (Fin 6) := {0, 2, 3, 5}
    let s1234 : Finset (Fin 6) := {1, 2, 3, 4}
    let d0123 : SharedIndexDiagram (Fin 6) := [⟨s0123, by decide, d, by omega⟩]
    let d0135 : SharedIndexDiagram (Fin 6) := [⟨s0135, by decide, d, by omega⟩]
    let d0235 : SharedIndexDiagram (Fin 6) := [⟨s0235, by decide, d, by omega⟩]
    let d1234 : SharedIndexDiagram (Fin 6) := [⟨s1234, by decide, d, by omega⟩]
    (diagramCutEntropy d0123 (A ∪ B) + diagramCutEntropy d0123 (A ∪ C) +
        diagramCutEntropy d0123 (B ∪ C) <
      diagramCutEntropy d0123 A + diagramCutEntropy d0123 B + diagramCutEntropy d0123 C +
        diagramCutEntropy d0123 (A ∪ B ∪ C)) ∧
    (diagramCutEntropy d0135 (A ∪ B ∪ C) + diagramCutEntropy d0135 (A ∪ D ∪ E) +
        diagramCutEntropy d0135 (B ∪ C ∪ D ∪ E) <
      diagramCutEntropy d0135 A + diagramCutEntropy d0135 (B ∪ C) + diagramCutEntropy d0135 (D ∪ E) +
        diagramCutEntropy d0135 (A ∪ B ∪ C ∪ D ∪ E)) ∧
    (diagramCutEntropy d0235 (A ∪ B ∪ C) + diagramCutEntropy d0235 (A ∪ B ∪ D) +
        diagramCutEntropy d0235 (A ∪ C ∪ E) + diagramCutEntropy d0235 (B ∪ D ∪ E) +
        diagramCutEntropy d0235 (C ∪ D ∪ E) <
      diagramCutEntropy d0235 (A ∪ B) + diagramCutEntropy d0235 (A ∪ C) +
        diagramCutEntropy d0235 (B ∪ D) + diagramCutEntropy d0235 (C ∪ E) +
        diagramCutEntropy d0235 (D ∪ E) + diagramCutEntropy d0235 (A ∪ B ∪ C ∪ D ∪ E)) ∧
    (diagramCutEntropy d0123 (A ∪ B ∪ C) + diagramCutEntropy d0123 (A ∪ B ∪ D) +
        diagramCutEntropy d0123 (A ∪ B ∪ E) + diagramCutEntropy d0123 (A ∪ C ∪ D) +
        diagramCutEntropy d0123 (A ∪ C ∪ E) + diagramCutEntropy d0123 (A ∪ D ∪ E) +
        diagramCutEntropy d0123 (B ∪ C ∪ E) + diagramCutEntropy d0123 (B ∪ D ∪ E) +
        diagramCutEntropy d0123 (C ∪ D ∪ E) <
      diagramCutEntropy d0123 (A ∪ B) + diagramCutEntropy d0123 (A ∪ C) +
        diagramCutEntropy d0123 (A ∪ D) + diagramCutEntropy d0123 (B ∪ E) +
        diagramCutEntropy d0123 (C ∪ E) + diagramCutEntropy d0123 (D ∪ E) +
        diagramCutEntropy d0123 (B ∪ C ∪ D) + diagramCutEntropy d0123 (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy d0123 (A ∪ B ∪ D ∪ E) + diagramCutEntropy d0123 (A ∪ C ∪ D ∪ E)) ∧
    (3 * diagramCutEntropy d1234 (A ∪ B ∪ C) + 3 * diagramCutEntropy d1234 (A ∪ B ∪ D) +
        diagramCutEntropy d1234 (A ∪ B ∪ E) + diagramCutEntropy d1234 (A ∪ C ∪ D) +
        3 * diagramCutEntropy d1234 (A ∪ C ∪ E) + diagramCutEntropy d1234 (A ∪ D ∪ E) +
        diagramCutEntropy d1234 (B ∪ C ∪ D) + diagramCutEntropy d1234 (B ∪ C ∪ E) +
        diagramCutEntropy d1234 (B ∪ D ∪ E) + diagramCutEntropy d1234 (C ∪ D ∪ E) <
      2 * diagramCutEntropy d1234 (A ∪ B) + 2 * diagramCutEntropy d1234 (A ∪ C) +
        diagramCutEntropy d1234 (A ∪ D) + diagramCutEntropy d1234 (A ∪ E) +
        diagramCutEntropy d1234 (B ∪ C) + 2 * diagramCutEntropy d1234 (B ∪ D) +
        diagramCutEntropy d1234 (C ∪ E) + diagramCutEntropy d1234 (D ∪ E) +
        2 * diagramCutEntropy d1234 (A ∪ B ∪ C ∪ D) + 2 * diagramCutEntropy d1234 (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy d1234 (A ∪ B ∪ D ∪ E) + diagramCutEntropy d1234 (A ∪ C ∪ D ∪ E)) ∧
    (2 * diagramCutEntropy d1234 (A ∪ B ∪ C) + diagramCutEntropy d1234 (A ∪ B ∪ D) +
        diagramCutEntropy d1234 (A ∪ B ∪ E) + diagramCutEntropy d1234 (A ∪ C ∪ D) +
        diagramCutEntropy d1234 (A ∪ D ∪ E) + diagramCutEntropy d1234 (B ∪ C ∪ E) +
        diagramCutEntropy d1234 (B ∪ D ∪ E) <
      diagramCutEntropy d1234 (A ∪ B) + diagramCutEntropy d1234 (A ∪ C) +
        diagramCutEntropy d1234 (A ∪ D) + diagramCutEntropy d1234 (B ∪ C) +
        diagramCutEntropy d1234 (B ∪ E) + diagramCutEntropy d1234 (D ∪ E) +
        diagramCutEntropy d1234 (A ∪ B ∪ C ∪ D) + diagramCutEntropy d1234 (A ∪ B ∪ C ∪ E) +
        diagramCutEntropy d1234 (A ∪ B ∪ D ∪ E)) ∧
    (diagramCutEntropy d0123 (A ∪ D) + diagramCutEntropy d0123 (B ∪ C) +
        diagramCutEntropy d0123 (A ∪ B ∪ E) + diagramCutEntropy d0123 (A ∪ C ∪ E) +
        diagramCutEntropy d0123 (A ∪ D ∪ E) + diagramCutEntropy d0123 (B ∪ D ∪ E) +
        diagramCutEntropy d0123 (C ∪ D ∪ E) <
      diagramCutEntropy d0123 A + diagramCutEntropy d0123 B +
        diagramCutEntropy d0123 C + diagramCutEntropy d0123 D +
        diagramCutEntropy d0123 (A ∪ E) + diagramCutEntropy d0123 (D ∪ E) +
        diagramCutEntropy d0123 (B ∪ C ∪ E) + diagramCutEntropy d0123 (A ∪ B ∪ D ∪ E) +
        diagramCutEntropy d0123 (A ∪ C ∪ D ∪ E)) := by
  intro A B C D E s0123 s0135 s0235 s1234 d0123 d0135 d0235 d1234
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat' rw [singleEdge_diagramCutEntropy hd _ _ _ (by decide)]
    linarith
  · repeat' rw [singleEdge_diagramCutEntropy hd _ _ _ (by decide)]
    linarith
  · repeat' rw [singleEdge_diagramCutEntropy hd _ _ _ (by decide)]
    linarith
  · repeat' rw [singleEdge_diagramCutEntropy hd _ _ _ (by decide)]
    linarith
  · repeat' rw [singleEdge_diagramCutEntropy hd _ _ _ (by decide)]
    linarith
  · repeat' rw [singleEdge_diagramCutEntropy hd _ _ _ (by decide)]
    linarith
  · repeat' rw [singleEdge_diagramCutEntropy hd _ _ _ (by decide)]
    linarith

/-!
## 6. Infinite All-Odd-`(2m + 1)` Cyclic Holographic Entropy Cone Family (Bao et al. Theorem 6)
-/

/-- Pairwise 2-vertex cut indicator `1[(u ∈ X) ≠ (v ∈ X)]`. -/
def pairCut {S : Type} [DecidableEq S] (u v : S) (X : Finset S) : ℝ :=
  if (u ∈ X) ≠ (v ∈ X) then 1 else 0

lemma pairCut_comm {S : Type} [DecidableEq S] (u v : S) (X : Finset S) :
    pairCut u v X = pairCut v u X := by
  unfold pairCut
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]

/-- **3-Star / Half-Triangle Cut Realization:**
Every hyperedge `e` of arity `≤ 3` has cut indicator equal to `0` (`|e| ≤ 1`), a single `pairCut`
(`|e| = 2`), or `½` the sum of the 3 `pairCut`s on its triangle (`|e| = 3`). -/
theorem hyperedge_le_three_cut_eq_star {S : Type} [DecidableEq S]
    (e : Hyperedge S) (hle : e.sites.card ≤ 3) :
    (e.sites.card = 1 ∧ ∀ X : Finset S,
      (if crossesCut e X = true then (1 : ℝ) else 0) = 0) ∨
    (∃ u v : S, u ≠ v ∧ e.sites = {u, v} ∧ ∀ X : Finset S,
      (if crossesCut e X = true then (1 : ℝ) else 0) = pairCut u v X) ∨
    (∃ u v w : S, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ e.sites = {u, v, w} ∧ ∀ X : Finset S,
      (if crossesCut e X = true then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) * (pairCut u v X + pairCut v w X + pairCut u w X)) := by
  have hpos : 0 < e.sites.card := Finset.card_pos.mpr e.hne
  have hcases : e.sites.card = 1 ∨ e.sites.card = 2 ∨ e.sites.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · left
    refine ⟨h1, fun X => ?_⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hfalse : crossesCut e X = false := by
      simp only [crossesCut, hu, decide_eq_false_iff_not, not_and, not_exists]
      rintro ⟨x, hx, hxX⟩ y hy
      rw [Finset.mem_singleton] at hx hy
      subst hx hy
      exact fun h => h hxX
    simp [hfalse]
  · right; left
    obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp h2
    refine ⟨u, v, huv, hset, fun X => ?_⟩
    simp only [crossesCut, hset, decide_eq_true_eq, pairCut]
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]
  · right; right
    obtain ⟨u, v, w, huv, huw, hvw, hset⟩ := Finset.card_eq_three.mp h3
    refine ⟨u, v, w, huv, huw, hvw, hset, fun X => ?_⟩
    simp only [crossesCut, hset, decide_eq_true_eq, pairCut]
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> by_cases hw : w ∈ X <;>
      simp [hu, hv, hw] <;> norm_num

/-- Cyclic index block `{i, i + 1, ..., i + L - 1}` modulo `2 * m + 1`. -/
def cyclicBlockIdx (m L : ℕ) (i : Fin (2 * m + 1)) : Finset (Fin (2 * m + 1)) :=
  Finset.univ.image fun j : Fin L =>
    ⟨(i.val + j.val) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos (2 * m))⟩

/-- Cyclic block union `⋃_{j < L} A_{(i + j) mod (2m + 1)}`. -/
def cyclicBlock {S : Type} [DecidableEq S] {m : ℕ}
    (A : Fin (2 * m + 1) → Finset S) (L : ℕ) (i : Fin (2 * m + 1)) : Finset S :=
  (cyclicBlockIdx m L i).biUnion A

/-- Full union `⋃_{i} A_i` across all `2 * m + 1` regions. -/
def cyclicTotal {S : Type} [DecidableEq S] {m : ℕ}
    (A : Fin (2 * m + 1) → Finset S) : Finset S :=
  Finset.univ.biUnion A

private lemma add_mod_inj (N i a b : ℕ) (ha : a < N) (hb : b < N)
    (h : (i + a) % N = (i + b) % N) : a = b := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le a) ha
  have hr : i % N < N := Nat.mod_lt i hN
  rw [Nat.add_mod, Nat.add_mod i b, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  rcases lt_or_ge (i % N + a) N with ha1 | ha1 <;>
    rcases lt_or_ge (i % N + b) N with hb1 | hb1
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; omega
  · have hb2 : i % N + b - N < N := by omega
    rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod hb1, Nat.mod_eq_of_lt hb2] at h; omega
  · have ha2 : i % N + a - N < N := by omega
    rw [Nat.mod_eq_sub_mod ha1, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb1] at h; omega
  · have ha2 : i % N + a - N < N := by omega
    have hb2 : i % N + b - N < N := by omega
    rw [Nat.mod_eq_sub_mod ha1, Nat.mod_eq_of_lt ha2,
      Nat.mod_eq_sub_mod hb1, Nat.mod_eq_of_lt hb2] at h; omega

lemma cyclicBlockIdx_compl (m : ℕ) (i : Fin (2 * m + 1)) :
    cyclicBlockIdx m (m + 1) (i + ⟨m, by omega⟩) = (cyclicBlockIdx m m i)ᶜ := by
  ext x
  simp only [cyclicBlockIdx, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
    Fin.val_add]
  let N := 2 * m + 1
  let t := (x.val + N - i.val) % N
  have ht_lt : t < N := Nat.mod_lt _ (by omega)
  have ht_mod : (i.val + t) % N = x.val := by
    dsimp [t]
    rw [Nat.add_mod_mod]
    have hx := x.isLt
    have hi := i.isLt
    have hadd : i.val + (x.val + N - i.val) = x.val + N := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have huniq : ∀ d : ℕ, d < N → ((i.val + d) % N = x.val ↔ d = t) := by
    intro d hd
    constructor
    · intro hmod
      exact add_mod_inj N i.val d t hd ht_lt (hmod.trans ht_mod.symm)
    · intro heq
      subst heq
      exact ht_mod
  constructor
  · rintro ⟨j, hj⟩ hmem
    obtain ⟨k, hk⟩ := hmem
    have hd1 : m + j.val < N := by dsimp [N]; omega
    have hmod1 : (i.val + (m + j.val)) % N = x.val := by
      have hjv : ((i.val + m) % N + j.val) % N = x.val := congrArg Fin.val hj
      rw [Nat.mod_add_mod, Nat.add_assoc] at hjv
      exact hjv
    have hmod2 : (i.val + k.val) % N = x.val := congrArg Fin.val hk
    have h1 := (huniq (m + j.val) hd1).mp hmod1
    have h2 := (huniq k.val (by dsimp [N]; omega)).mp hmod2
    omega
  · intro hnot
    have hge : m ≤ t := by
      by_contra hlt
      have ht_lt_m : t < m := by omega
      apply hnot
      refine ⟨⟨t, ht_lt_m⟩, Fin.ext ht_mod⟩
    refine ⟨⟨t - m, by dsimp [N] at ht_lt; omega⟩, Fin.ext ?_⟩
    show ((i.val + m) % N + (t - m)) % N = x.val
    rw [Nat.mod_add_mod]
    have hadd : i.val + m + (t - m) = i.val + t := by omega
    rw [hadd]
    exact ht_mod

lemma cyclicBlockIdx_filter_card (m L : ℕ) (hL : L ≤ 2 * m + 1) (r : Fin (2 * m + 1)) :
    (Finset.univ.filter (fun i : Fin (2 * m + 1) => r ∈ cyclicBlockIdx m L i)).card = L := by
  let N := 2 * m + 1
  let g : Fin L → Fin N := fun j =>
    ⟨(r.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hv := congrArg Fin.val hab
    dsimp [g] at hv
    have ha : a.val < N := by dsimp [N]; omega
    have hb : b.val < N := by dsimp [N]; omega
    have heq : a.val = b.val := by
      have hr := r.isLt
      have h1 : (r.val + N - a.val) % N = (r.val + N - b.val) % N := hv
      have ha1 : ((r.val + N - a.val) % N + a.val) % N = r.val := by
        rw [Nat.mod_add_mod]
        have hs : r.val + N - a.val + a.val = r.val + N := by omega
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      have hb1 : ((r.val + N - a.val) % N + b.val) % N = r.val := by
        rw [h1, Nat.mod_add_mod]
        have hs : r.val + N - b.val + b.val = r.val + N := by omega
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      exact add_mod_inj N ((r.val + N - a.val) % N) a.val b.val ha hb (ha1.trans hb1.symm)
    exact Fin.ext heq
  have hfilt : Finset.univ.filter (fun i : Fin N => r ∈ cyclicBlockIdx m L i) =
      Finset.univ.image g := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      cyclicBlockIdx]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, Fin.ext ?_⟩
      dsimp [g]
      have hjv : (i.val + j.val) % N = r.val := congrArg Fin.val hj
      have hjN : j.val < N := by dsimp [N]; omega
      have hiN := i.isLt
      have h1 : (j.val + ((r.val + N - j.val) % N)) % N = r.val := by
        rw [Nat.add_mod_mod]
        have hs : j.val + (r.val + N - j.val) = r.val + N := by omega
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      have h2 : (j.val + i.val) % N = r.val := by rw [Nat.add_comm]; exact hjv
      exact add_mod_inj N j.val _ i.val (Nat.mod_lt _ (by dsimp [N]; omega)) hiN (h1.trans h2.symm)
    · rintro ⟨j, hj⟩
      refine ⟨j, Fin.ext ?_⟩
      subst hj
      dsimp [g]
      rw [Nat.mod_add_mod]
      have hjN : j.val < N := by omega
      have hr := r.isLt
      have hsub : r.val + N - j.val + j.val = r.val + N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  rw [hfilt, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]

/-- Exact 2-edge equality for the `(2m + 1)`-party cyclic holographic expression for all `m`. -/
theorem pair_cut_odd_cyclic_eq {S : Type} [DecidableEq S] {m : ℕ}
    (A : Fin (2 * m + 1) → Finset S)
    (hdisj : ∀ a b : Fin (2 * m + 1), a ≠ b → Disjoint (A a) (A b))
    (u v : S) :
    (∑ i : Fin (2 * m + 1), pairCut u v (cyclicBlock A (m + 1) i)) =
      (∑ i : Fin (2 * m + 1), pairCut u v (cyclicBlock A m i)) +
        pairCut u v (cyclicTotal A) := by
  have hmem_block : ∀ (r : Fin (2 * m + 1)) (z : S), z ∈ A r → ∀ L i,
      (z ∈ cyclicBlock A L i ↔ r ∈ cyclicBlockIdx m L i) := by
    intro r z hzr L i
    simp only [cyclicBlock, Finset.mem_biUnion]
    constructor
    · rintro ⟨s, hs, hzs⟩
      by_cases hrs : r = s
      · subst hrs; exact hs
      · exact absurd hzs (Finset.disjoint_left.mp (hdisj r s hrs) hzr)
    · intro hr
      exact ⟨r, hr, hzr⟩
  by_cases hu : ∃ r, u ∈ A r <;> by_cases hv : ∃ s, v ∈ A s
  · obtain ⟨r, hur⟩ := hu
    obtain ⟨s, hvs⟩ := hv
    have huT : u ∈ cyclicTotal A := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hur⟩
    have hvT : v ∈ cyclicTotal A := Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hvs⟩
    have hpT : pairCut u v (cyclicTotal A) = 0 := by simp [pairCut, huT, hvT]
    rw [hpT, add_zero]
    by_cases hrs : r = s
    · subst hrs
      have hl : ∀ i, pairCut u v (cyclicBlock A (m + 1) i) = 0 := fun i => by
        simp [pairCut, hmem_block r u hur, hmem_block r v hvs]
      have hr' : ∀ i, pairCut u v (cyclicBlock A m i) = 0 := fun i => by
        simp [pairCut, hmem_block r u hur, hmem_block r v hvs]
      simp [hl, hr']
    · let e : Fin (2 * m + 1) ≃ Fin (2 * m + 1) := Equiv.addRight ⟨m, by omega⟩
      rw [← Equiv.sum_comp e (fun i => pairCut u v (cyclicBlock A (m + 1) i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [e, pairCut]
      simp only [hmem_block r u hur, hmem_block s v hvs, cyclicBlockIdx_compl,
        Finset.mem_compl]
      by_cases hr : r ∈ cyclicBlockIdx m m i <;> by_cases hs : s ∈ cyclicBlockIdx m m i <;>
        simp [hr, hs]
  · obtain ⟨r, hur⟩ := hu
    have huT : u ∈ cyclicTotal A := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hur⟩
    have hvT : v ∉ cyclicTotal A := by
      intro hm
      obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hm
      exact hv ⟨s, hvs⟩
    have hvB : ∀ L i, v ∉ cyclicBlock A L i := fun L i hm => by
      obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hm
      exact hv ⟨s, hvs⟩
    have hpT : pairCut u v (cyclicTotal A) = 1 := by simp [pairCut, huT, hvT]
    have hsum_eq : ∀ L ≤ 2 * m + 1,
        (∑ i : Fin (2 * m + 1), pairCut u v (cyclicBlock A L i)) = (L : ℝ) := by
      intro L hL
      have hterm : ∀ i : Fin (2 * m + 1),
          pairCut u v (cyclicBlock A L i) =
            if r ∈ cyclicBlockIdx m L i then (1 : ℝ) else 0 := fun i => by
        simp only [pairCut, hmem_block r u hur, hvB L i]
        by_cases hr : r ∈ cyclicBlockIdx m L i <;> simp [hr]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast cyclicBlockIdx_filter_card m L hL r
    rw [hsum_eq (m + 1) (by omega), hsum_eq m (by omega), hpT]
    push_cast
    ring
  · obtain ⟨s, hvs⟩ := hv
    have hvT : v ∈ cyclicTotal A := Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hvs⟩
    have huT : u ∉ cyclicTotal A := by
      intro hm
      obtain ⟨r, _, hur⟩ := Finset.mem_biUnion.mp hm
      exact hu ⟨r, hur⟩
    have huB : ∀ L i, u ∉ cyclicBlock A L i := fun L i hm => by
      obtain ⟨r, _, hur⟩ := Finset.mem_biUnion.mp hm
      exact hu ⟨r, hur⟩
    have hpT : pairCut u v (cyclicTotal A) = 1 := by simp [pairCut, huT, hvT]
    have hsum_eq : ∀ L ≤ 2 * m + 1,
        (∑ i : Fin (2 * m + 1), pairCut u v (cyclicBlock A L i)) = (L : ℝ) := by
      intro L hL
      have hterm : ∀ i : Fin (2 * m + 1),
          pairCut u v (cyclicBlock A L i) =
            if s ∈ cyclicBlockIdx m L i then (1 : ℝ) else 0 := fun i => by
        simp only [pairCut, huB L i, hmem_block s v hvs]
        by_cases hs : s ∈ cyclicBlockIdx m L i <;> simp [hs]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast cyclicBlockIdx_filter_card m L hL s
    rw [hsum_eq (m + 1) (by omega), hsum_eq m (by omega), hpT]
    push_cast
    ring
  · have huT : u ∉ cyclicTotal A := fun hm =>
      let ⟨r, _, hur⟩ := Finset.mem_biUnion.mp hm; hu ⟨r, hur⟩
    have hvT : v ∉ cyclicTotal A := fun hm =>
      let ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hm; hv ⟨s, hvs⟩
    have huB : ∀ L i, u ∉ cyclicBlock A L i := fun L i hm =>
      let ⟨r, _, hur⟩ := Finset.mem_biUnion.mp hm; hu ⟨r, hur⟩
    have hvB : ∀ L i, v ∉ cyclicBlock A L i := fun L i hm =>
      let ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hm; hv ⟨s, hvs⟩
    simp [pairCut, huT, hvT, huB, hvB]

/-- **Infinite `(2m + 1)`-Party Cyclic Equality on `|e| ≤ 3` Diagrams:**
Every diagram with hyperedges of arity `≤ 3` satisfies Bao et al.'s `(2m + 1)`-party cyclic
holographic entropy relation with exact equality for all `m ≥ 1`. -/
theorem wireDiagram_odd_cyclic_eq {S : Type} [DecidableEq S] {m : ℕ}
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    (A : Fin (2 * m + 1) → Finset S)
    (hdisj : ∀ a b : Fin (2 * m + 1), a ≠ b → Disjoint (A a) (A b)) :
    (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A (m + 1) i)) =
      (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A m i)) +
        diagramCutEntropy diag (cyclicTotal A) := by
  simp_rw [diagramCutEntropy_eq_sum]
  induction diag with
  | nil => simp
  | cons e es ih =>
    have he3 : e.sites.card ≤ 3 := hle3 e (by simp)
    have hes3 : ∀ e' ∈ es, e'.sites.card ≤ 3 := fun e' he' => hle3 e' (by simp [he'])
    have ih' := ih hes3
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    have hedge :
        (∑ i : Fin (2 * m + 1),
          if crossesCut e (cyclicBlock A (m + 1) i) = true then Real.logb 2 (e.dim : ℝ) else 0) =
        (∑ i : Fin (2 * m + 1),
          if crossesCut e (cyclicBlock A m i) = true then Real.logb 2 (e.dim : ℝ) else 0) +
        (if crossesCut e (cyclicTotal A) = true then Real.logb 2 (e.dim : ℝ) else 0) := by
      have hfactor : ∀ X : Finset S,
          (if crossesCut e X = true then Real.logb 2 (e.dim : ℝ) else 0) =
            (if crossesCut e X = true then (1 : ℝ) else 0) * Real.logb 2 (e.dim : ℝ) := by
        intro X; split_ifs <;> ring
      simp_rw [hfactor, ← Finset.sum_mul, ← add_mul]
      congr 1
      rcases hyperedge_le_three_cut_eq_star e he3 with
        ⟨_, h0⟩ | ⟨u, v, _, _, h2⟩ | ⟨u, v, w, _, _, _, _, h3⟩
      · simp [h0]
      · simp_rw [h2]
        exact pair_cut_odd_cyclic_eq A hdisj u v
      · simp_rw [h3, ← Finset.mul_sum, Finset.sum_add_distrib, ← mul_add]
        congr 1
        have h12 := pair_cut_odd_cyclic_eq A hdisj u v
        have h23 := pair_cut_odd_cyclic_eq A hdisj v w
        have h13 := pair_cut_odd_cyclic_eq A hdisj u w
        linarith
    linarith

/-- **Bao et al. Theorem 6 (Infinite `(2m + 1)`-Party Cyclic Holographic Inequalities):**
For every `m ≥ 1` and every `≤ 3`-arity hypergraph diagram, the `(2m + 1)`-party cyclic inequality
holds for all pairwise disjoint regions `A : Fin (2 * m + 1) → Finset S`. -/
theorem wireDiagram_all_odd_cyclic_facets {S : Type} [DecidableEq S] {m : ℕ}
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    (A : Fin (2 * m + 1) → Finset S)
    (hdisj : ∀ a b : Fin (2 * m + 1), a ≠ b → Disjoint (A a) (A b)) :
    (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A m i)) +
        diagramCutEntropy diag (cyclicTotal A) ≤
      ∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A (m + 1) i) :=
  (wireDiagram_odd_cyclic_eq diag hle3 A hdisj).ge

private lemma cyclicBlockIdx_hits_01m1 {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (hL : m ≤ L)
    (i : Fin (2 * m + 1)) :
    (⟨0, by omega⟩ : Fin (2 * m + 1)) ∈ cyclicBlockIdx m L i ∨
    (⟨1, by omega⟩ : Fin (2 * m + 1)) ∈ cyclicBlockIdx m L i ∨
    (⟨m + 1, by omega⟩ : Fin (2 * m + 1)) ∈ cyclicBlockIdx m L i := by
  simp only [cyclicBlockIdx, Finset.mem_image, Finset.mem_univ, true_and]
  by_cases hi0 : i.val = 0
  · left; refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩; simp [hi0]
  · by_cases hi1 : i.val = 1
    · right; left; refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
      simp [hi1, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
    · by_cases him : i.val ≤ m + 1
      · right; right
        refine ⟨⟨m + 1 - i.val, by omega⟩, Fin.ext ?_⟩
        have hadd : i.val + (m + 1 - i.val) = m + 1 := by omega
        simp [hadd, Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1)]
      · left
        refine ⟨⟨2 * m + 1 - i.val, by omega⟩, Fin.ext ?_⟩
        have hadd : i.val + (2 * m + 1 - i.val) = 2 * m + 1 := by omega
        simp [hadd]

/-- **Universal `|e| = 4` Violation Across the Entire Infinite Odd-Cyclic Family:**
For every `m ≥ 1` and `d ≥ 2`, a single 4-site GHZ hyperedge `{0, 1, m + 1, 2m + 1}` on
`Fin (2m + 2)` strictly violates the `(2m + 1)`-party cyclic holographic inequality, proving
`|e| ≤ 3` is the exact arity boundary for ALL `m ≥ 1`. -/
theorem ghz4_violates_all_odd_cyclic_facets (m d : ℕ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
    let A : Fin (2 * m + 1) → Finset (Fin (2 * m + 2)) :=
      fun i => {⟨i.val, by omega⟩}
    let s4 : Finset (Fin (2 * m + 2)) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨m + 1, by omega⟩, ⟨2 * m + 1, by omega⟩}
    let diag : SharedIndexDiagram (Fin (2 * m + 2)) := [⟨s4, by simp [s4], d, by omega⟩]
    (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A (m + 1) i)) <
      (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A m i)) +
        diagramCutEntropy diag (cyclicTotal A) := by
  intro A s4 diag
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  have hpur_not_block : ∀ L i, (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ∉ cyclicBlock A L i := by
    intro L i hmem
    simp only [cyclicBlock, A, Finset.mem_biUnion, Finset.mem_singleton] at hmem
    rcases hmem with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    dsimp at hv
    omega
  have hpur_not_total : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ∉ cyclicTotal A := by
    intro hmem
    simp only [cyclicTotal, A, Finset.mem_biUnion, Finset.mem_singleton] at hmem
    rcases hmem with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    dsimp at hv
    omega
  have hblock_hit : ∀ L, m ≤ L → ∀ i : Fin (2 * m + 1),
      crossesCut ⟨s4, by simp [s4], d, by omega⟩ (cyclicBlock A L i) = true := by
    intro L hL i
    simp only [crossesCut, decide_eq_true_eq]
    refine ⟨?_, ⟨⟨2 * m + 1, by omega⟩, by simp [s4], hpur_not_block L i⟩⟩
    rcases cyclicBlockIdx_hits_01m1 hm L hL i with h0 | h1 | hm1
    · exact ⟨⟨0, by omega⟩, by simp [s4], Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, h0, by simp [A]⟩⟩
    · exact ⟨⟨1, by omega⟩, by simp [s4], Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, h1, by simp [A]⟩⟩
    · exact ⟨⟨m + 1, by omega⟩, by simp [s4], Finset.mem_biUnion.mpr ⟨⟨m + 1, by omega⟩, hm1, by simp [A]⟩⟩
  have htot_hit : crossesCut ⟨s4, by simp [s4], d, by omega⟩ (cyclicTotal A) = true := by
    simp only [crossesCut, decide_eq_true_eq]
    exact ⟨⟨⟨0, by omega⟩, by simp [s4],
      Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [A]⟩⟩,
      ⟨⟨2 * m + 1, by omega⟩, by simp [s4], hpur_not_total⟩⟩
  have hEnt : ∀ X : Finset (Fin (2 * m + 2)),
      crossesCut ⟨s4, by simp [s4], d, by omega⟩ X = true →
      diagramCutEntropy diag X = Real.logb 2 (d : ℝ) := fun X hcr => by
    unfold diagramCutEntropy
    simp [diag, cutDim, hcr]
  have hL : (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A (m + 1) i)) =
      ((2 * m + 1 : ℕ) : ℝ) * Real.logb 2 (d : ℝ) := by
    simp_rw [fun i => hEnt _ (hblock_hit (m + 1) (by omega) i)]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hRm : (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A m i)) =
      ((2 * m + 1 : ℕ) : ℝ) * Real.logb 2 (d : ℝ) := by
    simp_rw [fun i => hEnt _ (hblock_hit m le_rfl i)]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hRt : diagramCutEntropy diag (cyclicTotal A) = Real.logb 2 (d : ℝ) :=
    hEnt _ htot_hit
  rw [hL, hRm, hRt]
  linarith

/-- For every `m ≥ 1` and `d ≥ 2`, the full `(2m + 2)`-party GHZ state strictly violates the
`(2m + 1)`-party cyclic holographic inequality. -/
theorem ghz_even_violates_odd_cyclic_facet (m d : ℕ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
    let A : Fin (2 * m + 1) → Finset (Fin (2 * m + 2)) :=
      fun i => {⟨i.val, by omega⟩}
    let diag : SharedIndexDiagram (Fin (2 * m + 2)) :=
      [⟨Finset.univ, Finset.univ_nonempty, d, by omega⟩]
    (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A (m + 1) i)) <
      (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A m i)) +
        diagramCutEntropy diag (cyclicTotal A) := by
  intro A diag
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  have hpur_not_block : ∀ L i, (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ∉ cyclicBlock A L i := by
    intro L i hmem
    simp only [cyclicBlock, A, Finset.mem_biUnion, Finset.mem_singleton] at hmem
    rcases hmem with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    dsimp at hv
    omega
  have hpur_not_total : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ∉ cyclicTotal A := by
    intro hmem
    simp only [cyclicTotal, A, Finset.mem_biUnion, Finset.mem_singleton] at hmem
    rcases hmem with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    dsimp at hv
    omega
  have hblock_hit : ∀ L, 1 ≤ L → ∀ i : Fin (2 * m + 1),
      crossesCut ⟨Finset.univ, Finset.univ_nonempty, d, by omega⟩ (cyclicBlock A L i) = true := by
    intro L hL i
    simp only [crossesCut, decide_eq_true_eq]
    refine ⟨⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩,
      ⟨⟨2 * m + 1, by omega⟩, Finset.mem_univ _, hpur_not_block L i⟩⟩
    refine Finset.mem_biUnion.mpr ⟨i, ?_, by simp [A]⟩
    simp only [cyclicBlockIdx, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨0, by omega⟩, Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])⟩
  have htot_hit : crossesCut ⟨Finset.univ, Finset.univ_nonempty, d, by omega⟩ (cyclicTotal A) = true := by
    simp only [crossesCut, decide_eq_true_eq]
    exact ⟨⟨⟨0, by omega⟩, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [A]⟩⟩,
      ⟨⟨2 * m + 1, by omega⟩, Finset.mem_univ _, hpur_not_total⟩⟩
  have hEnt : ∀ X : Finset (Fin (2 * m + 2)),
      crossesCut ⟨Finset.univ, Finset.univ_nonempty, d, by omega⟩ X = true →
      diagramCutEntropy diag X = Real.logb 2 (d : ℝ) := fun X hcr => by
    unfold diagramCutEntropy
    simp [diag, cutDim, hcr]
  have hL : (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A (m + 1) i)) =
      ((2 * m + 1 : ℕ) : ℝ) * Real.logb 2 (d : ℝ) := by
    simp_rw [fun i => hEnt _ (hblock_hit (m + 1) (by omega) i)]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hRm : (∑ i : Fin (2 * m + 1), diagramCutEntropy diag (cyclicBlock A m i)) =
      ((2 * m + 1 : ℕ) : ℝ) * Real.logb 2 (d : ℝ) := by
    simp_rw [fun i => hEnt _ (hblock_hit m hm i)]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hRt : diagramCutEntropy diag (cyclicTotal A) = Real.logb 2 (d : ℝ) :=
    hEnt _ htot_hit
  rw [hL, hRm, hRt]
  linarith

end ATG.Tier3
