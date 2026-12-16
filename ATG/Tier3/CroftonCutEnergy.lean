import ATG.Tier2.CroftonPlacedTensors
import ATG.Tier3.BoxBoundaryContraction
import ATG.Tier3.Mod2CutRigidity
import ATG.Geometry.HyperbolicCrofton

/-!
# Unconditional Crofton Cut-Energy Lower Bounds (Zero `sys` Quantifier)

Instead of assuming a full `CroftonSpectralSystem X` (which asks for a Hahn–Banach asymptotic
spectrum functional over all `ℂ`-tensors), we define the **elementary Crofton cut-energy**
`croftonCutEnergy emb T` directly from the Crofton wall measure `CroftonSpace.mu` and
the bipartite matrix ranks `(PlacedTensor.flattenCut T A).rank`:

  `E_cut(emb, T) = ½ ∑_{A ⊂ S} μ(cutWalls emb A) · log₂ rank(flattenCut T A)`

This functional is:
1. **Unconditional** (exists on every `CroftonSpace X` without any `sys` hypothesis),
2. **Monotone under local tensor restrictions** (`croftonCutEnergy_mono_restrict`),
3. **Exact on arbitrary `SharedIndexDiagram S`** (`diagramCroftonCost_eq_sum_cutDim`),
4. **Rigid modulo 2** (`mod2_unconditional_croftonCutEnergy_rigidity`): for any `b = 0, q ≥ 1, L = 0`
   approximation `Z` of `SharedIndexDiagram.eval diag`, `diagramCroftonCost emb diag ≤ E_cut(emb, Z)`.
-/

noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory ATG.Tier2 ATG.Geometry

namespace ATG.Tier3

/-!
## 1. Cut-Wall Partitions & Elementary Crofton Cut-Energy
-/

/-- The set of walls that induce the exact bipartite cut `(A, Aᶜ)` on `emb : S ↪ X`:
points in `A` lie on side `false`, and points in `Aᶜ` lie on side `true`. -/
def cutWalls {X : Type*} [CroftonSpace X] {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ X) (A : Finset S) : Set (CroftonSpace.Wall X) :=
  {w | ∀ x : S, CroftonSpace.side w (emb x) = false ↔ x ∈ A}

/-- All nontrivial proper nonempty subsets `A ⊂ S`. -/
def nontrivialCuts (S : Type*) [Fintype S] [DecidableEq S] : Finset (Finset S) :=
  Finset.univ.filter fun A : Finset S => A.Nonempty ∧ A ≠ Finset.univ

/-- The unconditional Crofton cut-energy of a placed tensor `T`:
half the Crofton-weighted sum of bipartite log-ranks over all nontrivial cuts `A ⊂ S`. -/
def croftonCutEnergy {X : Type*} [CroftonSpace X] {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ X) {n : BondProfile S} (T : PlacedTensor ℂ S n) : ℝ :=
  (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S,
    (CroftonSpace.mu (cutWalls emb A)).toReal *
      Real.logb 2 ((PlacedTensor.flattenCut T A).rank : ℝ)

/-- Geometric hull wire cost `∑_ν Δ(I_ν) log₂ d_ν` on an arbitrary `CroftonSpace X`. -/
def diagramCroftonCost {X : Type*} [CroftonSpace X] {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X) (diag : SharedIndexDiagram S) : ℝ :=
  (diag.map fun e => croftonWidth (e.sites.map emb) * Real.logb 2 (e.dim : ℝ)).sum

lemma diagramCroftonCost_eq_totalWeight {D : ℕ} [CalibratedEuclideanCrofton D]
    {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ Euc D) (diag : SharedIndexDiagram S) :
    diagramCroftonCost emb diag = SharedIndexDiagram.totalWeight emb diag := rfl

lemma logb_nat_mono {a b : ℕ} (hab : a ≤ b) :
    Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    rw [Nat.cast_zero, Real.logb_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb))
  · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    exact Real.logb_le_logb_of_le (by norm_num) ha_pos (by exact_mod_cast hab)

/-!
## 2. Measurability, Disjointness & Hyperedge Wall Decomposition
-/

lemma measurableSet_cutWalls {X : Type*} [CroftonSpace X] {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})
    (A : Finset S) :
    MeasurableSet (cutWalls emb A) := by
  have hset : cutWalls emb A = ⋂ x : S,
      if x ∈ A then {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false}
      else ({w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})ᶜ := by
    ext w
    simp only [cutWalls, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun x => ?_
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  rw [hset]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ A
  · rw [if_pos hx]; exact hmeas x
  · rw [if_neg hx]; exact (hmeas x).compl

lemma cutWalls_pairwiseDisjoint {X : Type*} [CroftonSpace X] {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ X) :
    Set.PairwiseDisjoint (nontrivialCuts S : Set (Finset S)) (cutWalls emb) := by
  intro A _ B _ hAB
  change Disjoint (cutWalls emb A) (cutWalls emb B)
  rw [Set.disjoint_left]
  intro w hwA hwB
  apply hAB
  ext x
  exact (hwA x).symm.trans (hwB x)

lemma croftonWidth_eq_sum_cutWalls {X : Type*} [CroftonSpace X] {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})
    (e : Hyperedge S) :
    croftonWidth (e.sites.map emb) =
      (1 / 2 : ℝ) * ∑ A ∈ (nontrivialCuts S).filter (fun A => crossesCut e A = true),
        (CroftonSpace.mu (cutWalls emb A)).toReal := by
  let cuts_e : Finset (Finset S) := (nontrivialCuts S).filter (fun A => crossesCut e A = true)
  have hunion : separatingWalls (e.sites.map emb) = ⋃ A ∈ cuts_e, cutWalls emb A := by
    ext w
    simp only [separatingWalls, Finset.mem_map, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, cuts_e, nontrivialCuts]
    constructor
    · rintro ⟨⟨x₀, ⟨sx, hsx, rfl⟩, hxf⟩, ⟨y₀, ⟨sy, hsy, rfl⟩, hyt⟩⟩
      let A : Finset S := Finset.univ.filter fun x : S => CroftonSpace.side w (emb x) = false
      refine ⟨A, ⟨⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
      · exact ⟨sx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf⟩⟩
      · intro hA
        have hsyA : sy ∈ A := hA.symm ▸ Finset.mem_univ sy
        have hsyf : CroftonSpace.side w (emb sy) = false := (Finset.mem_filter.mp hsyA).2
        rw [hsyf] at hyt
        exact Bool.false_ne_true hyt
      · simp only [crossesCut, decide_eq_true_eq]
        refine ⟨⟨sx, hsx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf⟩⟩,
          ⟨sy, hsy, ?_⟩⟩
        intro hsyA
        have hsyf : CroftonSpace.side w (emb sy) = false := (Finset.mem_filter.mp hsyA).2
        rw [hsyf] at hyt
        exact Bool.false_ne_true hyt
      · intro x
        simp [A]
    · rintro ⟨A, ⟨_, hcr⟩, hwA⟩
      simp only [crossesCut, decide_eq_true_eq] at hcr
      rcases hcr with ⟨⟨sx, hsx, hsxA⟩, ⟨sy, hsy, hsyA⟩⟩
      refine ⟨⟨emb sx, ⟨sx, hsx, rfl⟩, (hwA sx).mpr hsxA⟩,
        ⟨emb sy, ⟨sy, hsy, rfl⟩, ?_⟩⟩
      cases h : CroftonSpace.side w (emb sy)
      · exact absurd ((hwA sy).mp h) hsyA
      · rfl
  have hdisj : Set.PairwiseDisjoint (cuts_e : Set (Finset S)) (cutWalls emb) :=
    (cutWalls_pairwiseDisjoint emb).subset (Finset.filter_subset _ _)
  have hmu : CroftonSpace.mu (separatingWalls (e.sites.map emb)) =
      ∑ A ∈ cuts_e, CroftonSpace.mu (cutWalls emb A) := by
    rw [hunion]
    exact measure_biUnion_finset hdisj fun A _ => measurableSet_cutWalls emb hmeas A
  have hfin : ∀ A ∈ cuts_e, CroftonSpace.mu (cutWalls emb A) ≠ ⊤ := by
    intro A hA
    have hsub : cutWalls emb A ⊆ separatingWalls (e.sites.map emb) := by
      rw [hunion]
      exact Set.subset_biUnion_of_mem hA
    exact ne_top_of_le_ne_top (CroftonSpace.cut_finite (e.sites.map emb)).ne (measure_mono hsub)
  unfold croftonWidth
  rw [hmu, ENNReal.toReal_sum hfin]

/-!
## 3. Monotonicity of `croftonCutEnergy` Under Local Restrictions
-/

private lemma prod_split_cut {S : Type*} [Fintype S] [DecidableEq S] (A : Finset S)
    (g : S → ℂ) :
    (∏ x : S, g x) = (∏ x : {x : S // x ∈ A}, g x.1) * (∏ x : {x : S // x ∉ A}, g x.1) := by
  have heq := (Fintype.prod_equiv (Equiv.sumCompl (fun x : S => x ∈ A))
    (fun z => match z with | Sum.inl x => g x.1 | Sum.inr x => g x.1) g
    (fun z => by cases z <;> rfl)).symm
  rw [heq, Fintype.prod_sum_type]

/-- Local tensor restrictions can never increase any bipartite cut rank. -/
theorem flattenCut_restrict_rank_le {S : Type*} [Fintype S] [DecidableEq S]
    {n m : BondProfile S}
    (f : ∀ x : S, Matrix (Fin (m x)) (Fin (n x)) ℂ)
    (T : PlacedTensor ℂ S n) (A : Finset S) :
    (PlacedTensor.flattenCut (PlacedTensor.restrict f T) A).rank ≤
      (PlacedTensor.flattenCut T A).rank := by
  let Lf : Matrix ((x : {x : S // x ∈ A}) → Fin (m x.1))
                  ((x : {x : S // x ∈ A}) → Fin (n x.1)) ℂ :=
    Matrix.of fun rm rn => ∏ x : {x : S // x ∈ A}, f x.1 (rm x) (rn x)
  let Rf : Matrix ((x : {x : S // x ∉ A}) → Fin (n x.1))
                  ((x : {x : S // x ∉ A}) → Fin (m x.1)) ℂ :=
    Matrix.of fun cn cm => ∏ x : {x : S // x ∉ A}, f x.1 (cm x) (cn x)
  let eIdx : ((x : S) → Fin (n x)) ≃
      ((x : {x : S // x ∈ A}) → Fin (n x.1)) × ((x : {x : S // x ∉ A}) → Fin (n x.1)) :=
    { toFun := fun i => (fun x => i x.1, fun x => i x.1)
      invFun := fun p x => if h : x ∈ A then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩
      left_inv := fun i => by ext x; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  have hfac : PlacedTensor.flattenCut (PlacedTensor.restrict f T) A =
      Lf * PlacedTensor.flattenCut T A * Rf := by
    ext rm cm
    simp only [PlacedTensor.flattenCut, PlacedTensor.restrict, Matrix.mul_apply,
      Lf, Rf, Matrix.of_apply]
    rw [Fintype.sum_equiv eIdx _ (fun p =>
      ((∏ x : {x : S // x ∈ A}, f x.1 (rm x) (p.1 x)) *
        (∏ x : {x : S // x ∉ A}, f x.1 (cm x) (p.2 x))) *
        T (fun x => if h : x ∈ A then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩))]
    · rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cn _ => Finset.sum_congr rfl fun rn _ => ?_
      ring
    · intro i
      have hprod := prod_split_cut A (fun x => f x (if h : x ∈ A then rm ⟨x, h⟩ else cm ⟨x, h⟩) (i x))
      have h1 : (∏ x : {x : S // x ∈ A}, f x.1 (if h : x.1 ∈ A then rm ⟨x.1, h⟩ else cm ⟨x.1, h⟩) (i x.1)) =
          ∏ x : {x : S // x ∈ A}, f x.1 (rm x) (i x.1) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        simp [x.2]
      have h2 : (∏ x : {x : S // x ∉ A}, f x.1 (if h : x.1 ∈ A then rm ⟨x.1, h⟩ else cm ⟨x.1, h⟩) (i x.1)) =
          ∏ x : {x : S // x ∉ A}, f x.1 (cm x) (i x.1) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        simp [x.2]
      rw [h1, h2] at hprod
      rw [hprod]
      congr 2
      ext x
      split_ifs <;> rfl
  rw [hfac]
  exact le_trans (Matrix.rank_mul_le_left _ Rf) (Matrix.rank_mul_le_right Lf _)

/-- **Unconditional Monotonicity:** `croftonCutEnergy` cannot increase under any local
tensor restriction, without any `CroftonSpectralSystem` hypothesis. -/
theorem croftonCutEnergy_mono_restrict {X : Type*} [CroftonSpace X]
    {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ X) {n m : BondProfile S}
    (f : ∀ x : S, Matrix (Fin (m x)) (Fin (n x)) ℂ)
    (T : PlacedTensor ℂ S n) :
    croftonCutEnergy emb (PlacedTensor.restrict f T) ≤ croftonCutEnergy emb T := by
  unfold croftonCutEnergy
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun A _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact logb_nat_mono (flattenCut_restrict_rank_le f T A)

/-!
## 4. Exact Diagram Decomposition & Unconditional Mod-2 Cut-Energy Rigidity
-/

/-- Exact cut-energy formula for `diagramCroftonCost emb diag` on any `CroftonSpace X`. -/
theorem diagramCroftonCost_eq_sum_cutDim {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})
    (diag : SharedIndexDiagram S) :
    diagramCroftonCost emb diag =
      (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal * Real.logb 2 (cutDim diag A : ℝ) := by
  induction diag with
  | nil =>
    simp [diagramCroftonCost, cutDim]
  | cons e es ih =>
    have hhead : croftonWidth (e.sites.map emb) * Real.logb 2 (e.dim : ℝ) =
        (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S,
          (CroftonSpace.mu (cutWalls emb A)).toReal *
            (if crossesCut e A = true then Real.logb 2 (e.dim : ℝ) else 0) := by
      rw [croftonWidth_eq_sum_cutWalls emb hmeas e]
      have hmul : (∑ A ∈ (nontrivialCuts S).filter (fun A => crossesCut e A = true),
            (CroftonSpace.mu (cutWalls emb A)).toReal) * Real.logb 2 (e.dim : ℝ) =
          ∑ A ∈ nontrivialCuts S,
            (CroftonSpace.mu (cutWalls emb A)).toReal *
              (if crossesCut e A = true then Real.logb 2 (e.dim : ℝ) else 0) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs <;> ring
      rw [mul_assoc, hmul]
    have hstep : ∀ A : Finset S,
        Real.logb 2 (cutDim (e :: es) A : ℝ) =
          (if crossesCut e A = true then Real.logb 2 (e.dim : ℝ) else 0) +
          Real.logb 2 (cutDim es A : ℝ) := by
      intro A
      change Real.logb 2 (((if crossesCut e A = true then e.dim else 1) * cutDim es A : ℕ) : ℝ) =
          (if crossesCut e A = true then Real.logb 2 (e.dim : ℝ) else 0) +
          Real.logb 2 (cutDim es A : ℝ)
      have hdim_pos : (0 : ℝ) < (e.dim : ℝ) := Nat.cast_pos.mpr e.hdim
      have hcut_pos : (0 : ℝ) < (cutDim es A : ℝ) := Nat.cast_pos.mpr (cutDim_pos es A)
      by_cases hcr : crossesCut e A = true
      · rw [hcr, if_pos rfl, if_pos rfl, Nat.cast_mul]
        exact Real.logb_mul hdim_pos.ne' hcut_pos.ne'
      · simp [hcr]
    unfold diagramCroftonCost
    simp only [List.map_cons, List.sum_cons]
    change croftonWidth (e.sites.map emb) * Real.logb 2 (e.dim : ℝ) + diagramCroftonCost emb es = _
    rw [hhead, ih]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hstep A]
    ring

/-- **Unconditional Mod-2 Crofton Cut-Energy Rigidity (Zero `sys` Quantifier):**
On ANY `CroftonSpace X`, for ANY `SharedIndexDiagram S` and ANY `TwoErrorDecomp (eval diag) 0 q`
with `q ≥ 1` and `dec.L = 0`, the dyadic approximation `dec.Z` unconditionally satisfies:
`diagramCroftonCost emb diag ≤ croftonCutEnergy emb dec.Z`
regardless of `‖G‖_F` — with ZERO dependence on `CroftonSpectralSystem X`. -/
theorem mod2_unconditional_croftonCutEnergy_rigidity {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})
    (diag : SharedIndexDiagram S) (q : ℕ)
    (dec : TwoErrorDecomp (SharedIndexDiagram.eval diag) 0 q)
    (hL : dec.L = 0) :
    diagramCroftonCost emb diag ≤ croftonCutEnergy emb dec.Z := by
  rw [diagramCroftonCost_eq_sum_cutDim emb hmeas diag]
  unfold croftonCutEnergy
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun A _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact logb_nat_mono (mod2_sharedIndexDiagram_cut_rank_ge diag A q dec hL)

/-- Concrete unconditional mod-2 cut-energy rigidity on the Poincaré Upper Half-Plane `ℍ`:
measurability of wall cuts is discharged automatically by `measurableSet_hypSide_false`. -/
theorem mod2_hyperbolic_croftonCutEnergy_rigidity
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ UpperHalfPlane)
    (diag : SharedIndexDiagram S) (q : ℕ)
    (dec : TwoErrorDecomp (SharedIndexDiagram.eval diag) 0 q)
    (hL : dec.L = 0) :
    diagramCroftonCost emb diag ≤ croftonCutEnergy emb dec.Z :=
  mod2_unconditional_croftonCutEnergy_rigidity emb
    (fun x => measurableSet_hypSide_false (emb x)) diag q dec hL

end ATG.Tier3
