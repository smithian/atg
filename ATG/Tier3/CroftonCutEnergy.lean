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

/-!
## 5. Submodularity of `croftonWidth` & Purifying-Anchor Co-MMI
-/

private lemma measurableSet_sepWalls_local {X : Type*} [CroftonSpace X]
    (K : Finset X)
    (hmeas : ∀ x ∈ K, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false}) :
    MeasurableSet (separatingWalls K) := by
  have h1 : {w : CroftonSpace.Wall X | ∃ x ∈ K, CroftonSpace.side w x = false} =
      ⋃ x ∈ K, {w : CroftonSpace.Wall X | CroftonSpace.side w x = false} := by
    ext w; simp
  have h2 : {w : CroftonSpace.Wall X | ∃ y ∈ K, CroftonSpace.side w y = true} =
      ⋃ y ∈ K, ({w : CroftonSpace.Wall X | CroftonSpace.side w y = false})ᶜ := by
    ext w; simp [Bool.eq_true_eq_not_eq_false]
  change MeasurableSet ({w | ∃ x ∈ K, CroftonSpace.side w x = false} ∩
    {w | ∃ y ∈ K, CroftonSpace.side w y = true})
  rw [h1, h2]
  exact (Finset.measurableSet_biUnion K fun x hx => hmeas x hx).inter
    (Finset.measurableSet_biUnion K fun y hy => (hmeas y hy).compl)

/-- **Intersected Submodularity of `croftonWidth`:**
On any `CroftonSpace X`, whenever two finite subsets `I, J ⊆ X` share at least one point
`(I ∩ J).Nonempty`, `Δ(I ∪ J) + Δ(I ∩ J) ≤ Δ(I) + Δ(J)`. -/
theorem croftonWidth_submodular_of_nonempty_inter {X : Type*} [CroftonSpace X] [DecidableEq X]
    (I J : Finset X) (hij : (I ∩ J).Nonempty)
    (hmeas : ∀ x ∈ I ∪ J, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false}) :
    croftonWidth (I ∪ J) + croftonWidth (I ∩ J) ≤ croftonWidth I + croftonWidth J := by
  obtain ⟨z, hz⟩ := hij
  have hzI : z ∈ I := (Finset.mem_inter.mp hz).1
  have hzJ : z ∈ J := (Finset.mem_inter.mp hz).2
  let μ := CroftonSpace.mu (X := X)
  let SU := separatingWalls (I ∪ J)
  let SIJ := separatingWalls (I ∩ J)
  let SI := separatingWalls I
  let SJ := separatingWalls J
  have hmU : MeasurableSet SU := measurableSet_sepWalls_local _ hmeas
  have hmIJ : MeasurableSet SIJ := measurableSet_sepWalls_local _ fun x hx =>
    hmeas x (Finset.mem_union_left J (Finset.mem_inter.mp hx).1)
  have hmI : MeasurableSet SI := measurableSet_sepWalls_local _ fun x hx =>
    hmeas x (Finset.mem_union_left J hx)
  have hmJ : MeasurableSet SJ := measurableSet_sepWalls_local _ fun x hx =>
    hmeas x (Finset.mem_union_right I hx)
  have hpt : ∀ w,
      SU.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w + SIJ.indicator 1 w ≤
        SI.indicator 1 w + SJ.indicator 1 w := by
    intro w
    by_cases hwIJ : w ∈ SIJ
    · have hwI : w ∈ SI := by
        rcases hwIJ with ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
        exact ⟨⟨x, (Finset.mem_inter.mp hx).1, hxf⟩, ⟨y, (Finset.mem_inter.mp hy).1, hyt⟩⟩
      have hwJ : w ∈ SJ := by
        rcases hwIJ with ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
        exact ⟨⟨x, (Finset.mem_inter.mp hx).2, hxf⟩, ⟨y, (Finset.mem_inter.mp hy).2, hyt⟩⟩
      rw [Set.indicator_of_mem hwIJ, Set.indicator_of_mem hwI, Set.indicator_of_mem hwJ]
      by_cases hwU : w ∈ SU
      · rw [Set.indicator_of_mem hwU]
      · rw [Set.indicator_of_notMem hwU]; norm_num
    · rw [Set.indicator_of_notMem hwIJ, add_zero]
      by_cases hwU : w ∈ SU
      · rw [Set.indicator_of_mem hwU, Pi.one_apply]
        rcases hwU with ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
        have hor : w ∈ SI ∨ w ∈ SJ := by
          cases hzx : CroftonSpace.side w z
          · rcases Finset.mem_union.mp hy with hyI | hyJ
            · exact Or.inl ⟨⟨z, hzI, hzx⟩, ⟨y, hyI, hyt⟩⟩
            · exact Or.inr ⟨⟨z, hzJ, hzx⟩, ⟨y, hyJ, hyt⟩⟩
          · rcases Finset.mem_union.mp hx with hxI | hxJ
            · exact Or.inl ⟨⟨x, hxI, hxf⟩, ⟨z, hzI, hzx⟩⟩
            · exact Or.inr ⟨⟨x, hxJ, hxf⟩, ⟨z, hzJ, hzx⟩⟩
        rcases hor with hwI | hwJ
        · rw [Set.indicator_of_mem hwI, Pi.one_apply]
          exact le_add_of_le_of_nonneg le_rfl bot_le
        · rw [Set.indicator_of_mem hwJ, Pi.one_apply]
          exact le_add_of_nonneg_of_le bot_le le_rfl
      · rw [Set.indicator_of_notMem hwU]; exact bot_le
  have hint : ∫⁻ w, (SU.indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w + SIJ.indicator 1 w) ∂μ ≤
      ∫⁻ w, (SI.indicator 1 w + SJ.indicator 1 w) ∂μ := lintegral_mono hpt
  rw [lintegral_add_left (measurable_one.indicator hmU),
      lintegral_add_left (measurable_one.indicator hmI),
      lintegral_indicator_one hmU, lintegral_indicator_one hmIJ,
      lintegral_indicator_one hmI, lintegral_indicator_one hmJ] at hint
  have hfinU : μ SU ≠ ⊤ := (CroftonSpace.cut_finite (I ∪ J)).ne
  have hfinIJ : μ SIJ ≠ ⊤ := (CroftonSpace.cut_finite (I ∩ J)).ne
  have hfinI : μ SI ≠ ⊤ := (CroftonSpace.cut_finite I).ne
  have hfinJ : μ SJ ≠ ⊤ := (CroftonSpace.cut_finite J).ne
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinI, hfinJ⟩) hint
  change (μ SU + μ SIJ).toReal ≤ (μ SI + μ SJ).toReal at hreal
  rw [ENNReal.toReal_add hfinU hfinIJ, ENNReal.toReal_add hfinI hfinJ] at hreal
  unfold croftonWidth
  change (1 / 2 : ℝ) * (μ SU).toReal + (1 / 2 : ℝ) * (μ SIJ).toReal ≤
    (1 / 2 : ℝ) * (μ SI).toReal + (1 / 2 : ℝ) * (μ SJ).toReal
  linarith

/-- Purifying-anchor Crofton width `S_{x₀}(A) = Δ(insert x₀ A)`. -/
def croftonAnchorWidth {X : Type*} [CroftonSpace X] [DecidableEq X]
    (x₀ : X) (A : Finset X) : ℝ :=
  croftonWidth (insert x₀ A)

/-- **Unconditional Strong Subadditivity of Anchor Crofton Width:**
For all subsets `A, B ⊆ X` (even disjoint), `S_{x₀}(A ∪ B) + S_{x₀}(A ∩ B) ≤ S_{x₀}(A) + S_{x₀}(B)`. -/
theorem croftonAnchorWidth_submodular {X : Type*} [CroftonSpace X] [DecidableEq X]
    (x₀ : X) (A B : Finset X)
    (hmeas : ∀ x ∈ insert x₀ (A ∪ B),
      MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false}) :
    croftonAnchorWidth x₀ (A ∪ B) + croftonAnchorWidth x₀ (A ∩ B) ≤
      croftonAnchorWidth x₀ A + croftonAnchorWidth x₀ B := by
  have hU : insert x₀ (A ∪ B) = insert x₀ A ∪ insert x₀ B := by
    ext x; simp [or_left_comm, or_assoc]
  have hI : insert x₀ (A ∩ B) = insert x₀ A ∩ insert x₀ B := by
    ext x; simp [or_and_left]
  unfold croftonAnchorWidth
  rw [hU, hI]
  refine croftonWidth_submodular_of_nonempty_inter (insert x₀ A) (insert x₀ B)
    ⟨x₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩ ?_
  intro x hx
  rw [← hU] at hx
  exact hmeas x hx

/-- **Anchor Crofton Coverage / Co-MMI Inequality (`I₃ ≥ 0`):**
For all `A, B, C ⊆ X`,
`S_{x₀}(A ∪ B) + S_{x₀}(B ∪ C) + S_{x₀}(A ∪ C) ≤ S_{x₀}(A) + S_{x₀}(B) + S_{x₀}(C) + S_{x₀}(A ∪ B ∪ C)`. -/
theorem croftonAnchorWidth_co_mmi {X : Type*} [CroftonSpace X] [DecidableEq X]
    (x₀ : X) (A B C : Finset X)
    (hmeas : ∀ x ∈ insert x₀ (A ∪ B ∪ C),
      MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w x = false}) :
    croftonAnchorWidth x₀ (A ∪ B) + croftonAnchorWidth x₀ (B ∪ C) + croftonAnchorWidth x₀ (A ∪ C) ≤
      croftonAnchorWidth x₀ A + croftonAnchorWidth x₀ B + croftonAnchorWidth x₀ C +
        croftonAnchorWidth x₀ (A ∪ B ∪ C) := by
  let S : Finset X → Set (CroftonSpace.Wall X) := fun K => separatingWalls (insert x₀ K)
  have hmS : ∀ K ⊆ A ∪ B ∪ C, MeasurableSet (S K) := fun K hK =>
    measurableSet_sepWalls_local _ fun x hx => by
      rcases Finset.mem_insert.mp hx with hx0 | hxK
      · rw [hx0]; exact hmeas x₀ (Finset.mem_insert_self _ _)
      · exact hmeas x (Finset.mem_insert_of_mem (hK hxK))
  have hmem_iff : ∀ (K : Finset X) (w : CroftonSpace.Wall X),
      w ∈ S K ↔ ∃ x ∈ K, CroftonSpace.side w x ≠ CroftonSpace.side w x₀ := by
    intro K w
    constructor
    · rintro ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyt⟩⟩
      rcases Finset.mem_insert.mp hx with hx0 | hxK <;>
        rcases Finset.mem_insert.mp hy with hy0 | hyK
      · rw [hx0] at hxf; rw [hy0] at hyt; exact absurd (hxf.symm.trans hyt) (by decide)
      · rw [hx0] at hxf; exact ⟨y, hyK, by rw [hyt, hxf]; decide⟩
      · rw [hy0] at hyt; exact ⟨x, hxK, by rw [hxf, hyt]; decide⟩
      · by_cases hz : CroftonSpace.side w x₀ = false
        · exact ⟨y, hyK, by rw [hyt, hz]; decide⟩
        · exact ⟨x, hxK, by rw [hxf]; exact Ne.symm hz⟩
    · rintro ⟨x, hxK, hne⟩
      cases hx : CroftonSpace.side w x <;> cases h0 : CroftonSpace.side w x₀
      · rw [hx, h0] at hne; exact absurd rfl hne
      · exact ⟨⟨x, Finset.mem_insert_of_mem hxK, hx⟩, ⟨x₀, Finset.mem_insert_self _ _, h0⟩⟩
      · exact ⟨⟨x₀, Finset.mem_insert_self _ _, h0⟩, ⟨x, Finset.mem_insert_of_mem hxK, hx⟩⟩
      · rw [hx, h0] at hne; exact absurd rfl hne
  have hunion : ∀ (K L : Finset X) (w : CroftonSpace.Wall X), w ∈ S (K ∪ L) ↔ w ∈ S K ∨ w ∈ S L := by
    intro K L w
    simp only [hmem_iff, Finset.mem_union]
    constructor
    · rintro ⟨x, hxK | hxL, hne⟩
      · exact Or.inl ⟨x, hxK, hne⟩
      · exact Or.inr ⟨x, hxL, hne⟩
    · rintro (⟨x, hxK, hne⟩ | ⟨x, hxL, hne⟩)
      · exact ⟨x, Or.inl hxK, hne⟩
      · exact ⟨x, Or.inr hxL, hne⟩
  have hpt : ∀ w,
      (S (A ∪ B)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
        (S (B ∪ C)).indicator 1 w + (S (A ∪ C)).indicator 1 w ≤
      (S A).indicator 1 w + (S B).indicator 1 w + (S C).indicator 1 w +
        (S (A ∪ B ∪ C)).indicator 1 w := by
    intro w
    have hAB : (S (A ∪ B)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w =
        if (w ∈ S A ∨ w ∈ S B) then 1 else 0 := by
      by_cases h : w ∈ S A ∨ w ∈ S B
      · rw [Set.indicator_of_mem ((hunion A B w).mpr h), if_pos h]; rfl
      · rw [Set.indicator_of_notMem (fun hc => h ((hunion A B w).mp hc)), if_neg h]
    have hBC : (S (B ∪ C)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w =
        if (w ∈ S B ∨ w ∈ S C) then 1 else 0 := by
      by_cases h : w ∈ S B ∨ w ∈ S C
      · rw [Set.indicator_of_mem ((hunion B C w).mpr h), if_pos h]; rfl
      · rw [Set.indicator_of_notMem (fun hc => h ((hunion B C w).mp hc)), if_neg h]
    have hAC : (S (A ∪ C)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w =
        if (w ∈ S A ∨ w ∈ S C) then 1 else 0 := by
      by_cases h : w ∈ S A ∨ w ∈ S C
      · rw [Set.indicator_of_mem ((hunion A C w).mpr h), if_pos h]; rfl
      · rw [Set.indicator_of_notMem (fun hc => h ((hunion A C w).mp hc)), if_neg h]
    have hABC : (S (A ∪ B ∪ C)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w =
        if ((w ∈ S A ∨ w ∈ S B) ∨ w ∈ S C) then 1 else 0 := by
      by_cases h : (w ∈ S A ∨ w ∈ S B) ∨ w ∈ S C
      · have hw : w ∈ S (A ∪ B ∪ C) := (hunion (A ∪ B) C w).mpr (by
          rcases h with h1 | h2
          · exact Or.inl ((hunion A B w).mpr h1)
          · exact Or.inr h2)
        rw [Set.indicator_of_mem hw, if_pos h]; rfl
      · have hnw : w ∉ S (A ∪ B ∪ C) := fun hw => by
          rcases (hunion (A ∪ B) C w).mp hw with h1 | h2
          · exact h (Or.inl ((hunion A B w).mp h1))
          · exact h (Or.inr h2)
        rw [Set.indicator_of_notMem hnw, if_neg h]
    have hA : (S A).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w = if w ∈ S A then 1 else 0 := by
      by_cases h : w ∈ S A <;> simp [h]
    have hB : (S B).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w = if w ∈ S B then 1 else 0 := by
      by_cases h : w ∈ S B <;> simp [h]
    have hC : (S C).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w = if w ∈ S C then 1 else 0 := by
      by_cases h : w ∈ S C <;> simp [h]
    rw [hAB, hBC, hAC, hABC, hA, hB, hC]
    by_cases ha : w ∈ S A <;> by_cases hb : w ∈ S B <;> by_cases hc : w ∈ S C <;>
      simp [ha, hb, hc] <;> norm_num
  have hmAB := hmS (A ∪ B) (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left))
  have hmBC := hmS (B ∪ C) (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
    Finset.subset_union_right)
  have hmAC := hmS (A ∪ C) (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
    Finset.subset_union_right)
  have hmA := hmS A (Finset.subset_union_left.trans Finset.subset_union_left)
  have hmB := hmS B (Finset.subset_union_right.trans Finset.subset_union_left)
  have hmC := hmS C Finset.subset_union_right
  have hmABC := hmS (A ∪ B ∪ C) Finset.Subset.rfl
  have hint : ∫⁻ w, ((S (A ∪ B)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
        (S (B ∪ C)).indicator 1 w + (S (A ∪ C)).indicator 1 w) ∂CroftonSpace.mu ≤
      ∫⁻ w, ((S A).indicator 1 w + (S B).indicator 1 w + (S C).indicator 1 w +
        (S (A ∪ B ∪ C)).indicator 1 w) ∂CroftonSpace.mu := lintegral_mono hpt
  have hmAB_1 : Measurable ((S (A ∪ B)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞)) :=
    measurable_one.indicator hmAB
  have hmBC_1 : Measurable ((S (B ∪ C)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞)) :=
    measurable_one.indicator hmBC
  have hmA_1 : Measurable ((S A).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞)) :=
    measurable_one.indicator hmA
  have hmB_1 : Measurable ((S B).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞)) :=
    measurable_one.indicator hmB
  have hmC_1 : Measurable ((S C).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞)) :=
    measurable_one.indicator hmC
  have hmAB_BC : Measurable (fun w => (S (A ∪ B)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
      (S (B ∪ C)).indicator 1 w) := hmAB_1.add hmBC_1
  have hmA_B : Measurable (fun w => (S A).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
      (S B).indicator 1 w) := hmA_1.add hmB_1
  have hmA_B_C : Measurable (fun w => ((S A).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
      (S B).indicator 1 w) + (S C).indicator 1 w) := hmA_B.add hmC_1
  have hL_int : (∫⁻ w, ((S (A ∪ B)).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w +
        (S (B ∪ C)).indicator 1 w + (S (A ∪ C)).indicator 1 w) ∂CroftonSpace.mu) =
      CroftonSpace.mu (S (A ∪ B)) + CroftonSpace.mu (S (B ∪ C)) + CroftonSpace.mu (S (A ∪ C)) := by
    calc
      (∫⁻ w, (((S (A ∪ B)).indicator 1 w + (S (B ∪ C)).indicator 1 w) +
          (S (A ∪ C)).indicator 1 w) ∂CroftonSpace.mu)
          = (∫⁻ w, ((S (A ∪ B)).indicator 1 w + (S (B ∪ C)).indicator 1 w) ∂CroftonSpace.mu) +
              (∫⁻ w, (S (A ∪ C)).indicator 1 w ∂CroftonSpace.mu) :=
            lintegral_add_left hmAB_BC _
      _ = ((∫⁻ w, (S (A ∪ B)).indicator 1 w ∂CroftonSpace.mu) +
            (∫⁻ w, (S (B ∪ C)).indicator 1 w ∂CroftonSpace.mu)) +
              (∫⁻ w, (S (A ∪ C)).indicator 1 w ∂CroftonSpace.mu) := by
            rw [lintegral_add_left hmAB_1 _]
      _ = CroftonSpace.mu (S (A ∪ B)) + CroftonSpace.mu (S (B ∪ C)) + CroftonSpace.mu (S (A ∪ C)) := by
            rw [lintegral_indicator_one hmAB, lintegral_indicator_one hmBC, lintegral_indicator_one hmAC]
  have hR_int : (∫⁻ w, ((S A).indicator (1 : CroftonSpace.Wall X → ℝ≥0∞) w + (S B).indicator 1 w +
        (S C).indicator 1 w + (S (A ∪ B ∪ C)).indicator 1 w) ∂CroftonSpace.mu) =
      CroftonSpace.mu (S A) + CroftonSpace.mu (S B) + CroftonSpace.mu (S C) +
        CroftonSpace.mu (S (A ∪ B ∪ C)) := by
    calc
      (∫⁻ w, ((((S A).indicator 1 w + (S B).indicator 1 w) + (S C).indicator 1 w) +
          (S (A ∪ B ∪ C)).indicator 1 w) ∂CroftonSpace.mu)
          = (∫⁻ w, (((S A).indicator 1 w + (S B).indicator 1 w) + (S C).indicator 1 w) ∂CroftonSpace.mu) +
              (∫⁻ w, (S (A ∪ B ∪ C)).indicator 1 w ∂CroftonSpace.mu) :=
            lintegral_add_left hmA_B_C _
      _ = ((∫⁻ w, ((S A).indicator 1 w + (S B).indicator 1 w) ∂CroftonSpace.mu) +
            (∫⁻ w, (S C).indicator 1 w ∂CroftonSpace.mu)) +
              (∫⁻ w, (S (A ∪ B ∪ C)).indicator 1 w ∂CroftonSpace.mu) := by
            rw [lintegral_add_left hmA_B _]
      _ = (((∫⁻ w, (S A).indicator 1 w ∂CroftonSpace.mu) +
            (∫⁻ w, (S B).indicator 1 w ∂CroftonSpace.mu)) +
            (∫⁻ w, (S C).indicator 1 w ∂CroftonSpace.mu)) +
              (∫⁻ w, (S (A ∪ B ∪ C)).indicator 1 w ∂CroftonSpace.mu) := by
            rw [lintegral_add_left hmA_1 _]
      _ = CroftonSpace.mu (S A) + CroftonSpace.mu (S B) + CroftonSpace.mu (S C) +
            CroftonSpace.mu (S (A ∪ B ∪ C)) := by
            rw [lintegral_indicator_one hmA, lintegral_indicator_one hmB,
                lintegral_indicator_one hmC, lintegral_indicator_one hmABC]
  rw [hL_int, hR_int] at hint
  have hfin : ∀ K : Finset X, CroftonSpace.mu (S K) ≠ ⊤ := fun K =>
    (CroftonSpace.cut_finite (insert x₀ K)).ne
  have hfinR : CroftonSpace.mu (S A) + CroftonSpace.mu (S B) + CroftonSpace.mu (S C) +
      CroftonSpace.mu (S (A ∪ B ∪ C)) ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact hfin A
    · exact hfin B
    · exact hfin C
    · exact hfin (A ∪ B ∪ C)
  have hreal := ENNReal.toReal_mono hfinR hint
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin (A ∪ B), hfin (B ∪ C)⟩) (hfin (A ∪ C)),
      ENNReal.toReal_add (hfin (A ∪ B)) (hfin (B ∪ C)),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin A, hfin B⟩, hfin C⟩)
        (hfin (A ∪ B ∪ C)),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin A, hfin B⟩) (hfin C),
      ENNReal.toReal_add (hfin A) (hfin B)] at hreal
  unfold croftonAnchorWidth croftonWidth
  change (1 / 2 : ℝ) * (CroftonSpace.mu (S (A ∪ B))).toReal +
      (1 / 2 : ℝ) * (CroftonSpace.mu (S (B ∪ C))).toReal +
      (1 / 2 : ℝ) * (CroftonSpace.mu (S (A ∪ C))).toReal ≤
    (1 / 2 : ℝ) * (CroftonSpace.mu (S A)).toReal + (1 / 2 : ℝ) * (CroftonSpace.mu (S B)).toReal +
      (1 / 2 : ℝ) * (CroftonSpace.mu (S C)).toReal +
      (1 / 2 : ℝ) * (CroftonSpace.mu (S (A ∪ B ∪ C))).toReal
  linarith

/-!
## 6. Holographic Entropy Cone: MMI for `≤ 3`-Site Diagrams & `4`-GHZ Violation
-/

/-- Bipartite cut entropy `log₂ cutDim(diag, A)` of a `SharedIndexDiagram S` across `(A, Aᶜ)`. -/
def diagramCutEntropy {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) : ℝ :=
  Real.logb 2 (cutDim diag A : ℝ)

private lemma diagramCutEntropy_eq_sum {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) :
    diagramCutEntropy diag A =
      (diag.map fun e => if crossesCut e A = true then Real.logb 2 (e.dim : ℝ) else 0).sum := by
  unfold diagramCutEntropy
  induction diag with
  | nil => simp [cutDim]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    change Real.logb 2 (((if crossesCut e A = true then e.dim else 1) *
        cutDim es A : ℕ) : ℝ) = _
    have hdim_pos : (0 : ℝ) < (e.dim : ℝ) := Nat.cast_pos.mpr e.hdim
    have hcut_pos : (0 : ℝ) < (cutDim es A : ℝ) :=
      Nat.cast_pos.mpr (cutDim_pos es A)
    by_cases hcr : crossesCut e A = true
    · rw [hcr, if_pos rfl, if_pos rfl, Nat.cast_mul, Real.logb_mul hdim_pos.ne' hcut_pos.ne']
    · simp [hcr]

private lemma hyperEdge_crossesCut_mmi {S : Type} [DecidableEq S]
    (e : Hyperedge S) (he3 : e.sites.card ≤ 3)
    {A B C : Finset S} (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    (if crossesCut e A = true then (1 : ℝ) else 0) +
      (if crossesCut e B = true then (1 : ℝ) else 0) +
      (if crossesCut e C = true then (1 : ℝ) else 0) +
      (if crossesCut e (A ∪ B ∪ C) = true then (1 : ℝ) else 0) ≤
    (if crossesCut e (A ∪ B) = true then (1 : ℝ) else 0) +
      (if crossesCut e (B ∪ C) = true then (1 : ℝ) else 0) +
      (if crossesCut e (A ∪ C) = true then (1 : ℝ) else 0) := by
  let a : Bool := decide (∃ x ∈ e.sites, x ∈ A)
  let b : Bool := decide (∃ x ∈ e.sites, x ∈ B)
  let c : Bool := decide (∃ x ∈ e.sites, x ∈ C)
  let r : Bool := decide (∃ x ∈ e.sites, x ∉ A ∪ B ∪ C)
  have hnot_abcr : ¬ (a = true ∧ b = true ∧ c = true ∧ r = true) := by
    rintro ⟨ha, hb, hc, hr⟩
    rw [decide_eq_true_iff] at ha hb hc hr
    rcases ha with ⟨xa, hxa_e, hxa⟩
    rcases hb with ⟨xb, hxb_e, hxb⟩
    rcases hc with ⟨xc, hxc_e, hxc⟩
    rcases hr with ⟨xr, hxr_e, hxr⟩
    have hab : xa ≠ xb := fun h => Finset.disjoint_left.mp hAB hxa (h ▸ hxb)
    have hac : xa ≠ xc := fun h => Finset.disjoint_left.mp hAC hxa (h ▸ hxc)
    have har : xa ≠ xr := fun h => hxr (h ▸ Finset.mem_union_left C (Finset.mem_union_left B hxa))
    have hbc : xb ≠ xc := fun h => Finset.disjoint_left.mp hBC hxb (h ▸ hxc)
    have hbr : xb ≠ xr := fun h => hxr (h ▸ Finset.mem_union_left C (Finset.mem_union_right A hxb))
    have hcr : xc ≠ xr := fun h => hxr (h ▸ Finset.mem_union_right (A ∪ B) hxc)
    let Q : Finset S := {xa, xb, xc, xr}
    have hQsub : Q ⊆ e.sites := by
      intro x hx
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hQcard : Q.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [*]
    have hle := Finset.card_le_card hQsub
    omega
  have h_mem_union : ∀ (X Y : Finset S),
      (∃ x ∈ e.sites, x ∈ X ∪ Y) ↔ (∃ x ∈ e.sites, x ∈ X) ∨ (∃ x ∈ e.sites, x ∈ Y) := by
    intro X Y
    constructor
    · rintro ⟨x, hx, hxy⟩
      rcases Finset.mem_union.mp hxy with hX | hY
      · exact Or.inl ⟨x, hx, hX⟩
      · exact Or.inr ⟨x, hx, hY⟩
    · rintro (⟨x, hx, hX⟩ | ⟨x, hx, hY⟩)
      · exact ⟨x, hx, Finset.mem_union_left Y hX⟩
      · exact ⟨x, hx, Finset.mem_union_right X hY⟩
  have hA : crossesCut e A = true ↔ (a = true ∧ (b = true ∨ c = true ∨ r = true)) := by
    simp only [crossesCut, Bool.and_eq_true, decide_eq_true_iff, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_sdiff, a, b, c, r]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, hy, hyA⟩
      by_cases hyB : y ∈ B
      · exact Or.inl ⟨y, hy, hyB⟩
      · by_cases hyC : y ∈ C
        · exact Or.inr (Or.inl ⟨y, hy, hyC⟩)
        · exact Or.inr (Or.inr ⟨y, hy, by simp [hyA, hyB, hyC]⟩)
    · rintro (⟨y, hy, hyB⟩ | ⟨y, hy, hyC⟩ | ⟨y, hy, hyR⟩)
      · exact ⟨y, hy, Finset.disjoint_right.mp hAB hyB⟩
      · exact ⟨y, hy, Finset.disjoint_right.mp hAC hyC⟩
      · exact ⟨y, hy, fun hyA => hyR (Finset.mem_union_left C (Finset.mem_union_left B hyA))⟩
  have hB : crossesCut e B = true ↔ (b = true ∧ (a = true ∨ c = true ∨ r = true)) := by
    simp only [crossesCut, Bool.and_eq_true, decide_eq_true_iff, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_sdiff, a, b, c, r]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, hy, hyB⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨y, hy, hyA⟩
      · by_cases hyC : y ∈ C
        · exact Or.inr (Or.inl ⟨y, hy, hyC⟩)
        · exact Or.inr (Or.inr ⟨y, hy, by simp [hyA, hyB, hyC]⟩)
    · rintro (⟨y, hy, hyA⟩ | ⟨y, hy, hyC⟩ | ⟨y, hy, hyR⟩)
      · exact ⟨y, hy, Finset.disjoint_left.mp hAB hyA⟩
      · exact ⟨y, hy, Finset.disjoint_right.mp hBC hyC⟩
      · exact ⟨y, hy, fun hyB => hyR (Finset.mem_union_left C (Finset.mem_union_right A hyB))⟩
  have hC : crossesCut e C = true ↔ (c = true ∧ (a = true ∨ b = true ∨ r = true)) := by
    simp only [crossesCut, Bool.and_eq_true, decide_eq_true_iff, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_sdiff, a, b, c, r]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, hy, hyC⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨y, hy, hyA⟩
      · by_cases hyB : y ∈ B
        · exact Or.inr (Or.inl ⟨y, hy, hyB⟩)
        · exact Or.inr (Or.inr ⟨y, hy, by simp [hyA, hyB, hyC]⟩)
    · rintro (⟨y, hy, hyA⟩ | ⟨y, hy, hyB⟩ | ⟨y, hy, hyR⟩)
      · exact ⟨y, hy, Finset.disjoint_left.mp hAC hyA⟩
      · exact ⟨y, hy, Finset.disjoint_left.mp hBC hyB⟩
      · exact ⟨y, hy, fun hyC => hyR (Finset.mem_union_right (A ∪ B) hyC)⟩
  have hABc : crossesCut e (A ∪ B) = true ↔ ((a = true ∨ b = true) ∧ (c = true ∨ r = true)) := by
    simp only [crossesCut, Bool.and_eq_true, decide_eq_true_iff, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_sdiff, a, b, c, r]
    refine and_congr (h_mem_union A B) ?_
    constructor
    · rintro ⟨y, hy, hyAB⟩
      by_cases hyC : y ∈ C
      · exact Or.inl ⟨y, hy, hyC⟩
      · exact Or.inr ⟨y, hy, fun hu => by rcases Finset.mem_union.mp hu with h1 | h2 <;> contradiction⟩
    · rintro (⟨y, hy, hyC⟩ | ⟨y, hy, hyR⟩)
      · exact ⟨y, hy, fun hu => by
          rcases Finset.mem_union.mp hu with hA' | hB'
          · exact Finset.disjoint_left.mp hAC hA' hyC
          · exact Finset.disjoint_left.mp hBC hB' hyC⟩
      · exact ⟨y, hy, fun hu => hyR (Finset.mem_union_left C hu)⟩
  have hBCc : crossesCut e (B ∪ C) = true ↔ ((b = true ∨ c = true) ∧ (a = true ∨ r = true)) := by
    simp only [crossesCut, Bool.and_eq_true, decide_eq_true_iff, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_sdiff, a, b, c, r]
    refine and_congr (h_mem_union B C) ?_
    constructor
    · rintro ⟨y, hy, hyBC⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨y, hy, hyA⟩
      · exact Or.inr ⟨y, hy, fun hu => by
          rcases Finset.mem_union.mp hu with h1 | h2
          · rcases Finset.mem_union.mp h1 with hA' | hB'
            · exact hyA hA'
            · exact hyBC (Finset.mem_union_left C hB')
          · exact hyBC (Finset.mem_union_right B h2)⟩
    · rintro (⟨y, hy, hyA⟩ | ⟨y, hy, hyR⟩)
      · exact ⟨y, hy, fun hu => by
          rcases Finset.mem_union.mp hu with hB' | hC'
          · exact Finset.disjoint_left.mp hAB hyA hB'
          · exact Finset.disjoint_left.mp hAC hyA hC'⟩
      · exact ⟨y, hy, fun hu => hyR (by
          rcases Finset.mem_union.mp hu with hB' | hC'
          · exact Finset.mem_union_left C (Finset.mem_union_right A hB')
          · exact Finset.mem_union_right (A ∪ B) hC')⟩
  have hACc : crossesCut e (A ∪ C) = true ↔ ((a = true ∨ c = true) ∧ (b = true ∨ r = true)) := by
    simp only [crossesCut, Bool.and_eq_true, decide_eq_true_iff, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_sdiff, a, b, c, r]
    refine and_congr (h_mem_union A C) ?_
    constructor
    · rintro ⟨y, hy, hyAC⟩
      by_cases hyB : y ∈ B
      · exact Or.inl ⟨y, hy, hyB⟩
      · exact Or.inr ⟨y, hy, fun hu => by
          rcases Finset.mem_union.mp hu with h1 | h2
          · rcases Finset.mem_union.mp h1 with hA' | hB'
            · exact hyAC (Finset.mem_union_left C hA')
            · exact hyB hB'
          · exact hyAC (Finset.mem_union_right A h2)⟩
    · rintro (⟨y, hy, hyB⟩ | ⟨y, hy, hyR⟩)
      · exact ⟨y, hy, fun hu => by
          rcases Finset.mem_union.mp hu with hA' | hC'
          · exact Finset.disjoint_right.mp hAB hyB hA'
          · exact Finset.disjoint_left.mp hBC hyB hC'⟩
      · exact ⟨y, hy, fun hu => hyR (by
          rcases Finset.mem_union.mp hu with hA' | hC'
          · exact Finset.mem_union_left C (Finset.mem_union_left B hA')
          · exact Finset.mem_union_right (A ∪ B) hC')⟩
  have hABCc : crossesCut e (A ∪ B ∪ C) = true ↔ ((a = true ∨ b = true ∨ c = true) ∧ r = true) := by
    simp only [crossesCut, Bool.and_eq_true, decide_eq_true_iff, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_sdiff, a, b, c, r]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨x, hx, hxU⟩
      rcases Finset.mem_union.mp hxU with h1 | hC'
      · rcases Finset.mem_union.mp h1 with hA' | hB'
        · exact Or.inl ⟨x, hx, hA'⟩
        · exact Or.inr (Or.inl ⟨x, hx, hB'⟩)
      · exact Or.inr (Or.inr ⟨x, hx, hC'⟩)
    · rintro (⟨x, hx, hA'⟩ | ⟨x, hx, hB'⟩ | ⟨x, hx, hC'⟩)
      · exact ⟨x, hx, Finset.mem_union_left C (Finset.mem_union_left B hA')⟩
      · exact ⟨x, hx, Finset.mem_union_left C (Finset.mem_union_right A hB')⟩
      · exact ⟨x, hx, Finset.mem_union_right (A ∪ B) hC'⟩
  simp only [hA, hB, hC, hABc, hBCc, hACc, hABCc]
  cases ha : a <;> cases hb : b <;> cases hc : c <;> cases hr : r <;>
    simp [ha, hb, hc, hr]
  exact absurd ⟨ha, hb, hc, hr⟩ hnot_abcr

/-- **Holographic Entropy Cone — Monogamy of Mutual Information (`I₃ ≤ 0`) for `≤ 3`-Site Diagrams:**
Every hypergraph `SharedIndexDiagram S` whose hyperedges have `≤ 3` terminals satisfies
Ryu–Takayanagi Monogamy of Mutual Information across any pairwise disjoint regions `A, B, C ⊆ S`. -/
theorem wireDiagram_cutDim_mmi {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C : Finset S} (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    diagramCutEntropy diag A + diagramCutEntropy diag B + diagramCutEntropy diag C +
        diagramCutEntropy diag (A ∪ B ∪ C) ≤
      diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (A ∪ C) := by
  simp only [diagramCutEntropy_eq_sum]
  induction diag with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hhead_le : (if crossesCut e A = true then Real.logb 2 (e.dim : ℝ) else 0) +
          (if crossesCut e B = true then Real.logb 2 (e.dim : ℝ) else 0) +
          (if crossesCut e C = true then Real.logb 2 (e.dim : ℝ) else 0) +
          (if crossesCut e (A ∪ B ∪ C) = true then Real.logb 2 (e.dim : ℝ) else 0) ≤
        (if crossesCut e (A ∪ B) = true then Real.logb 2 (e.dim : ℝ) else 0) +
          (if crossesCut e (B ∪ C) = true then Real.logb 2 (e.dim : ℝ) else 0) +
          (if crossesCut e (A ∪ C) = true then Real.logb 2 (e.dim : ℝ) else 0) := by
      have hlog_nn : 0 ≤ Real.logb 2 (e.dim : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt e.hdim)
      have hm := mul_le_mul_of_nonneg_right
        (hyperEdge_crossesCut_mmi e (hle3 e (by simp)) hAB hBC hAC) hlog_nn
      simp only [add_mul, ite_mul, one_mul, zero_mul] at hm
      exact hm
    have htail_le := ih fun e' he' => hle3 e' (by simp [he'])
    linarith

/-- **4-GHZ State Strictly Violates Holographic MMI (`I₃ = log₂ d > 0`):**
A single 4-way shared index `D_{0,1,2,3}(d)` (`d ≥ 2`) cannot be realized by any network of
`≤ 3`-site hyperedges because it strictly violates MMI (`3 log₂ d < 4 log₂ d`). -/
theorem ghz4_violates_mmi (d : ℕ) (hd : 2 ≤ d) :
    let diag : SharedIndexDiagram (Fin 4) := [⟨Finset.univ, Finset.univ_nonempty, d, by omega⟩]
    let A : Finset (Fin 4) := {0}
    let B : Finset (Fin 4) := {1}
    let C : Finset (Fin 4) := {2}
    diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (A ∪ C) <
      diagramCutEntropy diag A + diagramCutEntropy diag B + diagramCutEntropy diag C +
        diagramCutEntropy diag (A ∪ B ∪ C) := by
  intro diag A B C
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  have hcut : ∀ X : Finset (Fin 4), ((∃ x : Fin 4, x ∈ X) ∧ (∃ y : Fin 4, y ∉ X)) →
      diagramCutEntropy diag X = Real.logb 2 (d : ℝ) := fun X hX => by
    rw [diagramCutEntropy_eq_sum]
    have hcr : crossesCut ⟨Finset.univ, Finset.univ_nonempty, d, by omega⟩ X = true := by
      simp [crossesCut, hX.1, hX.2]
    simp [diag, hcr]
  rw [hcut (A ∪ B) (by decide), hcut (B ∪ C) (by decide), hcut (A ∪ C) (by decide),
      hcut A (by decide), hcut B (by decide), hcut C (by decide),
      hcut (A ∪ B ∪ C) (by decide)]
  linarith

/-!
## 7. Algebraic Tensor Laws (`tprod` & `dsum`) for `croftonCutEnergy`
-/

private lemma flattenCut_rank_pos_of_ne_zero {S : Type*} [Fintype S] [DecidableEq S]
    {n : BondProfile S} (T : PlacedTensor ℂ S n) (hT : T ≠ 0) (A : Finset S) :
    0 < (PlacedTensor.flattenCut T A).rank := by
  have hex : ∃ idx : (x : S) → Fin (n x), T idx ≠ 0 := by
    by_contra hnone
    apply hT
    ext idx
    by_contra hnz
    exact hnone ⟨idx, hnz⟩
  obtain ⟨idx, hidx⟩ := hex
  let r₀ : (x : {x : S // x ∈ A}) → Fin (n x.1) := fun x => idx x.1
  let c₀ : (x : {x : S // x ∉ A}) → Fin (n x.1) := fun x => idx x.1
  have hM_nz : PlacedTensor.flattenCut T A r₀ c₀ ≠ 0 := by
    convert hidx using 1
    dsimp [PlacedTensor.flattenCut, r₀, c₀]
    congr 1
    ext x
    split_ifs <;> rfl
  let L_row : Matrix (Fin 1) ((x : {x : S // x ∈ A}) → Fin (n x.1)) ℂ := fun _ r => if r = r₀ then 1 else 0
  let R_col : Matrix ((x : {x : S // x ∉ A}) → Fin (n x.1)) (Fin 1) ℂ := fun c _ =>
    if c = c₀ then (PlacedTensor.flattenCut T A r₀ c₀)⁻¹ else 0
  have hid : L_row * PlacedTensor.flattenCut T A * R_col = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    change ∑ c, (L_row * PlacedTensor.flattenCut T A) 0 c * R_col c 0 = 1
    have hL : ∀ c, (L_row * PlacedTensor.flattenCut T A) 0 c = PlacedTensor.flattenCut T A r₀ c := fun c => by
      rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
      · simp [L_row]
      · intro r _ hr; simp [L_row, hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hL]
    rw [Finset.sum_eq_single c₀]
    · simp [R_col, mul_inv_cancel₀ hM_nz]
    · intro c _ hc; simp [R_col, hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  calc
    0 < (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := by simp [Matrix.rank_one]
    _ = (L_row * PlacedTensor.flattenCut T A * R_col).rank := by rw [hid]
    _ ≤ (L_row * PlacedTensor.flattenCut T A).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (PlacedTensor.flattenCut T A).rank := Matrix.rank_mul_le_right _ _

/-- **Exact Bipartite Cut-Rank Multiplicativity under `PlacedTensor.tprod`:**
For any placed tensors `T₁, T₂` and any cut `A ⊆ S`,
`rank(flattenCut (T₁ ⊗ₚ T₂) A) = rank(flattenCut T₁ A) · rank(flattenCut T₂ A)`. -/
theorem flattenCut_tprod_rank {S : Type*} [Fintype S] [DecidableEq S]
    {n₁ n₂ : BondProfile S}
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂) (A : Finset S) :
    (PlacedTensor.flattenCut (PlacedTensor.tprod T₁ T₂) A).rank =
      (PlacedTensor.flattenCut T₁ A).rank * (PlacedTensor.flattenCut T₂ A).rank := by
  let R := (x : {x : S // x ∈ A}) → Fin (n₁ x.1 * n₂ x.1)
  let R₁ := (x : {x : S // x ∈ A}) → Fin (n₁ x.1)
  let R₂ := (x : {x : S // x ∈ A}) → Fin (n₂ x.1)
  let C := (x : {x : S // x ∉ A}) → Fin (n₁ x.1 * n₂ x.1)
  let C₁ := (x : {x : S // x ∉ A}) → Fin (n₁ x.1)
  let C₂ := (x : {x : S // x ∉ A}) → Fin (n₂ x.1)
  let eR : R ≃ R₁ × R₂ :=
    { toFun := fun r => (fun x => (finProdFinEquiv.symm (r x)).1, fun x => (finProdFinEquiv.symm (r x)).2)
      invFun := fun p x => finProdFinEquiv (p.1 x, p.2 x)
      left_inv := fun r => by ext x; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply (r x))
      right_inv := fun p => by
        rcases p with ⟨r₁, r₂⟩
        ext x <;> simp }
  let eC : C ≃ C₁ × C₂ :=
    { toFun := fun c => (fun x => (finProdFinEquiv.symm (c x)).1, fun x => (finProdFinEquiv.symm (c x)).2)
      invFun := fun p x => finProdFinEquiv (p.1 x, p.2 x)
      left_inv := fun c => by ext x; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply (c x))
      right_inv := fun p => by
        rcases p with ⟨c₁, c₂⟩
        ext x <;> simp }
  have hre : Matrix.reindex eR eC (PlacedTensor.flattenCut (PlacedTensor.tprod T₁ T₂) A) =
      Matrix.kroneckerMap (· * ·) (PlacedTensor.flattenCut T₁ A) (PlacedTensor.flattenCut T₂ A) := by
    ext r c
    rcases r with ⟨r₁, r₂⟩
    rcases c with ⟨c₁, c₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      PlacedTensor.flattenCut, PlacedTensor.tprod]
    have h1 : (fun x : S => (finProdFinEquiv.symm
        (if h : x ∈ A then eR.symm (r₁, r₂) ⟨x, h⟩ else eC.symm (c₁, c₂) ⟨x, h⟩)).1) =
        fun x : S => if h : x ∈ A then r₁ ⟨x, h⟩ else c₁ ⟨x, h⟩ := by
      ext x
      by_cases hx : x ∈ A
      · simp [hx, eR]
      · simp [hx, eC]
    have h2 : (fun x : S => (finProdFinEquiv.symm
        (if h : x ∈ A then eR.symm (r₁, r₂) ⟨x, h⟩ else eC.symm (c₁, c₂) ⟨x, h⟩)).2) =
        fun x : S => if h : x ∈ A then r₂ ⟨x, h⟩ else c₂ ⟨x, h⟩ := by
      ext x
      by_cases hx : x ∈ A
      · simp [hx, eR]
      · simp [hx, eC]
    rw [h1, h2]
  rw [← Matrix.rank_reindex eR eC (PlacedTensor.flattenCut (PlacedTensor.tprod T₁ T₂) A),
      hre, rank_kron_mul]

/-- **Exact Additivity of `croftonCutEnergy` under `PlacedTensor.tprod` (for nonzero tensors):**
`E_cut(emb, T₁ ⊗ₚ T₂) = E_cut(emb, T₁) + E_cut(emb, T₂)`. -/
theorem croftonCutEnergy_tprod {X : Type*} [CroftonSpace X]
    {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ X) {n₁ n₂ : BondProfile S}
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂)
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    croftonCutEnergy emb (PlacedTensor.tprod T₁ T₂) =
      croftonCutEnergy emb T₁ + croftonCutEnergy emb T₂ := by
  unfold croftonCutEnergy
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [flattenCut_tprod_rank]
  have hr₁ : (0 : ℝ) < ((PlacedTensor.flattenCut T₁ A).rank : ℝ) :=
    Nat.cast_pos.mpr (flattenCut_rank_pos_of_ne_zero T₁ hT₁ A)
  have hr₂ : (0 : ℝ) < ((PlacedTensor.flattenCut T₂ A).rank : ℝ) :=
    Nat.cast_pos.mpr (flattenCut_rank_pos_of_ne_zero T₂ hT₂ A)
  rw [Nat.cast_mul, Real.logb_mul hr₁.ne' hr₂.ne']
  ring

/-- **Exact Bipartite Cut-Rank Additivity under `PlacedTensor.dsum`:**
For any placed tensors `T₁, T₂` and any nontrivial cut `A ∈ nontrivialCuts S`,
`rank(flattenCut (T₁ ⊕ₚ T₂) A) = rank(flattenCut T₁ A) + rank(flattenCut T₂ A)`. -/
theorem flattenCut_dsum_rank {S : Type*} [Fintype S] [DecidableEq S]
    {n₁ n₂ : BondProfile S}
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂)
    {A : Finset S} (hA : A ∈ nontrivialCuts S) :
    (PlacedTensor.flattenCut (PlacedTensor.dsum T₁ T₂) A).rank =
      (PlacedTensor.flattenCut T₁ A).rank + (PlacedTensor.flattenCut T₂ A).rank := by
  have hAne : A.Nonempty := (Finset.mem_filter.mp hA).2.1
  have hAcne : ∃ y : S, y ∉ A := by
    by_contra hall
    push_neg at hall
    exact (Finset.mem_filter.mp hA).2.2 (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨xA, hxA⟩ := hAne
  obtain ⟨yC, hyC⟩ := hAcne
  let R := (x : {x : S // x ∈ A}) → Fin (n₁ x.1 + n₂ x.1)
  let R₁ := (x : {x : S // x ∈ A}) → Fin (n₁ x.1)
  let R₂ := (x : {x : S // x ∈ A}) → Fin (n₂ x.1)
  let C := (x : {x : S // x ∉ A}) → Fin (n₁ x.1 + n₂ x.1)
  let C₁ := (x : {x : S // x ∉ A}) → Fin (n₁ x.1)
  let C₂ := (x : {x : S // x ∉ A}) → Fin (n₂ x.1)
  let embR₁ : R₁ → R := fun r x => ⟨(r x).val, Nat.lt_add_right _ (r x).isLt⟩
  let embR₂ : R₂ → R := fun r x => ⟨n₁ x.1 + (r x).val, Nat.add_lt_add_left (r x).isLt _⟩
  let embR : R₁ ⊕ R₂ → R := Sum.elim embR₁ embR₂
  let embC₁ : C₁ → C := fun c x => ⟨(c x).val, Nat.lt_add_right _ (c x).isLt⟩
  let embC₂ : C₂ → C := fun c x => ⟨n₁ x.1 + (c x).val, Nat.add_lt_add_left (c x).isLt _⟩
  let embC : C₁ ⊕ C₂ → C := Sum.elim embC₁ embC₂
  have hembR_inj : Function.Injective embR := by
    intro u v huv
    rcases u with r₁ | r₂ <;> rcases v with r₁' | r₂'
    · congr 1; ext x
      have hval := congrArg Fin.val (congrFun huv x)
      exact hval
    · exfalso
      have h0 := congrArg Fin.val (congrFun huv ⟨xA, hxA⟩)
      dsimp [embR, embR₁, embR₂] at h0
      have hlt := (r₁ ⟨xA, hxA⟩).isLt
      omega
    · exfalso
      have h0 := congrArg Fin.val (congrFun huv ⟨xA, hxA⟩)
      dsimp [embR, embR₁, embR₂] at h0
      have hlt := (r₁' ⟨xA, hxA⟩).isLt
      omega
    · congr 1; ext x
      have h0 := congrArg Fin.val (congrFun huv x)
      dsimp [embR, embR₂] at h0
      omega
  have hembC_inj : Function.Injective embC := by
    intro u v huv
    rcases u with c₁ | c₂ <;> rcases v with c₁' | c₂'
    · congr 1; ext x
      have hval := congrArg Fin.val (congrFun huv x)
      exact hval
    · exfalso
      have h0 := congrArg Fin.val (congrFun huv ⟨yC, hyC⟩)
      dsimp [embC, embC₁, embC₂] at h0
      have hlt := (c₁ ⟨yC, hyC⟩).isLt
      omega
    · exfalso
      have h0 := congrArg Fin.val (congrFun huv ⟨yC, hyC⟩)
      dsimp [embC, embC₁, embC₂] at h0
      have hlt := (c₁' ⟨yC, hyC⟩).isLt
      omega
    · congr 1; ext x
      have h0 := congrArg Fin.val (congrFun huv x)
      dsimp [embC, embC₂] at h0
      omega
  let M₁ := PlacedTensor.flattenCut T₁ A
  let M₂ := PlacedTensor.flattenCut T₂ A
  let M := PlacedTensor.flattenCut (PlacedTensor.dsum T₁ T₂) A
  let B := Matrix.fromBlocks M₁ 0 0 M₂
  let L_in : Matrix R (R₁ ⊕ R₂) ℂ := fun r u => if r = embR u then 1 else 0
  let L_out : Matrix (R₁ ⊕ R₂) R ℂ := fun u r => if r = embR u then 1 else 0
  let R_in : Matrix (C₁ ⊕ C₂) C ℂ := fun v c => if c = embC v then 1 else 0
  let R_out : Matrix C (C₁ ⊕ C₂) ℂ := fun c v => if c = embC v then 1 else 0
  have hB_entry : ∀ u v, M (embR u) (embC v) = B u v := by
    intro u v
    rcases u with r₁ | r₂ <;> rcases v with c₁ | c₂
    · simp only [M, B, Matrix.fromBlocks_apply₁₁, PlacedTensor.flattenCut, PlacedTensor.dsum]
      split_ifs with h1_if h2_if
      · congr 1
        ext x
        split_ifs <;> rfl
      · exfalso; apply h1_if; intro x
        by_cases hx : x ∈ A
        · simp [hx, embR, embR₁, (r₁ ⟨x, hx⟩).isLt]
        · simp [hx, embC, embC₁, (c₁ ⟨x, hx⟩).isLt]
      · exfalso; apply h1_if; intro x
        by_cases hx : x ∈ A
        · simp [hx, embR, embR₁, (r₁ ⟨x, hx⟩).isLt]
        · simp [hx, embC, embC₁, (c₁ ⟨x, hx⟩).isLt]
    · simp only [M, B, Matrix.fromBlocks_apply₁₂, PlacedTensor.flattenCut, PlacedTensor.dsum]
      split_ifs with h1 h2
      · exfalso; have hy := h1 yC; simp [hyC, embC, embC₂] at hy
      · exfalso; have hx := h2 xA
        simp only [hxA, ↓reduceDIte, embR, Sum.elim_inl, embR₁] at hx
        exact absurd (r₁ ⟨xA, hxA⟩).isLt (by omega)
      · rfl
    · simp only [M, B, Matrix.fromBlocks_apply₂₁, PlacedTensor.flattenCut, PlacedTensor.dsum]
      split_ifs with h1 h2
      · exfalso; have hx := h1 xA; simp [hxA, embR, embR₂] at hx
      · exfalso; have hy := h2 yC
        simp only [hyC, ↓reduceDIte, embC, Sum.elim_inl, embC₁] at hy
        exact absurd (c₁ ⟨yC, hyC⟩).isLt (by omega)
      · rfl
    · simp only [M, B, Matrix.fromBlocks_apply₂₂, PlacedTensor.flattenCut, PlacedTensor.dsum]
      split_ifs with h1 h2
      · exfalso; have hx := h1 xA; simp [hxA, embR, embR₂] at hx
      · congr 1
        ext x
        by_cases hx : x ∈ A <;> simp [hx, embR, embR₂, embC, embC₂]
      · exfalso; apply h2; intro x
        by_cases hx : x ∈ A <;> simp [hx, embR, embR₂, embC, embC₂]
  have hLMR : L_out * M * R_out = B := by
    ext u v
    rw [Matrix.mul_apply]
    have hL : ∀ w, (L_out * M) u w = M (embR u) w := fun w => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (embR u)]
      · simp [L_out]
      · intro r _ hr
        simp [L_out, hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hL]
    rw [Finset.sum_eq_single (embC v)]
    · simp [R_out, hB_entry]
    · intro c _ hc
      simp [R_out, hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hM_fac : M = L_in * B * R_in := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hr : ∃ u, r = embR u
    · obtain ⟨u₀, rfl⟩ := hr
      have hLB_val : ∀ v, (L_in * B) (embR u₀) v = B u₀ v := fun v => by
        rw [Matrix.mul_apply, Finset.sum_eq_single u₀]
        · simp [L_in]
        · intro u _ hu
          have hne : embR u₀ ≠ embR u := fun h => hu (hembR_inj h).symm
          simp [L_in, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hLB_val]
      by_cases hc : ∃ v, c = embC v
      · obtain ⟨v₀, rfl⟩ := hc
        rw [Finset.sum_eq_single v₀]
        · simp [R_in, hB_entry]
        · intro v _ hv
          have hne : embC v₀ ≠ embC v := fun h => hv (hembC_inj h).symm
          simp [R_in, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hR0 : ∑ v, B u₀ v * R_in v c = 0 := Finset.sum_eq_zero fun v _ => by
          have hne : c ≠ embC v := fun h => hc ⟨v, h⟩
          simp [R_in, hne]
        rw [hR0]
        simp only [M, PlacedTensor.flattenCut, PlacedTensor.dsum]
        split_ifs with h1 h2
        · exfalso; apply hc
          refine ⟨Sum.inl fun x => ⟨(c x).val, by simpa [x.2] using h1 x.1⟩, ?_⟩
          ext x; rfl
        · exfalso; apply hc
          refine ⟨Sum.inr fun x => ⟨(c x).val - n₁ x.1, Nat.sub_lt_left_of_lt_add (by simpa [x.2] using h2 x.1) (c x).isLt⟩, ?_⟩
          ext x
          exact (Nat.add_sub_of_le (by simpa [x.2] using h2 x.1)).symm
        · rfl
    · have hL0 : ∀ v, (L_in * B) r v = 0 := fun v => by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun u _ => by
          have hne : r ≠ embR u := fun h => hr ⟨u, h⟩
          simp [L_in, hne]
      simp_rw [hL0, zero_mul, Finset.sum_const_zero]
      simp only [M, PlacedTensor.flattenCut, PlacedTensor.dsum]
      split_ifs with h1 h2
      · exfalso; apply hr
        refine ⟨Sum.inl fun x => ⟨(r x).val, by simpa [x.2] using h1 x.1⟩, ?_⟩
        ext x; rfl
      · exfalso; apply hr
        refine ⟨Sum.inr fun x => ⟨(r x).val - n₁ x.1, Nat.sub_lt_left_of_lt_add (by simpa [x.2] using h2 x.1) (r x).isLt⟩, ?_⟩
        ext x
        exact (Nat.add_sub_of_le (by simpa [x.2] using h2 x.1)).symm
      · rfl
  have hle : M.rank ≤ B.rank := by
    rw [hM_fac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hge : B.rank ≤ M.rank := by
    rw [← hLMR]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have heq : M.rank = B.rank := le_antisymm hle hge
  rw [heq]
  exact rank_fromBlocks_diag M₁ M₂

lemma croftonWidth_univ_eq_sum_cutWalls {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false}) :
    croftonWidth (Finset.univ.map emb) =
      (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S, (CroftonSpace.mu (cutWalls emb A)).toReal := by
  by_cases hne : Nonempty S
  · let e_univ : Hyperedge S := ⟨Finset.univ, Finset.univ_nonempty, 1, Nat.one_pos⟩
    have hw := croftonWidth_eq_sum_cutWalls emb hmeas e_univ
    have hfilt : (nontrivialCuts S).filter (fun A => crossesCut e_univ A = true) = nontrivialCuts S := by
      ext A
      simp only [Finset.mem_filter, and_iff_left_iff_imp, nontrivialCuts, crossesCut, e_univ,
        decide_eq_true_iff]
      intro hA
      have hA_props : A.Nonempty ∧ A ≠ Finset.univ := hA.2
      obtain ⟨x, hx⟩ := hA_props.1
      refine ⟨⟨x, Finset.mem_univ _, hx⟩, ?_⟩
      by_contra hno
      apply hA_props.2
      refine Finset.eq_univ_iff_forall.mpr fun y => ?_
      by_contra hy
      exact hno ⟨y, Finset.mem_univ _, hy⟩
    rw [hfilt] at hw
    exact hw
  · rw [not_nonempty_iff] at hne
    have huniv : (Finset.univ : Finset S) = ∅ := Finset.univ_eq_empty
    have hcuts : nontrivialCuts S = ∅ := by
      ext A
      simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hneA hnu
      apply hnu
      ext x
      exact (hne.false x).elim
    rw [huniv, hcuts, Finset.map_empty, Finset.sum_empty, mul_zero]
    unfold croftonWidth separatingWalls
    simp

private lemma logb_nat_add_le_max_add_one (a b : ℕ) :
    Real.logb 2 ((a + b : ℕ) : ℝ) ≤ max (Real.logb 2 (a : ℝ)) (Real.logb 2 (b : ℝ)) + 1 := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_add, Nat.cast_zero, Real.logb_zero]
    exact le_trans (le_max_right 0 _) (le_add_of_nonneg_right zero_le_one)
  · by_cases hb : b = 0
    · subst hb; simp only [add_zero, Nat.cast_zero, Real.logb_zero]
      exact le_trans (le_max_left _ 0) (le_add_of_nonneg_right zero_le_one)
    · have hm_pos : 0 < max a b := lt_of_lt_of_le (Nat.pos_of_ne_zero ha) (le_max_left _ _)
      have hm_real : (0 : ℝ) < ((max a b : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
      have h1 := logb_nat_mono (show a + b ≤ 2 * max a b by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) hm_real.ne',
          show Real.logb 2 2 = 1 from Real.logb_self_eq_one (by norm_num)] at h1
      have hm_log : Real.logb 2 ((max a b : ℕ) : ℝ) ≤
          max (Real.logb 2 (a : ℝ)) (Real.logb 2 (b : ℝ)) := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact le_max_right _ _
        · rw [max_eq_left hba]; exact le_max_left _ _
      linarith

private lemma logb_nat_nonneg (a : ℕ) : 0 ≤ Real.logb 2 (a : ℝ) := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha))

/-- **Sharp `croftonCutEnergy` Direct-Sum Bound (Cut-Wise Max Form):**
`E_cut(emb, T₁ ⊕ₚ T₂) ≤ ½ ∑_A μ(cutWalls emb A) max(log₂ r₁(A), log₂ r₂(A)) + Δ(S)`. -/
theorem croftonCutEnergy_dsum_le_sum_max {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})
    {n₁ n₂ : BondProfile S}
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂) :
    croftonCutEnergy emb (PlacedTensor.dsum T₁ T₂) ≤
      (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal *
          max (Real.logb 2 ((PlacedTensor.flattenCut T₁ A).rank : ℝ))
              (Real.logb 2 ((PlacedTensor.flattenCut T₂ A).rank : ℝ)) +
      croftonWidth (Finset.univ.map emb) := by
  rw [croftonWidth_univ_eq_sum_cutWalls emb hmeas]
  unfold croftonCutEnergy
  calc
    (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal *
          Real.logb 2 ((PlacedTensor.flattenCut (PlacedTensor.dsum T₁ T₂) A).rank : ℝ)
        ≤ (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S,
            (CroftonSpace.mu (cutWalls emb A)).toReal *
              (max (Real.logb 2 ((PlacedTensor.flattenCut T₁ A).rank : ℝ))
                   (Real.logb 2 ((PlacedTensor.flattenCut T₂ A).rank : ℝ)) + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA => ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [flattenCut_dsum_rank T₁ T₂ hA]
          exact logb_nat_add_le_max_add_one _ _
    _ = (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S,
          (CroftonSpace.mu (cutWalls emb A)).toReal *
            max (Real.logb 2 ((PlacedTensor.flattenCut T₁ A).rank : ℝ))
                (Real.logb 2 ((PlacedTensor.flattenCut T₂ A).rank : ℝ)) +
        (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S, (CroftonSpace.mu (cutWalls emb A)).toReal := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
          ring

/-- **Sum-Bounded Direct-Sum Inequality for `croftonCutEnergy`:**
`E_cut(emb, T₁ ⊕ₚ T₂) ≤ E_cut(emb, T₁) + E_cut(emb, T₂) + Δ(S)`. -/
theorem croftonCutEnergy_dsum_le {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})
    {n₁ n₂ : BondProfile S}
    (T₁ : PlacedTensor ℂ S n₁) (T₂ : PlacedTensor ℂ S n₂) :
    croftonCutEnergy emb (PlacedTensor.dsum T₁ T₂) ≤
      croftonCutEnergy emb T₁ + croftonCutEnergy emb T₂ + croftonWidth (Finset.univ.map emb) := by
  have h1 := croftonCutEnergy_dsum_le_sum_max emb hmeas T₁ T₂
  have hmax : (1 / 2 : ℝ) * ∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal *
          max (Real.logb 2 ((PlacedTensor.flattenCut T₁ A).rank : ℝ))
              (Real.logb 2 ((PlacedTensor.flattenCut T₂ A).rank : ℝ)) ≤
      croftonCutEnergy emb T₁ + croftonCutEnergy emb T₂ := by
    unfold croftonCutEnergy
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by norm_num)
    have hm : max (Real.logb 2 ((PlacedTensor.flattenCut T₁ A).rank : ℝ))
                  (Real.logb 2 ((PlacedTensor.flattenCut T₂ A).rank : ℝ)) ≤
        Real.logb 2 ((PlacedTensor.flattenCut T₁ A).rank : ℝ) +
        Real.logb 2 ((PlacedTensor.flattenCut T₂ A).rank : ℝ) :=
      max_le (le_add_of_nonneg_right (logb_nat_nonneg _))
             (le_add_of_nonneg_left (logb_nat_nonneg _))
    calc
      (CroftonSpace.mu (cutWalls emb A)).toReal *
          max (Real.logb 2 ((PlacedTensor.flattenCut T₁ A).rank : ℝ))
              (Real.logb 2 ((PlacedTensor.flattenCut T₂ A).rank : ℝ))
          ≤ (CroftonSpace.mu (cutWalls emb A)).toReal *
              (Real.logb 2 ((PlacedTensor.flattenCut T₁ A).rank : ℝ) +
               Real.logb 2 ((PlacedTensor.flattenCut T₂ A).rank : ℝ)) :=
            mul_le_mul_of_nonneg_left hm ENNReal.toReal_nonneg
      _ = _ := by ring
  linarith

/-- **Exact Self Direct-Sum Doubling Law for `croftonCutEnergy` (for `T ≠ 0`):**
`E_cut(emb, T ⊕ₚ T) = E_cut(emb, T) + Δ(S)`. -/
theorem croftonCutEnergy_dsum_self {X : Type*} [CroftonSpace X]
    {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ X)
    (hmeas : ∀ x : S, MeasurableSet {w : CroftonSpace.Wall X | CroftonSpace.side w (emb x) = false})
    {n : BondProfile S}
    (T : PlacedTensor ℂ S n) (hT : T ≠ 0) :
    croftonCutEnergy emb (PlacedTensor.dsum T T) =
      croftonCutEnergy emb T + croftonWidth (Finset.univ.map emb) := by
  rw [croftonWidth_univ_eq_sum_cutWalls emb hmeas]
  unfold croftonCutEnergy
  have hsum : ∑ A ∈ nontrivialCuts S,
      (CroftonSpace.mu (cutWalls emb A)).toReal *
        Real.logb 2 ((PlacedTensor.flattenCut (PlacedTensor.dsum T T) A).rank : ℝ) =
      ∑ A ∈ nontrivialCuts S,
        (CroftonSpace.mu (cutWalls emb A)).toReal *
          (Real.logb 2 ((PlacedTensor.flattenCut T A).rank : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [flattenCut_dsum_rank T T hA]
    have hr : (0 : ℝ) < ((PlacedTensor.flattenCut T A).rank : ℝ) :=
      Nat.cast_pos.mpr (flattenCut_rank_pos_of_ne_zero T hT A)
    have hmul : ((PlacedTensor.flattenCut T A).rank + (PlacedTensor.flattenCut T A).rank : ℕ) =
        2 * (PlacedTensor.flattenCut T A).rank := by omega
    rw [hmul, Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) hr.ne',
        show Real.logb 2 2 = 1 from Real.logb_self_eq_one (by norm_num), add_comm 1 _]
  rw [hsum]
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
  ring

/-!
## 8. 5-Party Holographic Entropy Cone: Cyclic Inequality & 4/6-GHZ Violations
-/

private def partIdx6 {S : Type} [DecidableEq S]
    (A B C D E : Finset S) (x : S) : Fin 6 :=
  if x ∈ A then 0 else
  if x ∈ B then 1 else
  if x ∈ C then 2 else
  if x ∈ D then 3 else
  if x ∈ E then 4 else 5

private def unionMask5 {S : Type}
    (A B C D E : Finset S) (f0 f1 f2 f3 f4 : Bool) : Finset S :=
  (if f0 then A else ∅) ∪ (if f1 then B else ∅) ∪ (if f2 then C else ∅) ∪
    (if f3 then D else ∅) ∪ (if f4 then E else ∅)

private def boolCount3 (a b c d eb r : Bool) : Bool :=
  decide (a.toNat + b.toNat + c.toNat + d.toNat + eb.toNat + r.toNat ≤ 3)

private def fiveCyclicBoolCheck (a b c d eb r : Bool) : Bool :=
  let n (p : Bool) : Nat := if p = true then 1 else 0
  decide (n ((a || b) && (c || (d || (eb || r)))) +
      n ((b || c) && (a || (d || (eb || r)))) +
      n ((c || d) && (a || (b || (eb || r)))) +
      n ((d || eb) && (a || (b || (c || r)))) +
      n ((a || eb) && (b || (c || (d || r)))) +
      n ((a || (b || (c || (d || eb)))) && r) ≤
    n ((a || (b || c)) && (d || (eb || r))) +
      n ((b || (c || d)) && (a || (eb || r))) +
      n ((c || (d || eb)) && (a || (b || r))) +
      n ((a || (d || eb)) && (b || (c || r))) +
      n ((a || (b || eb)) && (c || (d || r))))

private lemma fiveCyclicBoolCheck_of_count3 :
    ∀ a b c d eb r : Bool, boolCount3 a b c d eb r = true → fiveCyclicBoolCheck a b c d eb r = true := by
  decide

private lemma crossesCut_unionMask5 {S : Type} [DecidableEq S]
    (e : Hyperedge S) (A B C D E : Finset S)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E)
    (f0 f1 f2 f3 f4 : Bool) :
    let K := e.sites.image (partIdx6 A B C D E)
    crossesCut e (unionMask5 A B C D E f0 f1 f2 f3 f4) =
      (((f0 && decide ((0 : Fin 6) ∈ K)) || (f1 && decide ((1 : Fin 6) ∈ K)) ||
        (f2 && decide ((2 : Fin 6) ∈ K)) || (f3 && decide ((3 : Fin 6) ∈ K)) ||
        (f4 && decide ((4 : Fin 6) ∈ K))) &&
       (((!f0) && decide ((0 : Fin 6) ∈ K)) || ((!f1) && decide ((1 : Fin 6) ∈ K)) ||
        ((!f2) && decide ((2 : Fin 6) ∈ K)) || ((!f3) && decide ((3 : Fin 6) ∈ K)) ||
        ((!f4) && decide ((4 : Fin 6) ∈ K)) || decide ((5 : Fin 6) ∈ K))) := by
  intro K
  have hmem_union : ∀ x : S, x ∈ unionMask5 A B C D E f0 f1 f2 f3 f4 ↔
      (f0 = true ∧ x ∈ A) ∨ (f1 = true ∧ x ∈ B) ∨ (f2 = true ∧ x ∈ C) ∨
      (f3 = true ∧ x ∈ D) ∨ (f4 = true ∧ x ∈ E) := fun x => by
    dsimp only [unionMask5]
    simp only [Finset.mem_union]
    cases f0 <;> cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;>
      simp [or_assoc]
  have hidx_eq : ∀ x : S,
      (partIdx6 A B C D E x = 0 ↔ x ∈ A) ∧
      (partIdx6 A B C D E x = 1 ↔ x ∈ B) ∧
      (partIdx6 A B C D E x = 2 ↔ x ∈ C) ∧
      (partIdx6 A B C D E x = 3 ↔ x ∈ D) ∧
      (partIdx6 A B C D E x = 4 ↔ x ∈ E) ∧
      (partIdx6 A B C D E x = 5 ↔ x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ D ∧ x ∉ E) := fun x => by
    dsimp [partIdx6]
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
  have hK : ∀ m : Fin 6, m ∈ K ↔ ∃ x ∈ e.sites, partIdx6 A B C D E x = m := fun m => by
    simp [K, Finset.mem_image]
  apply Bool.eq_iff_iff.mpr
  simp only [crossesCut, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Finset.Nonempty,
    Finset.mem_inter, Finset.mem_sdiff]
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
          cases f0 with
          | false => rfl
          | true => exact False.elim (hy_not (Or.inl ⟨rfl, hyA⟩))
        left; left; left; left; left
        exact ⟨hf0, y, hy_e, (hidx_eq y).1.mpr hyA⟩
      · by_cases hyB : y ∈ B
        · have hf1 : (!f1) = true := by
            cases f1 with
            | false => rfl
            | true => exact False.elim (hy_not (Or.inr (Or.inl ⟨rfl, hyB⟩)))
          left; left; left; left; right
          exact ⟨hf1, y, hy_e, (hidx_eq y).2.1.mpr hyB⟩
        · by_cases hyC : y ∈ C
          · have hf2 : (!f2) = true := by
              cases f2 with
              | false => rfl
              | true => exact False.elim (hy_not (Or.inr (Or.inr (Or.inl ⟨rfl, hyC⟩))))
            left; left; left; right
            exact ⟨hf2, y, hy_e, (hidx_eq y).2.2.1.mpr hyC⟩
          · by_cases hyD : y ∈ D
            · have hf3 : (!f3) = true := by
                cases f3 with
                | false => rfl
                | true => exact False.elim (hy_not (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hyD⟩)))))
              left; left; right
              exact ⟨hf3, y, hy_e, (hidx_eq y).2.2.2.1.mpr hyD⟩
            · by_cases hyE : y ∈ E
              · have hf4 : (!f4) = true := by
                  cases f4 with
                  | false => rfl
                  | true => exact False.elim (hy_not (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hyE⟩)))))
                left; right
                exact ⟨hf4, y, hy_e, (hidx_eq y).2.2.2.2.1.mpr hyE⟩
              · right
                exact ⟨y, hy_e, (hidx_eq y).2.2.2.2.2.mpr ⟨hyA, hyB, hyC, hyD, hyE⟩⟩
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

private lemma hyperEdge_crossesCut_five_party_cyclic {S : Type} [DecidableEq S]
    (e : Hyperedge S) (he3 : e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    (if crossesCut e (A ∪ B) = true then (1 : ℝ) else 0) +
      (if crossesCut e (B ∪ C) = true then (1 : ℝ) else 0) +
      (if crossesCut e (C ∪ D) = true then (1 : ℝ) else 0) +
      (if crossesCut e (D ∪ E) = true then (1 : ℝ) else 0) +
      (if crossesCut e (E ∪ A) = true then (1 : ℝ) else 0) +
      (if crossesCut e (A ∪ B ∪ C ∪ D ∪ E) = true then (1 : ℝ) else 0) ≤
    (if crossesCut e (A ∪ B ∪ C) = true then (1 : ℝ) else 0) +
      (if crossesCut e (B ∪ C ∪ D) = true then (1 : ℝ) else 0) +
      (if crossesCut e (C ∪ D ∪ E) = true then (1 : ℝ) else 0) +
      (if crossesCut e (D ∪ E ∪ A) = true then (1 : ℝ) else 0) +
      (if crossesCut e (E ∪ A ∪ B) = true then (1 : ℝ) else 0) := by
  let K := e.sites.image (partIdx6 A B C D E)
  let a : Bool := decide ((0 : Fin 6) ∈ K)
  let b : Bool := decide ((1 : Fin 6) ∈ K)
  let c : Bool := decide ((2 : Fin 6) ∈ K)
  let d : Bool := decide ((3 : Fin 6) ∈ K)
  let eb : Bool := decide ((4 : Fin 6) ∈ K)
  let r : Bool := decide ((5 : Fin 6) ∈ K)
  have hK_card : K.card ≤ 3 := Finset.card_image_le.trans he3
  have hcount : boolCount3 a b c d eb r = true := by
    have hsum_eq : a.toNat + b.toNat + c.toNat + d.toNat + eb.toNat + r.toNat = K.card := by
      have huniv : K.card = ∑ m : Fin 6, (if m ∈ K then 1 else 0) := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        simp
      have htoNat : ∀ x : Bool, x.toNat = if x = true then 1 else 0 := fun x => by cases x <;> rfl
      rw [huniv, Fin.sum_univ_six]
      simp only [a, b, c, d, eb, r, htoNat, decide_eq_true_eq, Fin.isValue]
    simp only [boolCount3, decide_eq_true_eq]
    omega
  have hcheck := fiveCyclicBoolCheck_of_count3 a b c d eb r hcount
  simp only [fiveCyclicBoolCheck, decide_eq_true_eq] at hcheck
  have hmask := fun f0 f1 f2 f3 f4 =>
    crossesCut_unionMask5 e A B C D E hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE f0 f1 f2 f3 f4
  have hAB_eq : A ∪ B = unionMask5 A B C D E true true false false false := by
    ext x; simp [unionMask5]
  have hBC_eq : B ∪ C = unionMask5 A B C D E false true true false false := by
    ext x; simp [unionMask5]
  have hCD_eq : C ∪ D = unionMask5 A B C D E false false true true false := by
    ext x; simp [unionMask5]
  have hDE_eq : D ∪ E = unionMask5 A B C D E false false false true true := by
    ext x; simp [unionMask5]
  have hEA_eq : E ∪ A = unionMask5 A B C D E true false false false true := by
    ext x; simp [unionMask5]; tauto
  have hU_eq : A ∪ B ∪ C ∪ D ∪ E = unionMask5 A B C D E true true true true true := by
    ext x; simp [unionMask5]; try tauto
  have hABC_eq : A ∪ B ∪ C = unionMask5 A B C D E true true true false false := by
    ext x; simp [unionMask5]
  have hBCD_eq : B ∪ C ∪ D = unionMask5 A B C D E false true true true false := by
    ext x; simp [unionMask5]
  have hCDE_eq : C ∪ D ∪ E = unionMask5 A B C D E false false true true true := by
    ext x; simp [unionMask5]
  have hDEA_eq : D ∪ E ∪ A = unionMask5 A B C D E true false false true true := by
    ext x; simp [unionMask5]; tauto
  have hEAB_eq : E ∪ A ∪ B = unionMask5 A B C D E true true false false true := by
    ext x; simp [unionMask5]; tauto
  rw [hU_eq, hmask true true true true true,
      hABC_eq, hmask true true true false false,
      hBCD_eq, hmask false true true true false,
      hCDE_eq, hmask false false true true true,
      hDEA_eq, hmask true false false true true,
      hEAB_eq, hmask true true false false true,
      hAB_eq, hmask true true false false false,
      hBC_eq, hmask false true true false false,
      hCD_eq, hmask false false true true false,
      hDE_eq, hmask false false false true true,
      hEA_eq, hmask true false false false true]
  simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
    Bool.false_or, Bool.or_false, Bool.or_assoc] at hcheck ⊢
  have hreal : ((((if ((a || b) && (c || (d || (eb || r)))) = true then 1 else 0) +
        (if ((b || c) && (a || (d || (eb || r)))) = true then 1 else 0) +
        (if ((c || d) && (a || (b || (eb || r)))) = true then 1 else 0) +
        (if ((d || eb) && (a || (b || (c || r)))) = true then 1 else 0) +
        (if ((a || eb) && (b || (c || (d || r)))) = true then 1 else 0) +
        (if ((a || (b || (c || (d || eb)))) && r) = true then 1 else 0)) : ℕ) : ℝ) ≤
      ((((if ((a || (b || c)) && (d || (eb || r))) = true then 1 else 0) +
        (if ((b || (c || d)) && (a || (eb || r))) = true then 1 else 0) +
        (if ((c || (d || eb)) && (a || (b || r))) = true then 1 else 0) +
        (if ((a || (d || eb)) && (b || (c || r))) = true then 1 else 0) +
        (if ((a || (b || eb)) && (c || (d || r))) = true then 1 else 0)) : ℕ) : ℝ) := by
    exact_mod_cast hcheck
  push_cast at hreal
  exact hreal

/-- **Holographic Entropy Cone — 5-Party Cyclic Inequality for `≤ 3`-Site Diagrams:**
Every hypergraph `SharedIndexDiagram S` whose hyperedges have `≤ 3` terminals satisfies
the 5-party cyclic holographic entropy cone facet (Bao et al., 2015) across any five
pairwise disjoint boundary regions `A, B, C, D, E ⊆ S`. -/
theorem wireDiagram_cutDim_five_party_cyclic {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (hle3 : ∀ e ∈ diag, e.sites.card ≤ 3)
    {A B C D E : Finset S}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (C ∪ D) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (E ∪ A) + diagramCutEntropy diag (A ∪ B ∪ C ∪ D ∪ E) ≤
      diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (B ∪ C ∪ D) +
        diagramCutEntropy diag (C ∪ D ∪ E) + diagramCutEntropy diag (D ∪ E ∪ A) +
        diagramCutEntropy diag (E ∪ A ∪ B) := by
  simp only [diagramCutEntropy_eq_sum]
  induction diag with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hlog_nn : 0 ≤ Real.logb 2 (e.dim : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt e.hdim)
    have hm := mul_le_mul_of_nonneg_right
      (hyperEdge_crossesCut_five_party_cyclic e (hle3 e (by simp))
        hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE) hlog_nn
    simp only [add_mul, ite_mul, one_mul, zero_mul] at hm
    have htail := ih fun e' he' => hle3 e' (by simp [he'])
    linarith

/-- **Non-Adjacent 4-Way Hyperedge Violates the 5-Party Cyclic Inequality:**
Even on single-edge graphs of size `4`, the non-adjacent 4-party GHZ state `{1, 3, 4, 5}` on `Fin 6`
violates the 5-party cyclic holographic inequality (`5 log₂ d < 6 log₂ d`, so `≤ 3` is sharp). -/
theorem ghz4_nonadj_violates_five_party_cyclic (d : ℕ) (hd : 2 ≤ d) :
    let sites : Finset (Fin 6) := {1, 3, 4, 5}
    let diag : SharedIndexDiagram (Fin 6) := [⟨sites, by decide, d, by omega⟩]
    let A : Finset (Fin 6) := {0}
    let B : Finset (Fin 6) := {1}
    let C : Finset (Fin 6) := {2}
    let D : Finset (Fin 6) := {3}
    let E : Finset (Fin 6) := {4}
    diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (B ∪ C ∪ D) +
        diagramCutEntropy diag (C ∪ D ∪ E) + diagramCutEntropy diag (D ∪ E ∪ A) +
        diagramCutEntropy diag (E ∪ A ∪ B) <
      diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (C ∪ D) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (E ∪ A) + diagramCutEntropy diag (A ∪ B ∪ C ∪ D ∪ E) := by
  intro sites diag A B C D E
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  have hcut : ∀ X : Finset (Fin 6),
      ((∃ x ∈ sites, x ∈ X) ∧ (∃ y ∈ sites, y ∉ X)) →
      diagramCutEntropy diag X = Real.logb 2 (d : ℝ) := fun X hX => by
    rw [diagramCutEntropy_eq_sum]
    have hcr : crossesCut ⟨sites, by decide, d, by omega⟩ X = true := by
      simp [crossesCut, hX.1, hX.2]
    simp [diag, hcr]
  rw [hcut (A ∪ B ∪ C) (by decide), hcut (B ∪ C ∪ D) (by decide),
      hcut (C ∪ D ∪ E) (by decide), hcut (D ∪ E ∪ A) (by decide),
      hcut (E ∪ A ∪ B) (by decide),
      hcut (A ∪ B) (by decide), hcut (B ∪ C) (by decide),
      hcut (C ∪ D) (by decide), hcut (D ∪ E) (by decide),
      hcut (E ∪ A) (by decide), hcut (A ∪ B ∪ C ∪ D ∪ E) (by decide)]
  linarith

/-- **6-Party GHZ Strictly Violates the 5-Party Cyclic Inequality (`5 log₂ d < 6 log₂ d`):**
A 6-way shared index across `{0, 1, 2, 3, 4, 5}` lies outside the 5-party holographic entropy cone. -/
theorem ghz6_violates_five_party_cyclic (d : ℕ) (hd : 2 ≤ d) :
    let diag : SharedIndexDiagram (Fin 6) := [⟨Finset.univ, Finset.univ_nonempty, d, by omega⟩]
    let A : Finset (Fin 6) := {0}
    let B : Finset (Fin 6) := {1}
    let C : Finset (Fin 6) := {2}
    let D : Finset (Fin 6) := {3}
    let E : Finset (Fin 6) := {4}
    diagramCutEntropy diag (A ∪ B ∪ C) + diagramCutEntropy diag (B ∪ C ∪ D) +
        diagramCutEntropy diag (C ∪ D ∪ E) + diagramCutEntropy diag (D ∪ E ∪ A) +
        diagramCutEntropy diag (E ∪ A ∪ B) <
      diagramCutEntropy diag (A ∪ B) + diagramCutEntropy diag (B ∪ C) +
        diagramCutEntropy diag (C ∪ D) + diagramCutEntropy diag (D ∪ E) +
        diagramCutEntropy diag (E ∪ A) + diagramCutEntropy diag (A ∪ B ∪ C ∪ D ∪ E) := by
  intro diag A B C D E
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  have hcut : ∀ X : Finset (Fin 6), ((∃ x : Fin 6, x ∈ X) ∧ (∃ y : Fin 6, y ∉ X)) →
      diagramCutEntropy diag X = Real.logb 2 (d : ℝ) := fun X hX => by
    rw [diagramCutEntropy_eq_sum]
    have hcr : crossesCut ⟨Finset.univ, Finset.univ_nonempty, d, by omega⟩ X = true := by
      simp [crossesCut, hX.1, hX.2]
    simp [diag, hcr]
  rw [hcut (A ∪ B ∪ C) (by decide), hcut (B ∪ C ∪ D) (by decide),
      hcut (C ∪ D ∪ E) (by decide), hcut (D ∪ E ∪ A) (by decide),
      hcut (E ∪ A ∪ B) (by decide),
      hcut (A ∪ B) (by decide), hcut (B ∪ C) (by decide),
      hcut (C ∪ D) (by decide), hcut (D ∪ E) (by decide),
      hcut (E ∪ A) (by decide), hcut (A ∪ B ∪ C ∪ D ∪ E) (by decide)]
  linarith

end ATG.Tier3
