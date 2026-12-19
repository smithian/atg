module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import ATG.Tier2.CroftonPlacedTensors
public import ATG.Tier3.CroftonCutEnergy

/-!
# Internal `GL(d)` Bond Gauge Invariance & Inverse Tree Metric Rigidity

This module formalizes two complementary bulk-to-boundary rigidity pillars:

1. **Forward `GL(d)` Internal Bond Gauge Invariance (`Section 1`):**
   Given two placed tensor subsystems `T₁ : Fin d → PlacedTensor R S₁ n₁` and
   `T₂ : Fin d → PlacedTensor R S₂ n₂` contracted along an internal bulk bond of dimension `d`,
   transforming `T₁` covariantly by `g ∈ GL(d, R)` and `T₂` contravariantly by `(g⁻¹)ᵀ`
   leaves the contracted boundary tensor `contractBond T₁ T₂` pointwise identical
   (`contractBond_gl_gauge_invariant`), hence preserving every bipartite cut rank,
   `croftonCutEnergy`, and `softRank`.

2. **Inverse Laminar Tree Reconstruction & Buneman 4-Point Hyperbolicity (`Section 2`):**
   Every finite edge-weighted tree split system `TreeSplitSystem L` defines an exact discrete
   `CroftonSpace L` (`treeCroftonSpace`) whose `croftonWidth I` equals the minimal Steiner
   subtree weight spanning `I` (`tree_croftonWidth_eq_steinerWeight`).
   Using Buneman's laminar compatibility condition:
   * `tree_croftonDist_four_point_hyperbolic` proves the 4-point hyperbolic / tree metric
     inequality `d(x,y) + d(z,w) ≤ max (d(x,z) + d(y,w)) (d(x,w) + d(y,z))` globally;
   * `tree_quartet_reconstructs_bulk_weight` proves the exact closed-form quartet inverse formula
     `weight e₀ = (1 / 2) * (d(a,c) + d(b,d) - d(a,b) - d(c,d))`;
   * `tree_bulk_weights_unique_from_boundary_croftonDist` proves injectivity of the bulk-to-boundary
     metric map on quartet-witnessed trees, instantiated concretely on `fourLeafQuartetTree`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ATG.Tier2 ATG.Tier3

namespace ATG.Geometry

/-!
## 1. Internal `GL(d)` Contraction Gauge Invariance
-/

/-- Contract two bond-indexed tensor families `T₁ : Fin d → PlacedTensor R S₁ n₁` and
`T₂ : Fin d → PlacedTensor R S₂ n₂` along an internal bond `Fin d`, producing a boundary
tensor on `S₁ ⊕ S₂` with bond profile `Sum.elim n₁ n₂`. -/
def contractBond {R S₁ S₂ : Type*} [CommRing R]
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    {n₁ : BondProfile S₁} {n₂ : BondProfile S₂} {d : ℕ}
    (T₁ : Fin d → PlacedTensor R S₁ n₁)
    (T₂ : Fin d → PlacedTensor R S₂ n₂) :
    PlacedTensor R (S₁ ⊕ S₂) (Sum.elim n₁ n₂) :=
  fun idx => ∑ α : Fin d, T₁ α (fun x => idx (Sum.inl x)) * T₂ α (fun y => idx (Sum.inr y))

/-- Covariant internal bond gauge action `g • T₁` by `g : GL(Fin d, R)`. -/
def gaugeLeft {R S₁ : Type*} [CommRing R] [Fintype S₁] [DecidableEq S₁]
    {n₁ : BondProfile S₁} {d : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin d) R)
    (T₁ : Fin d → PlacedTensor R S₁ n₁) :
    Fin d → PlacedTensor R S₁ n₁ :=
  fun α idx₁ => ∑ β : Fin d, g.1 α β * T₁ β idx₁

/-- Contravariant dual internal bond gauge action `(g⁻¹)ᵀ • T₂` by `g : GL(Fin d, R)`. -/
def gaugeRight {R S₂ : Type*} [CommRing R] [Fintype S₂] [DecidableEq S₂]
    {n₂ : BondProfile S₂} {d : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin d) R)
    (T₂ : Fin d → PlacedTensor R S₂ n₂) :
    Fin d → PlacedTensor R S₂ n₂ :=
  fun α idx₂ => ∑ γ : Fin d, (g⁻¹).1 γ α * T₂ γ idx₂

/-- **Exact `GL(d)` Contraction Gauge Invariance:**
Transforming an internal contracted bond by `(g, (g⁻¹)ᵀ)` leaves `contractBond T₁ T₂`
pointwise invariant over any commutative ring `R`. -/
theorem contractBond_gl_gauge_invariant {R S₁ S₂ : Type*} [CommRing R]
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    {n₁ : BondProfile S₁} {n₂ : BondProfile S₂} {d : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin d) R)
    (T₁ : Fin d → PlacedTensor R S₁ n₁)
    (T₂ : Fin d → PlacedTensor R S₂ n₂) :
    contractBond (gaugeLeft g T₁) (gaugeRight g T₂) = contractBond T₁ T₂ := by
  ext idx
  let v₁ : Fin d → R := fun β => T₁ β (fun x => idx (Sum.inl x))
  let v₂ : Fin d → R := fun γ => T₂ γ (fun y => idx (Sum.inr y))
  have hinv_mul : ((g⁻¹).1 : Matrix (Fin d) (Fin d) R) * g.1 = 1 := by
    change ((g⁻¹ * g : Matrix.GeneralLinearGroup (Fin d) R).1) = 1
    rw [inv_mul_cancel]
    rfl
  calc
    contractBond (gaugeLeft g T₁) (gaugeRight g T₂) idx
        = ∑ α : Fin d, (∑ β : Fin d, g.1 α β * v₁ β) * (∑ γ : Fin d, (g⁻¹).1 γ α * v₂ γ) := rfl
    _ = ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
          ((g⁻¹).1 γ α * g.1 α β) * (v₁ β * v₂ γ) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          ring
    _ = ∑ β : Fin d, ∑ γ : Fin d, (∑ α : Fin d, (g⁻¹).1 γ α * g.1 α β) * (v₁ β * v₂ γ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [← Finset.sum_mul]
    _ = ∑ β : Fin d, ∑ γ : Fin d, (if γ = β then (1 : R) else 0) * (v₁ β * v₂ γ) := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
          have hmul : (∑ α : Fin d, (g⁻¹).1 γ α * g.1 α β) = if γ = β then 1 else 0 := by
            rw [← Matrix.mul_apply, hinv_mul, Matrix.one_apply]
          rw [hmul]
    _ = ∑ β : Fin d, v₁ β * v₂ β := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_eq_single β]
          · simp
          · intro γ _ hne
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ β) hm
    _ = contractBond T₁ T₂ idx := rfl

/-- Bipartite flattening cut rank of a bond contraction is strictly invariant under
internal `GL(d, R)` gauge transformations over any field `R`. -/
theorem contractBond_gl_flattenCut_rank_invariant {R S₁ S₂ : Type*} [Field R]
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    {n₁ : BondProfile S₁} {n₂ : BondProfile S₂} {d : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin d) R)
    (T₁ : Fin d → PlacedTensor R S₁ n₁)
    (T₂ : Fin d → PlacedTensor R S₂ n₂)
    (A : Finset (S₁ ⊕ S₂)) :
    (PlacedTensor.flattenCut (contractBond (gaugeLeft g T₁) (gaugeRight g T₂)) A).rank =
      (PlacedTensor.flattenCut (contractBond T₁ T₂) A).rank := by
  rw [contractBond_gl_gauge_invariant g T₁ T₂]

/-- Total Crofton cut energy of a bond contraction is strictly invariant under internal
`GL(d, ℂ)` gauge transformations on any `CroftonSpace X`. -/
theorem contractBond_gl_croftonCutEnergy_invariant {X : Type*} [CroftonSpace X]
    {S₁ S₂ : Type*} [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    (emb : (S₁ ⊕ S₂) ↪ X)
    {n₁ : BondProfile S₁} {n₂ : BondProfile S₂} {d : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (T₁ : Fin d → PlacedTensor ℂ S₁ n₁)
    (T₂ : Fin d → PlacedTensor ℂ S₂ n₂) :
    croftonCutEnergy emb (contractBond (gaugeLeft g T₁) (gaugeRight g T₂)) =
      croftonCutEnergy emb (contractBond T₁ T₂) := by
  rw [contractBond_gl_gauge_invariant g T₁ T₂]

/-- Spectral soft rank `softRank sys emb` of a bond contraction is strictly invariant under
internal `GL(d, ℂ)` gauge transformations on any `CroftonSpace X`. -/
theorem contractBond_gl_softRank_invariant {X : Type*} [CroftonSpace X]
    (sys : CroftonSpectralSystem X)
    {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    (emb : (S₁ ⊕ S₂) ↪ X)
    {n₁ : BondProfile S₁} {n₂ : BondProfile S₂} {d : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (T₁ : Fin d → PlacedTensor ℂ S₁ n₁)
    (T₂ : Fin d → PlacedTensor ℂ S₂ n₂) :
    softRank sys emb (contractBond (gaugeLeft g T₁) (gaugeRight g T₂)) =
      softRank sys emb (contractBond T₁ T₂) := by
  rw [contractBond_gl_gauge_invariant g T₁ T₂]

/-!
## 2. Laminar Weighted Trees (`TreeSplitSystem`), Buneman 4-Point Hyperbolicity, & Inverse Reconstruction
-/

/-- Finite edge-weighted tree split system on leaf set `L`: each edge `e` defines a leaf
bipartition `side e : L → Bool` with positive weight `weight e > 0`, pairwise compatible via
Buneman's 4-quadrant laminar condition and split-distinct. -/
structure TreeSplitSystem (L : Type*) [Fintype L] [DecidableEq L] where
  Edge : Type*
  instFinE : Fintype Edge
  instDecE : DecidableEq Edge
  side : Edge → L → Bool
  weight : Edge → ℝ
  weight_pos : ∀ e : Edge, 0 < weight e
  laminar : ∀ e₁ e₂ : Edge,
    (∀ x : L, ¬ (side e₁ x = false ∧ side e₂ x = false)) ∨
    (∀ x : L, ¬ (side e₁ x = false ∧ side e₂ x = true)) ∨
    (∀ x : L, ¬ (side e₁ x = true ∧ side e₂ x = false)) ∨
    (∀ x : L, ¬ (side e₁ x = true ∧ side e₂ x = true))
  distinct_splits : ∀ e₁ e₂ : Edge,
    ((∀ x : L, side e₁ x = side e₂ x) ∨ (∀ x : L, side e₁ x = !(side e₂ x))) → e₁ = e₂

attribute [instance] TreeSplitSystem.instFinE TreeSplitSystem.instDecE

def treeWallMu {L : Type*} [Fintype L] [DecidableEq L] (sys : TreeSplitSystem L) :
    @Measure sys.Edge ⊤ :=
  letI : MeasurableSpace sys.Edge := ⊤
  Measure.sum fun e : sys.Edge => ENNReal.ofReal (2 * sys.weight e) • Measure.dirac e

private lemma treeWallMu_apply {L : Type*} [Fintype L] [DecidableEq L]
    (sys : TreeSplitSystem L) (P : sys.Edge → Prop) [DecidablePred P] :
    (@treeWallMu L _ _ sys {e : sys.Edge | P e}).toReal =
      2 * ∑ e ∈ Finset.univ.filter P, sys.weight e := by
  let _ : MeasurableSpace sys.Edge := ⊤
  have hmeas : MeasurableSet {e : sys.Edge | P e} := trivial
  unfold treeWallMu
  rw [Measure.sum_apply _ hmeas, tsum_fintype]
  have hsum : (∑ e : sys.Edge, (ENNReal.ofReal (2 * sys.weight e) • Measure.dirac e) {e | P e}) =
      ∑ e ∈ Finset.univ.filter P, ENNReal.ofReal (2 * sys.weight e) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ hmeas]
    by_cases hPe : P e
    · simp [hPe]
    · simp [hPe]
  rw [hsum, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  have h2w : ∀ e : sys.Edge, (ENNReal.ofReal (2 * sys.weight e)).toReal = 2 * sys.weight e := fun e =>
    ENNReal.toReal_ofReal (by linarith [sys.weight_pos e])
  simp_rw [h2w, ← Finset.mul_sum]

/-- Exact discrete `CroftonSpace L` induced by a `TreeSplitSystem L`. -/
@[instance_reducible]
def treeCroftonSpace {L : Type*} [Fintype L] [DecidableEq L] (sys : TreeSplitSystem L) :
    CroftonSpace L where
  Wall := sys.Edge
  instMeas := ⊤
  mu := treeWallMu sys
  side := sys.side
  cut_finite := fun I => by
    let _ : MeasurableSpace sys.Edge := ⊤
    have hmeas : MeasurableSet {w : sys.Edge | (∃ x ∈ I, sys.side w x = false) ∧
        (∃ y ∈ I, sys.side w y = true)} := trivial
    unfold treeWallMu
    rw [Measure.sum_apply _ hmeas, tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun e _ => ?_
    simp only [smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ hmeas]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    by_cases he : e ∈ {w : sys.Edge | (∃ x ∈ I, sys.side w x = false) ∧
        (∃ y ∈ I, sys.side w y = true)}
    · simp [he]
    · simp [he]

/-- **Steiner Tree Perimeter Law:**
Under `treeCroftonSpace sys`, `croftonWidth I` equals the exact sum of weights of all tree
edges separating at least two vertices in `I` (the minimal Steiner subtree weight spanning `I`). -/
theorem tree_croftonWidth_eq_steinerWeight {L : Type*} [Fintype L] [DecidableEq L]
    (sys : TreeSplitSystem L) (I : Finset L) :
    @croftonWidth L (treeCroftonSpace sys) I =
      ∑ e ∈ Finset.univ.filter (fun e : sys.Edge =>
        (∃ x ∈ I, sys.side e x = false) ∧ (∃ y ∈ I, sys.side e y = true)), sys.weight e := by
  classical
  change (1 / 2 : ℝ) * (treeWallMu sys {w : sys.Edge |
    (∃ x ∈ I, sys.side w x = false) ∧ (∃ y ∈ I, sys.side w y = true)}).toReal = _
  rw [treeWallMu_apply sys (fun w => (∃ x ∈ I, sys.side w x = false) ∧ (∃ y ∈ I, sys.side w y = true))]
  have hcong : Finset.univ.filter (fun w : sys.Edge =>
        (∃ x ∈ I, sys.side w x = false) ∧ (∃ y ∈ I, sys.side w y = true)) =
      Finset.univ.filter (fun e : sys.Edge =>
        (∃ x ∈ I, sys.side e x = false) ∧ (∃ y ∈ I, sys.side e y = true)) := by
    ext e; simp
  rw [hcong]
  ring

/-- **Leaf-to-Leaf Path Metric Formula:**
Under `treeCroftonSpace sys`, `croftonDist x y` equals the sum of weights of all tree edges
separating leaf `x` from leaf `y`. -/
theorem tree_croftonDist_eq_pathWeight {L : Type*} [Fintype L] [DecidableEq L]
    (sys : TreeSplitSystem L) (x y : L) :
    @croftonDist L (treeCroftonSpace sys) x y =
      ∑ e ∈ Finset.univ.filter (fun e : sys.Edge => sys.side e x ≠ sys.side e y), sys.weight e := by
  classical
  unfold croftonDist
  rw [tree_croftonWidth_eq_steinerWeight sys]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  cases hsx : sys.side e x <;> cases hsy : sys.side e y <;> simp [hsx, hsy]

private lemma four_point_single_edge_cases (sx sy sz sw : Bool) :
    let dxy := if sx ≠ sy then (1 : ℝ) else 0
    let dzw := if sz ≠ sw then (1 : ℝ) else 0
    let dxz := if sx ≠ sz then (1 : ℝ) else 0
    let dyw := if sy ≠ sw then (1 : ℝ) else 0
    let dxw := if sx ≠ sw then (1 : ℝ) else 0
    let dyz := if sy ≠ sz then (1 : ℝ) else 0
    (¬ (sx = sz ∧ sy = sw ∧ sx ≠ sy) → dxy + dzw ≤ dxz + dyw) ∧
    (¬ (sx = sw ∧ sy = sz ∧ sx ≠ sy) → dxy + dzw ≤ dxw + dyz) := by
  cases sx <;> cases sy <;> cases sz <;> cases sw <;> simp

private lemma laminar_no_crossing_bool (a₁ b₁ a₂ b₂ : Bool)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (hlam : (¬ (a₁ = false ∧ a₂ = false) ∧ ¬ (b₁ = false ∧ b₂ = false) ∧
             ¬ (a₁ = false ∧ b₂ = false) ∧ ¬ (b₁ = false ∧ a₂ = false)) ∨
            (¬ (a₁ = false ∧ a₂ = true) ∧ ¬ (b₁ = false ∧ b₂ = true) ∧
             ¬ (a₁ = false ∧ b₂ = true) ∧ ¬ (b₁ = false ∧ a₂ = true)) ∨
            (¬ (a₁ = true ∧ a₂ = false) ∧ ¬ (b₁ = true ∧ b₂ = false) ∧
             ¬ (a₁ = true ∧ b₂ = false) ∧ ¬ (b₁ = true ∧ a₂ = false)) ∨
            (¬ (a₁ = true ∧ a₂ = true) ∧ ¬ (b₁ = true ∧ b₂ = true) ∧
             ¬ (a₁ = true ∧ b₂ = true) ∧ ¬ (b₁ = true ∧ a₂ = true))) :
    False := by
  revert h1 h2 hlam
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide

/-- **Buneman's Four-Point Hyperbolic Tree Condition (Global Zero-`δ` Gromov Inequality):**
For every `TreeSplitSystem L` and every quadruple `x, y, z, w : L`,
`croftonDist x y + croftonDist z w ≤ max (croftonDist x z + croftonDist y w) (croftonDist x w + croftonDist y z)`. -/
theorem tree_croftonDist_four_point_hyperbolic {L : Type*} [Fintype L] [DecidableEq L]
    (sys : TreeSplitSystem L) (x y z w : L) :
    @croftonDist L (treeCroftonSpace sys) x y + @croftonDist L (treeCroftonSpace sys) z w ≤
      max (@croftonDist L (treeCroftonSpace sys) x z + @croftonDist L (treeCroftonSpace sys) y w)
          (@croftonDist L (treeCroftonSpace sys) x w + @croftonDist L (treeCroftonSpace sys) y z) := by
  classical
  let ind (a b : L) (e : sys.Edge) : ℝ := if sys.side e a ≠ sys.side e b then 1 else 0
  have hdist : ∀ a b : L, @croftonDist L (treeCroftonSpace sys) a b =
      ∑ e : sys.Edge, ind a b e * sys.weight e := fun a b => by
    rw [tree_croftonDist_eq_pathWeight sys a b, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [ind]
    split_ifs <;> ring
  rw [hdist x y, hdist z w, hdist x z, hdist y w, hdist x w, hdist y z]
  let isXZ (e : sys.Edge) : Prop :=
    sys.side e x = sys.side e z ∧ sys.side e y = sys.side e w ∧ sys.side e x ≠ sys.side e y
  let isXW (e : sys.Edge) : Prop :=
    sys.side e x = sys.side e w ∧ sys.side e y = sys.side e z ∧ sys.side e x ≠ sys.side e y
  by_cases hXZ : ∃ e₁ : sys.Edge, isXZ e₁
  · have hnoXW : ∀ e₂ : sys.Edge, ¬ isXW e₂ := by
      rintro e₂ ⟨h2xw, h2yz, h2xy⟩
      rcases hXZ with ⟨e₁, h1xz, h1yw, h1xy⟩
      refine laminar_no_crossing_bool (sys.side e₁ x) (sys.side e₁ y) (sys.side e₂ x) (sys.side e₂ y)
        h1xy h2xy ?_
      rcases sys.laminar e₁ e₂ with h | h | h | h
      · exact Or.inl ⟨h x, h y, h1xz ▸ h2yz ▸ h z, h1yw ▸ h2xw ▸ h w⟩
      · exact Or.inr (Or.inl ⟨h x, h y, h1xz ▸ h2yz ▸ h z, h1yw ▸ h2xw ▸ h w⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h x, h y, h1xz ▸ h2yz ▸ h z, h1yw ▸ h2xw ▸ h w⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h x, h y, h1xz ▸ h2yz ▸ h z, h1yw ▸ h2xw ▸ h w⟩))
    have hle : (∑ e : sys.Edge, ind x y e * sys.weight e) +
          (∑ e : sys.Edge, ind z w e * sys.weight e) ≤
        (∑ e : sys.Edge, ind x w e * sys.weight e) +
          (∑ e : sys.Edge, ind y z e * sys.weight e) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hw_nn : 0 ≤ sys.weight e := (sys.weight_pos e).le
      have hpt := (four_point_single_edge_cases (sys.side e x) (sys.side e y) (sys.side e z)
        (sys.side e w)).2 (hnoXW e)
      have hmul := mul_le_mul_of_nonneg_right hpt hw_nn
      dsimp [ind] at hmul ⊢
      linarith
    exact le_max_of_le_right hle
  · have hnoXZ : ∀ e₁ : sys.Edge, ¬ isXZ e₁ := fun e₁ h => hXZ ⟨e₁, h⟩
    have hle : (∑ e : sys.Edge, ind x y e * sys.weight e) +
          (∑ e : sys.Edge, ind z w e * sys.weight e) ≤
        (∑ e : sys.Edge, ind x z e * sys.weight e) +
          (∑ e : sys.Edge, ind y w e * sys.weight e) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hw_nn : 0 ≤ sys.weight e := (sys.weight_pos e).le
      have hpt := (four_point_single_edge_cases (sys.side e x) (sys.side e y) (sys.side e z)
        (sys.side e w)).1 (hnoXZ e)
      have hmul := mul_le_mul_of_nonneg_right hpt hw_nn
      dsimp [ind] at hmul ⊢
      linarith
    exact le_max_of_le_left hle

/-- A quartet witness `{a, b} | {c, d}` isolates edge `e₀ : sys.Edge` cleanly (allowing `a = b`
or `c = d` for pendant leaf edges, and four distinct leaves for internal edges). -/
def QuartetWitness {L : Type*} [Fintype L] [DecidableEq L]
    (sys : TreeSplitSystem L) (e₀ : sys.Edge) (a b c d : L) : Prop :=
  sys.side e₀ a = sys.side e₀ b ∧
  sys.side e₀ c = sys.side e₀ d ∧
  sys.side e₀ a ≠ sys.side e₀ c ∧
  ∀ e : sys.Edge, sys.side e a = sys.side e b → sys.side e c = sys.side e d →
    sys.side e a ≠ sys.side e c → e = e₀

private lemma laminar_quartet_sides_bool (s0a s0c ea eb ec ed : Bool)
    (h0ac : s0a ≠ s0c)
    (hlam : (¬ (s0a = false ∧ ea = false) ∧ ¬ (s0a = false ∧ eb = false) ∧
             ¬ (s0c = false ∧ ec = false) ∧ ¬ (s0c = false ∧ ed = false)) ∨
            (¬ (s0a = false ∧ ea = true) ∧ ¬ (s0a = false ∧ eb = true) ∧
             ¬ (s0c = false ∧ ec = true) ∧ ¬ (s0c = false ∧ ed = true)) ∨
            (¬ (s0a = true ∧ ea = false) ∧ ¬ (s0a = true ∧ eb = false) ∧
             ¬ (s0c = true ∧ ec = false) ∧ ¬ (s0c = true ∧ ed = false)) ∨
            (¬ (s0a = true ∧ ea = true) ∧ ¬ (s0a = true ∧ eb = true) ∧
             ¬ (s0c = true ∧ ec = true) ∧ ¬ (s0c = true ∧ ed = true))) :
    ea = eb ∨ ec = ed := by
  revert h0ac hlam
  cases s0a <;> cases s0c <;> cases ea <;> cases eb <;> cases ec <;> cases ed <;> decide

private lemma quartet_ind_zero_bool (ea eb ec ed : Bool)
    (hside : ea = eb ∨ ec = ed)
    (hnot : ¬ (ea = eb ∧ ec = ed ∧ ea ≠ ec)) :
    (if ea ≠ ec then (1 : ℝ) else 0) + (if eb ≠ ed then 1 else 0) -
      (if ea ≠ eb then 1 else 0) - (if ec ≠ ed then 1 else 0) = 0 := by
  cases ea <;> cases eb <;> cases ec <;> cases ed <;> simp_all

/-- **Closed-Form Inverse Quartet Reconstruction of Bulk Edge Weights:**
Whenever `(a, b, c, d)` quartet-witnesses tree edge `e₀`, `sys.weight e₀` is uniquely
recovered from the boundary leaf-to-leaf Crofton distances via
`weight e₀ = (1 / 2) * (d(a,c) + d(b,d) - d(a,b) - d(c,d))`. -/
theorem tree_quartet_reconstructs_bulk_weight {L : Type*} [Fintype L] [DecidableEq L]
    (sys : TreeSplitSystem L) (e₀ : sys.Edge) (a b c d : L)
    (hwit : QuartetWitness sys e₀ a b c d) :
    sys.weight e₀ = (1 / 2 : ℝ) *
      (@croftonDist L (treeCroftonSpace sys) a c +
       @croftonDist L (treeCroftonSpace sys) b d -
       @croftonDist L (treeCroftonSpace sys) a b -
       @croftonDist L (treeCroftonSpace sys) c d) := by
  classical
  let ind (u v : L) (e : sys.Edge) : ℝ := if sys.side e u ≠ sys.side e v then 1 else 0
  have hdist : ∀ u v : L, @croftonDist L (treeCroftonSpace sys) u v =
      ∑ e : sys.Edge, ind u v e * sys.weight e := fun u v => by
    rw [tree_croftonDist_eq_pathWeight sys u v, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [ind]
    split_ifs <;> ring
  rw [hdist a c, hdist b d, hdist a b, hdist c d]
  have hcomb : (∑ e : sys.Edge, ind a c e * sys.weight e) +
      (∑ e : sys.Edge, ind b d e * sys.weight e) -
      (∑ e : sys.Edge, ind a b e * sys.weight e) -
      (∑ e : sys.Edge, ind c d e * sys.weight e) =
      ∑ e : sys.Edge, (ind a c e + ind b d e - ind a b e - ind c d e) * sys.weight e := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hcomb, Finset.sum_eq_single e₀]
  · have h0 : ind a c e₀ + ind b d e₀ - ind a b e₀ - ind c d e₀ = 2 := by
      dsimp [ind]
      rcases hwit with ⟨hab, hcd, hac, _⟩
      have hbd : sys.side e₀ b ≠ sys.side e₀ d := by rw [← hab, ← hcd]; exact hac
      simp [hab, hcd, hbd]
      norm_num
    rw [h0]
    ring
  · intro e _ hne
    have hcoeff0 : ind a c e + ind b d e - ind a b e - ind c d e = 0 := by
      rcases hwit with ⟨h0ab, h0cd, h0ac, huniq⟩
      have hside : sys.side e a = sys.side e b ∨ sys.side e c = sys.side e d := by
        refine laminar_quartet_sides_bool (sys.side e₀ a) (sys.side e₀ c)
          (sys.side e a) (sys.side e b) (sys.side e c) (sys.side e d) h0ac ?_
        rcases sys.laminar e₀ e with h | h | h | h
        · exact Or.inl ⟨h a, h0ab ▸ h b, h c, h0cd ▸ h d⟩
        · exact Or.inr (Or.inl ⟨h a, h0ab ▸ h b, h c, h0cd ▸ h d⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h a, h0ab ▸ h b, h c, h0cd ▸ h d⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h a, h0ab ▸ h b, h c, h0cd ▸ h d⟩))
      have hnot : ¬ (sys.side e a = sys.side e b ∧ sys.side e c = sys.side e d ∧
          sys.side e a ≠ sys.side e c) := fun ⟨hab, hcd, hac⟩ => hne (huniq e hab hcd hac)
      exact quartet_ind_zero_bool (sys.side e a) (sys.side e b) (sys.side e c) (sys.side e d)
        hside hnot
    rw [hcoeff0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ e₀) hm

/-- **Injectivity of the Bulk-to-Boundary Tree Metric Map:**
On any shared laminar split topology where every edge has a `QuartetWitness`, equal boundary
leaf-to-leaf Crofton distances uniquely determine all bulk edge weights. -/
theorem tree_bulk_weights_unique_from_boundary_croftonDist {L : Type*} [Fintype L] [DecidableEq L]
    (E : Type*) [Fintype E] [DecidableEq E] (side : E → L → Bool)
    (w₁ w₂ : E → ℝ) (hw₁ : ∀ e, 0 < w₁ e) (hw₂ : ∀ e, 0 < w₂ e)
    (hlam : ∀ e₁ e₂ : E,
      (∀ x : L, ¬ (side e₁ x = false ∧ side e₂ x = false)) ∨
      (∀ x : L, ¬ (side e₁ x = false ∧ side e₂ x = true)) ∨
      (∀ x : L, ¬ (side e₁ x = true ∧ side e₂ x = false)) ∨
      (∀ x : L, ¬ (side e₁ x = true ∧ side e₂ x = true)))
    (hdist_sp : ∀ e₁ e₂ : E,
      ((∀ x : L, side e₁ x = side e₂ x) ∨ (∀ x : L, side e₁ x = !(side e₂ x))) → e₁ = e₂)
    (hwit : ∀ e₀ : E, ∃ a b c d : L,
      side e₀ a = side e₀ b ∧ side e₀ c = side e₀ d ∧ side e₀ a ≠ side e₀ c ∧
        ∀ e : E, side e a = side e b → side e c = side e d → side e a ≠ side e c → e = e₀)
    (hbdry : ∀ x y : L,
      @croftonDist L (treeCroftonSpace ⟨E, inferInstance, inferInstance, side, w₁, hw₁, hlam, hdist_sp⟩) x y =
      @croftonDist L (treeCroftonSpace ⟨E, inferInstance, inferInstance, side, w₂, hw₂, hlam, hdist_sp⟩) x y) :
    ∀ e : E, w₁ e = w₂ e := by
  let sys₁ : TreeSplitSystem L := ⟨E, inferInstance, inferInstance, side, w₁, hw₁, hlam, hdist_sp⟩
  let sys₂ : TreeSplitSystem L := ⟨E, inferInstance, inferInstance, side, w₂, hw₂, hlam, hdist_sp⟩
  intro e₀
  obtain ⟨a, b, c, d, hab, hcd, hac, huniq⟩ := hwit e₀
  have hq₁ : QuartetWitness sys₁ e₀ a b c d := ⟨hab, hcd, hac, huniq⟩
  have hq₂ : QuartetWitness sys₂ e₀ a b c d := ⟨hab, hcd, hac, huniq⟩
  calc w₁ e₀ = sys₁.weight e₀ := rfl
    _ = (1 / 2 : ℝ) *
        (@croftonDist L (treeCroftonSpace sys₁) a c +
         @croftonDist L (treeCroftonSpace sys₁) b d -
         @croftonDist L (treeCroftonSpace sys₁) a b -
         @croftonDist L (treeCroftonSpace sys₁) c d) :=
      tree_quartet_reconstructs_bulk_weight sys₁ e₀ a b c d hq₁
    _ = (1 / 2 : ℝ) *
        (@croftonDist L (treeCroftonSpace sys₂) a c +
         @croftonDist L (treeCroftonSpace sys₂) b d -
         @croftonDist L (treeCroftonSpace sys₂) a b -
         @croftonDist L (treeCroftonSpace sys₂) c d) := by
      rw [hbdry a c, hbdry b d, hbdry a b, hbdry c d]
    _ = sys₂.weight e₀ := (tree_quartet_reconstructs_bulk_weight sys₂ e₀ a b c d hq₂).symm
    _ = w₂ e₀ := rfl

/-- Concrete 4-leaf quartet tree with 4 pendant edges (`0..3`) and 1 internal bridge (`4`
separating `{0, 1}` from `{2, 3}`), proving `TreeSplitSystem` is inhabited and reconstructed. -/
def fourLeafQuartetSide (e : Fin 5) (x : Fin 4) : Bool :=
  match e with
  | ⟨0, _⟩ => decide (x = 0)
  | ⟨1, _⟩ => decide (x = 1)
  | ⟨2, _⟩ => decide (x = 2)
  | ⟨3, _⟩ => decide (x = 3)
  | ⟨4, _⟩ => decide (x = 2 ∨ x = 3)

/-- Constructive `TreeSplitSystem (Fin 4)` witness with positive edge weights `w : Fin 5 → ℝ`. -/
def fourLeafQuartetTree (w : Fin 5 → ℝ) (hw : ∀ i : Fin 5, 0 < w i) :
    TreeSplitSystem (Fin 4) where
  Edge := Fin 5
  instFinE := inferInstance
  instDecE := inferInstance
  side := fourLeafQuartetSide
  weight := w
  weight_pos := hw
  laminar := by decide
  distinct_splits := by decide

/-- Exact quartet reconstruction of the internal bridge weight `w 4` from leaf Crofton distances
on `fourLeafQuartetTree w hw`. -/
theorem fourLeafQuartetTree_reconstructs_internal (w : Fin 5 → ℝ) (hw : ∀ i : Fin 5, 0 < w i) :
    w 4 = (1 / 2 : ℝ) *
      (@croftonDist (Fin 4) (treeCroftonSpace (fourLeafQuartetTree w hw)) 0 2 +
       @croftonDist (Fin 4) (treeCroftonSpace (fourLeafQuartetTree w hw)) 1 3 -
       @croftonDist (Fin 4) (treeCroftonSpace (fourLeafQuartetTree w hw)) 0 1 -
       @croftonDist (Fin 4) (treeCroftonSpace (fourLeafQuartetTree w hw)) 2 3) := by
  have hwit : QuartetWitness (fourLeafQuartetTree w hw)
      ((4 : Fin 5) : (fourLeafQuartetTree w hw).Edge) 0 1 2 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change fourLeafQuartetSide 4 0 = fourLeafQuartetSide 4 1; decide
    · change fourLeafQuartetSide 4 2 = fourLeafQuartetSide 4 3; decide
    · change fourLeafQuartetSide 4 0 ≠ fourLeafQuartetSide 4 2; decide
    · change ∀ e : Fin 5,
        fourLeafQuartetSide e 0 = fourLeafQuartetSide e 1 →
        fourLeafQuartetSide e 2 = fourLeafQuartetSide e 3 →
        fourLeafQuartetSide e 0 ≠ fourLeafQuartetSide e 2 → e = 4
      decide
  exact tree_quartet_reconstructs_bulk_weight (fourLeafQuartetTree w hw)
    ((4 : Fin 5) : (fourLeafQuartetTree w hw).Edge) 0 1 2 3 hwit

end ATG.Geometry
