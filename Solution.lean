module

public import ATG

/-!
# ATG Palomar Solution Bridge

Discharges all four target theorems declared in `Challenge.lean` directly from the verified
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

/-- Unconditional hyperbolic polygon Crofton curvature separation theorem matching `Challenge.lean`. -/
theorem hyperbolic_polygon_crofton_curvature_separation :
    ((∀ z₁ z₂ : UpperHalfPlane,
        hypCroftonWidth ({z₁, z₂} : Finset UpperHalfPlane) = dist z₁ z₂) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (I : Finset UpperHalfPlane),
        hypCroftonWidth (I.image (fun z => g • z)) = hypCroftonWidth I)) ∧
    (∀ {k : ℕ}, 4 ≤ k → ∀ {r : ℝ}, 0 < r → r < 1 →
      ∃ emb : Fin k ↪ UpperHalfPlane,
        (∀ m : Fin k,
          let θ := 2 * Real.pi * (m : ℝ) / (k : ℝ)
          (emb m).re = (-2 * r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2) ∧
          (emb m).im = (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) ∧
        let L := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
        let D := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
        hypCroftonWidth (Finset.univ.map emb) = ((k : ℝ) / 2) * L ∧
        (∀ m : Fin k,
          hypCroftonWidth ((Finset.univ.erase m).map emb) = (1 / 2 : ℝ) * (((k : ℝ) - 2) * L + D))) ∧
    (∀ {k : ℕ}, 4 ≤ k →
      let r := 1 - 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 2))
      let d := k ^ (k + 1)
      (∃ emb : Fin k ↪ UpperHalfPlane,
        (∀ m : Fin k,
          let θ := 2 * Real.pi * (m : ℝ) / (k : ℝ)
          (emb m).re = (-2 * r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2) ∧
          (emb m).im = (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) ∧
        ∀ m : Fin k,
          0 < hypCroftonWidth ((Finset.univ.erase m).map emb) ∧
          ((k : ℝ) + 1) / (k : ℝ) <
            hypCroftonWidth (Finset.univ.map emb) / hypCroftonWidth ((Finset.univ.erase m).map emb) ∧
          hypCroftonWidth ((Finset.univ.erase m).map emb) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
              hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (k : ℝ) <
            hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (d : ℝ)) ∧
      ((k : ℝ) / ((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ))) - 1 ≤
          Real.pi ^ 2 / ((k : ℝ) ^ 3 - Real.pi ^ 2)) ∧
      (∀ {L : ℝ}, 0 < L →
        ((k : ℝ) / 2 * L) * Real.logb 2 (d : ℝ) <
          (((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ))) / 2 * L) *
              Real.logb 2 ((d - 1 : ℕ) : ℝ) +
            ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ))) ∧
    (∀ {k d : ℕ}, 3 ≤ k → 2 ≤ d → ∀ {L : ℝ}, 0 < L →
      ((((k - 1 : ℕ) : ℝ) / 2 * L) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
          ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ) <
        ((k : ℝ) / 2 * L) * Real.logb 2 (d : ℝ) ↔
        idealCWThreshold k ≤ d)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z₁ z₂
    change croftonDist z₁ z₂ = dist z₁ z₂
    exact hyp_croftonDist_eq_dist z₁ z₂
  · intro g I
    change croftonWidth (I.image (fun z => g • z)) = croftonWidth I
    exact hyp_croftonWidth_sl2 g I
  · intro k hk r hr0 hr1
    refine ⟨hypRegularPolygon k (by omega) r hr0 hr1, ?_, ?_, ?_⟩
    · intro m
      exact ⟨hypCirclePt_re r _ hr0 hr1, hypCirclePt_im r _ hr0 hr1⟩
    · change croftonWidth (Finset.univ.map (hypRegularPolygon k (by omega) r hr0 hr1)) = _
      exact hypRegularPolygon_croftonWidth k (by omega) r hr0 hr1
    · intro m
      change croftonWidth ((Finset.univ.erase m).map (hypRegularPolygon k (by omega) r hr0 hr1)) = _
      exact hypRegularPolygon_erase_croftonWidth k hk r hr0 hr1 m
  · intro k hk
    dsimp only
    let r : ℝ := hypSepRadius k
    let d : ℕ := k ^ (k + 1)
    have hr0 : 0 < r := hypSepRadius_pos hk
    have hr1 : r < 1 := hypSepRadius_lt_one hk
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    refine ⟨?_, (γ_flat_sub_one_le hk).1, fun {L} hL => all_k_flat_no_separation_at_pow hk hL⟩
    let emb := hypRegularPolygon k (by omega) r hr0 hr1
    refine ⟨emb, fun m => ⟨hypCirclePt_re r _ hr0 hr1, hypCirclePt_im r _ hr0 hr1⟩, ?_⟩
    let L := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
    let D := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
    have hden_pos : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    have hθ1_pos : 0 < Real.pi / (k : ℝ) := div_pos Real.pi_pos hk_pos
    have hθ1_lt : Real.pi / (k : ℝ) < Real.pi := by
      have : Real.pi / (k : ℝ) ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hkR
      linarith [Real.pi_pos]
    have hθ2_pos : 0 < 2 * Real.pi / (k : ℝ) := div_pos (mul_pos zero_lt_two Real.pi_pos) hk_pos
    have hθ2_lt : 2 * Real.pi / (k : ℝ) < Real.pi := by
      have : 2 * Real.pi / (k : ℝ) ≤ 2 * Real.pi / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hkR
      linarith [Real.pi_pos]
    have hsin1_pos : 0 < Real.sin (Real.pi / (k : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hθ1_pos hθ1_lt
    have hsin2_pos : 0 < Real.sin (2 * Real.pi / (k : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hθ2_pos hθ2_lt
    have hL_pos : 0 < L := Real.arcosh_pos (by
      have : 0 < 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 := by positivity
      linarith)
    have hD_pos : 0 < D := Real.arcosh_pos (by
      have : 0 < 8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2 := by positivity
      linarith)
    have hW_univ : hypCroftonWidth (Finset.univ.map emb) = ((k : ℝ) / 2) * L := by
      change croftonWidth (Finset.univ.map emb) = ((k : ℝ) / 2) * L
      exact hypRegularPolygon_croftonWidth k (by omega) r hr0 hr1
    have hgamma := exists_finite_hypRegularPolygon_gamma_ge hk
    change ((k : ℝ) - 2) * L + D < ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * L at hgamma
    intro m
    have hW_er : hypCroftonWidth ((Finset.univ.erase m).map emb) = (1 / 2 : ℝ) * (((k : ℝ) - 2) * L + D) := by
      change croftonWidth ((Finset.univ.erase m).map emb) = _
      exact hypRegularPolygon_erase_croftonWidth k hk r hr0 hr1 m
    have hW_er_pos : 0 < hypCroftonWidth ((Finset.univ.erase m).map emb) := by
      rw [hW_er]
      have hk2 : 0 ≤ (k : ℝ) - 2 := by linarith
      nlinarith
    have hratio : ((k : ℝ) + 1) / (k : ℝ) <
        hypCroftonWidth (Finset.univ.map emb) / hypCroftonWidth ((Finset.univ.erase m).map emb) := by
      rw [lt_div_iff₀ hW_er_pos, hW_univ, hW_er]
      have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
      have hmul : (((k : ℝ) + 1) / (k : ℝ)) * ((1 / 2 : ℝ) * (((k : ℝ) - 2) * L + D)) <
          (((k : ℝ) + 1) / (k : ℝ)) * ((1 / 2 : ℝ) * (((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * L)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hgamma (by norm_num)) (by positivity)
      have heq : (((k : ℝ) + 1) / (k : ℝ)) * ((1 / 2 : ℝ) * (((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * L)) =
          ((k : ℝ) / 2) * L := by
        field_simp [hk_pos.ne', hk1_pos.ne']
      linarith
    refine ⟨hW_er_pos, hratio, ?_⟩
    have hd_ge : 4 ^ 5 ≤ d :=
      Nat.le_trans (Nat.pow_le_pow_left hk 5) (Nat.pow_le_pow_right (by omega) (by omega))
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hd1_lt_d : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
    have hlog_d1_lt : Real.logb 2 ((d - 1 : ℕ) : ℝ) < Real.logb 2 (d : ℝ) :=
      Real.logb_lt_logb (by norm_num) hd1_pos hd1_lt_d
    have hlog_d_eq : Real.logb 2 (d : ℝ) = ((k : ℝ) + 1) * Real.logb 2 (k : ℝ) := by
      dsimp [d]
      rw [Nat.cast_pow, Real.logb_pow]
      push_cast
      ring
    have hlog_k_pos : 0 < Real.logb 2 (k : ℝ) := Real.logb_pos (by norm_num) (by linarith)
    have hΔsub_lt : (1 / 2 : ℝ) * (((k : ℝ) - 2) * L + D) < ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * L := by
      calc (1 / 2 : ℝ) * (((k : ℝ) - 2) * L + D)
          < (1 / 2 : ℝ) * (((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * L) :=
            mul_lt_mul_of_pos_left hgamma (by norm_num)
        _ = ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * L := by
            field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    have h1 : hypCroftonWidth ((Finset.univ.erase m).map emb) * Real.logb 2 ((d - 1 : ℕ) : ℝ) ≤
        hypCroftonWidth ((Finset.univ.erase m).map emb) * Real.logb 2 (d : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_d1_lt.le hW_er_pos.le
    have h2 : hypCroftonWidth ((Finset.univ.erase m).map emb) * Real.logb 2 (d : ℝ) <
        ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * L * Real.logb 2 (d : ℝ) := by
      rw [hW_er]
      exact mul_lt_mul_of_pos_right hΔsub_lt (by rw [hlog_d_eq]; positivity)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
    have hsimp : ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * L * (((k : ℝ) + 1) * Real.logb 2 (k : ℝ)) +
        ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ) =
        ((k : ℝ) / 2 * L) * (((k : ℝ) + 1) * Real.logb 2 (k : ℝ)) := by
      field_simp [hk1_ne]
    rw [hW_univ, ← hlog_d_eq] at *
    linarith
  · intro k d hk hd L hL
    exact cwk_ideal_hyperbolic_sharp_iff hk hd hL

end ATG.Geometry

namespace ATG.Tier3

open scoped BigOperators Classical
open ATG.Tier2 ATG.Geometry

def diagramCutDim {S : Type} [DecidableEq S] (diag : SharedIndexDiagram S) (A : Finset S) : ℕ :=
  (diag.map fun e => if crossesCut e A then e.dim else 1).prod

private lemma diagramCutDim_eq_cutDim {S : Type} [DecidableEq S]
    (diag : SharedIndexDiagram S) (A : Finset S) :
    diagramCutDim diag A = cutDim diag A := by
  induction diag with
  | nil => rfl
  | cons e es ih =>
    rw [diagramCutDim, List.map_cons, List.prod_cons, cutDim]
    dsimp only [diagramCutDim] at ih
    rw [ih]

def hypCutWalls {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ UpperHalfPlane) (A : Finset S) : Set (ℝ × ℝ) :=
  {w | ∀ x : S, hypSide w (emb x) = false ↔ x ∈ A}

def hypCroftonCutEnergy {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S ↪ UpperHalfPlane) {n : BondProfile S} (T : PlacedTensor ℂ S n) : ℝ :=
  ((1 : ℝ) / ((2 : ℕ) : ℝ)) * ∑ A ∈ nontrivialCuts S,
    (hypMu (hypCutWalls emb A)).toReal *
      Real.logb ((2 : ℕ) : ℝ) ((PlacedTensor.flattenCut T A).rank : ℝ)

def hypDiagramCroftonCost {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ UpperHalfPlane) (diag : SharedIndexDiagram S) : ℝ :=
  (diag.map fun e => hypCroftonWidth (e.sites.map emb) * Real.logb ((2 : ℕ) : ℝ) (e.dim : ℝ)).sum

/-- Unconditional simultaneous prime-`p` two-error diagram stability theorem matching `Challenge.lean`. -/
theorem hyperbolic_diagram_two_error_stability :
    (∀ {S : Type} [Fintype S] [DecidableEq S] (diag : SharedIndexDiagram S) (A : Finset S)
        {p b q : ℕ} (_hp : Nat.Prime p) (_hq : 0 < q)
        (Z_int G_int : PlacedTensor ℤ S (SharedIndexDiagram.bondProfile diag)),
      let Z : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) :=
        fun idx => (p : ℂ) ^ (-(b : ℤ)) * (Z_int idx : ℂ)
      let G : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) :=
        fun idx => (p : ℂ) ^ q * (G_int idx : ℂ)
      let L : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) :=
        fun idx => SharedIndexDiagram.eval diag idx - Z idx - G idx
      let D_A : ℕ := diagramCutDim diag A
      let β : ℝ := (b : ℝ) / ((b : ℝ) + (q : ℝ))
      tensorNorm L < 1 →
      (1 - β) * (D_A : ℝ) - ((PlacedTensor.flattenCut Z A).rank : ℝ) ≤
        ((D_A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) *
          Real.logb 2 (1 + tensorNorm L / Real.sqrt (D_A : ℝ))) ∧
    (∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ UpperHalfPlane)
        (diag : SharedIndexDiagram S) {p b q : ℕ} (_hp : Nat.Prime p) (_hq : 0 < q)
        (Z_int G_int : PlacedTensor ℤ S (SharedIndexDiagram.bondProfile diag)),
      let Z : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) :=
        fun idx => (p : ℂ) ^ (-(b : ℤ)) * (Z_int idx : ℂ)
      let G : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) :=
        fun idx => (p : ℂ) ^ q * (G_int idx : ℂ)
      let L : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) :=
        fun idx => SharedIndexDiagram.eval diag idx - Z idx - G idx
      let β : ℝ := (b : ℝ) / ((b : ℝ) + (q : ℝ))
      tensorNorm L < 1 →
      ∀ (η : ℝ), 0 < η → η ≤ 1 →
        β + Real.logb 2 (1 + tensorNorm L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) ≤ 1 - η →
        hypDiagramCroftonCost emb diag - hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η) ≤
          hypCroftonCutEnergy emb Z) ∧
    (∀ {p q : ℕ} (_hp : Nat.Prime p) (_hq : 0 < q) {ε : ℝ}, 0 < ε →
      let n_si : BondProfile (Fin 2) := fun x => if x ∈ (Finset.univ : Finset (Fin 2)) then 2 else 1
      ∃ (G_int : PlacedTensor ℤ (Fin 2) n_si) (Z_unquant L : PlacedTensor ℂ (Fin 2) n_si),
        PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ 2 =
          (fun idx => Z_unquant idx + (p : ℂ) ^ q * (G_int idx : ℂ) + L idx) ∧
        (PlacedTensor.flattenCut Z_unquant ({0} : Finset (Fin 2))).rank = 1 ∧
        tensorNorm L < ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _ _ diag A p b q hp hq Z_int G_int Z G L D_A β hL
    let dec : PrimeTwoErrorDecomp (SharedIndexDiagram.eval diag) p b q := ⟨hp, hq, Z_int, G_int⟩
    have hbd := diagram_cut_two_error_rank_lower_bound diag A dec hL
    dsimp only [D_A]
    rw [diagramCutDim_eq_cutDim diag A]
    exact hbd
  · intro S _ _ emb diag p b q hp hq Z_int G_int Z G L β hL η hη0 hη1 hmargin
    let dec : PrimeTwoErrorDecomp (SharedIndexDiagram.eval diag) p b q := ⟨hp, hq, Z_int, G_int⟩
    have hbd := hyperbolic_two_error_croftonCutEnergy_bound emb diag dec hL η hη0 hη1 hmargin
    have hcost : hypDiagramCroftonCost emb diag = diagramCroftonCost emb diag := by
      simp only [hypDiagramCroftonCost, diagramCroftonCost, hypCroftonWidth, croftonWidth, Nat.cast_ofNat]
      rfl
    have hw : hypCroftonWidth (Finset.univ.map emb) = croftonWidth (Finset.univ.map emb) := by
      simp only [hypCroftonWidth, croftonWidth, Nat.cast_ofNat]
      rfl
    have henergy : hypCroftonCutEnergy emb dec.Z = croftonCutEnergy emb dec.Z := by
      simp only [hypCroftonCutEnergy, croftonCutEnergy, hypCutWalls, cutWalls, Nat.cast_ofNat]
      rfl
    change hypDiagramCroftonCost emb diag -
        hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η) ≤
      hypCroftonCutEnergy emb dec.Z
    rw [hcost, hw, henergy]
    exact hbd
  · intro p q hp hq ε hε
    exact unquantized_placedTensor_rank_collapse hp hq hε

end ATG.Tier3

namespace ATG

open scoped Classical
open UpperHalfPlane

/-- Joint non-vacuity witness across all three compared ATG pillars. -/
theorem nonvacuity_atg_challenge_bundle :
    (Nat.Prime 2 ∧
      ATG.Geometry.idealCWThreshold 3 = 25 ∧
      ATG.Geometry.idealCWThreshold 4 = 253 ∧
      ATG.Geometry.idealCWThreshold 5 = 3121) ∧
    (∃ emb : Fin 4 ↪ UpperHalfPlane,
      0 < ATG.Geometry.hypCroftonWidth (Finset.univ.map emb) ∧
      ∀ m : Fin 4,
        ATG.Geometry.hypCroftonWidth ((Finset.univ.erase m).map emb) *
            Real.logb 2 (((4 ^ 5 : ℕ) - 1 : ℕ) : ℝ) +
          ATG.Geometry.hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (4 : ℝ) <
        ATG.Geometry.hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 ((4 ^ 5 : ℕ) : ℝ)) ∧
    (∃ (emb : Fin 2 ↪ UpperHalfPlane) (diag : ATG.Tier3.SharedIndexDiagram (Fin 2))
        (Z_int G_int : ATG.Tier2.PlacedTensor ℤ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag))
        (η : ℝ),
      let Z : ATG.Tier2.PlacedTensor ℂ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag) :=
        fun idx => (2 : ℂ) ^ (-(1 : ℤ)) * (Z_int idx : ℂ)
      let G : ATG.Tier2.PlacedTensor ℂ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag) :=
        fun idx => (2 : ℂ) ^ 8 * (G_int idx : ℂ)
      let L : ATG.Tier2.PlacedTensor ℂ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag) :=
        fun idx => ATG.Tier3.SharedIndexDiagram.eval diag idx - Z idx - G idx
      0 < η ∧ η ≤ 1 ∧
      ATG.Tier3.tensorNorm L < 1 ∧
      (1 : ℝ) / ((1 : ℝ) + (8 : ℝ)) +
        Real.logb 2 (1 + ATG.Tier3.tensorNorm L) / (((1 : ℝ) + (8 : ℝ)) * Real.logb 2 (2 : ℝ)) ≤
          1 - η ∧
      0 < ATG.Tier3.hypDiagramCroftonCost emb diag -
        ATG.Geometry.hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η)) := by
  refine ⟨⟨Nat.prime_two, by norm_num [ATG.Geometry.idealCWThreshold]⟩, ?_, ?_⟩
  · obtain ⟨⟨emb, _, hsep⟩, _⟩ :=
      ATG.Geometry.hyperbolic_polygon_crofton_curvature_separation.2.2.1 (by norm_num : 4 ≤ 4)
    refine ⟨emb, ?_, fun m => (hsep m).2.2⟩
    obtain ⟨her_pos, hratio, _⟩ := hsep 0
    have hgt1 : (1 : ℝ) < ((4 : ℝ) + 1) / (4 : ℝ) := by norm_num
    have hlt := hgt1.trans hratio
    rw [lt_div_iff₀ her_pos, one_mul] at hlt
    exact her_pos.trans hlt
  · let z₀ : UpperHalfPlane := ⟨Complex.I, by simp⟩
    let z₁ : UpperHalfPlane := ⟨(2 : ℂ) * Complex.I, by simp⟩
    let f2 : Fin 2 → UpperHalfPlane := fun i => if i = 0 then z₀ else z₁
    have hf2_inj : Function.Injective f2 := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have him := congrArg (fun z : UpperHalfPlane => (z : ℂ).im) hij
        simp [f2, z₀, z₁] at him
      · exfalso
        have him := congrArg (fun z : UpperHalfPlane => (z : ℂ).im) hij
        simp [f2, z₀, z₁] at him
      · rfl
    let emb : Fin 2 ↪ UpperHalfPlane := ⟨f2, hf2_inj⟩
    let e₀ : ATG.Tier3.Hyperedge (Fin 2) := ⟨Finset.univ, Finset.univ_nonempty, 4, by decide⟩
    let diag : ATG.Tier3.SharedIndexDiagram (Fin 2) := [e₀]
    let Z_int : ATG.Tier2.PlacedTensor ℤ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag) :=
      fun idx => (2 : ℤ) * ATG.Tier3.SharedIndexDiagram.evalInt diag idx
    let G_int : ATG.Tier2.PlacedTensor ℤ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag) :=
      fun _ => 0
    let η : ℝ := 1 / 2
    refine ⟨emb, diag, Z_int, G_int, η, ?_⟩
    have hL0 : ∀ idx, ATG.Tier3.SharedIndexDiagram.eval diag idx -
        ((2 : ℂ) ^ (-(1 : ℤ)) * (Z_int idx : ℂ)) - ((2 : ℂ) ^ 8 * (G_int idx : ℂ)) = 0 := by
      intro idx
      rw [ATG.Tier3.eval_eq_cast_evalInt diag idx]
      dsimp [Z_int, G_int]
      push_cast
      norm_num
      ring
    have hnorm0 : ATG.Tier3.tensorNorm (fun idx => ATG.Tier3.SharedIndexDiagram.eval diag idx -
        ((2 : ℂ) ^ (-(1 : ℤ)) * (Z_int idx : ℂ)) - ((2 : ℂ) ^ 8 * (G_int idx : ℂ))) = 0 := by
      unfold ATG.Tier3.tensorNorm ATG.Tier3.tensorNormSq
      have hsum0 : (∑ idx : (x : Fin 2) → Fin (diag.bondProfile x),
          ‖diag.eval idx - (2 : ℂ) ^ (-(1 : ℤ)) * (Z_int idx : ℂ) -
            (2 : ℂ) ^ 8 * (G_int idx : ℂ)‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun idx _ => by
          rw [hL0 idx, norm_zero, zero_pow (by norm_num)]
      dsimp only
      rw [hsum0, Real.sqrt_zero]
    have hmap : Finset.univ.map emb = {z₀, z₁} := by
      ext z
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, emb, f2]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    have hdist_pos : 0 < ATG.Geometry.hypCroftonWidth ({z₀, z₁} : Finset UpperHalfPlane) := by
      rw [ATG.Geometry.hyperbolic_polygon_crofton_curvature_separation.1.1 z₀ z₁]
      refine dist_pos.mpr fun h => ?_
      have him := congrArg (fun z : UpperHalfPlane => (z : ℂ).im) h
      simp [z₀, z₁] at him
    have hcost_eq : ATG.Tier3.hypDiagramCroftonCost emb diag =
        ATG.Geometry.hypCroftonWidth ({z₀, z₁} : Finset UpperHalfPlane) * 2 := by
      have he_map : e₀.sites.map emb = {z₀, z₁} := by
        simpa [e₀] using hmap
      have hlog4 : Real.logb (2 : ℝ) (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
        simp [Real.logb_self_eq_one]
      simp only [ATG.Tier3.hypDiagramCroftonCost, diag, e₀, he_map, Nat.cast_ofNat,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlog4]
    refine ⟨by norm_num, by norm_num, by rw [hnorm0]; norm_num, ?_, ?_⟩
    · rw [hnorm0]
      norm_num
    · rw [hcost_eq, hmap]
      have hlog2 : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
        norm_num [Real.logb_self_eq_one]
      dsimp only [η]
      rw [hlog2, mul_one]
      linarith

end ATG
