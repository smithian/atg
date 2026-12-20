module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# ATG Palomar Challenge Statement
Independent challenge interface (importing only Mathlib) specifying three unconditional flagship
research theorems from `ATG` together with a joint non-vacuity witness:
1. `ATG.Tier3.unconditional_modp_cwk_pow_at_idealThreshold`: unconditional tensor-power `mod p^q`
   Coppersmith–Winograd vs. GHZ separation at `d*(k) = k^k - k + 1` for all `k ≥ 3`.
2. `ATG.Geometry.hyperbolic_polygon_crofton_curvature_separation`: `SL(2, ℝ)`-invariant hyperbolic
   Crofton calibration, finite-`ℍ²` regular `k`-gon perimeter widths, all-`k ≥ 4` finite-`ℍ²` vs.
   flat `ℝ²` separation dichotomy at `d = k^(k + 1)`, and sharp ideal `k`-gon iff.
3. `ATG.Tier3.hyperbolic_diagram_two_error_stability`: unconditional simultaneous prime-`p`
   two-error (`p^q • G_int` wraparound + bounded Frobenius drift `L`) cut-rank and hyperbolic
   Crofton cut-energy lower bounds for arbitrary `SharedIndexDiagram S`, with unquantized collapse.
4. `ATG.nonvacuity_atg_challenge_bundle`: constructive non-vacuity witnesses across all three pillars.
-/

@[expose] public section
noncomputable section

namespace ATG.Tier2
open scoped BigOperators
/-- Sitewise local Hilbert-space / vector-space bond dimensions `S → ℕ`. -/
abbrev BondProfile (S : Type*) := S → ℕ
/-- Order-`S` tensor over `R` with bond profile `n`, placed at sites `S`. -/
abbrev PlacedTensor (R : Type*) (S : Type*) (n : BondProfile S) := ((x : S) → Fin (n x)) → R
namespace PlacedTensor
variable {R : Type*} [CommSemiring R] {S : Type*} [Fintype S] [DecidableEq S]
/-- Sitewise Kronecker tensor product `T₁ ⊗ₚ T₂` with product bond dimensions. -/
def tprod {n₁ n₂ : BondProfile S} (T₁ : PlacedTensor R S n₁) (T₂ : PlacedTensor R S n₂) :
    PlacedTensor R S (fun x => n₁ x * n₂ x) :=
  fun idx => T₁ (fun x => (finProdFinEquiv.symm (idx x)).1) * T₂ (fun x => (finProdFinEquiv.symm (idx x)).2)
/-- Sitewise local linear restriction `restrict f T` applying matrices `f x` at each site `x`. -/
def restrict {n m : BondProfile S} (f : ∀ x : S, Matrix (Fin (m x)) (Fin (n x)) R)
    (T : PlacedTensor R S n) : PlacedTensor R S m :=
  fun j => ∑ i : ((x : S) → Fin (n x)), (∏ x : S, f x (j x) (i x)) * T i
/-- Shared-index (`GHZ`) tensor `D_I(d)` equal to `1` when all sites in `I` share one `k : Fin d`. -/
def sharedIndex (I : Finset S) (d : ℕ) : PlacedTensor R S (fun x => if x ∈ I then d else 1) :=
  fun idx => ∑ k : Fin d, if ∀ x : S, x ∈ I → (idx x).val = k.val then 1 else 0
/-- Matrix flattening of `T` across the bipartite site cut `A | Aᶜ`. -/
def flattenCut {n : BondProfile S} (T : PlacedTensor R S n) (A : Finset S) :
    Matrix ((x : {x : S // x ∈ A}) → Fin (n x.1)) ((x : {x : S // x ∉ A}) → Fin (n x.1)) R :=
  fun r c => T (fun x => if h : x ∈ A then r ⟨x, h⟩ else c ⟨x, h⟩)
end PlacedTensor
end ATG.Tier2
namespace ATG.Geometry
open scoped BigOperators ENNReal Topology
open Classical Filter MeasureTheory ATG.Tier2 UpperHalfPlane
/-- Single `(k-1)`-party shared-index summand block anchored at `0` in mode `m`. -/
def cwkBlock (k d : ℕ) (m : Fin k) : PlacedTensor ℂ (Fin k) (fun _ => d) :=
  fun idx => if (idx m).val = 0 ∧ ∃ v : ℕ, 0 < v ∧ ∀ s : Fin k, s ≠ m → (idx s).val = v then 1 else 0
/-- Order-`k` little Coppersmith–Winograd tensor `U_{k,d}` summed over all `k` blocks. -/
def littleCWK (k d : ℕ) : PlacedTensor ℂ (Fin k) (fun _ => d) :=
  fun idx => ∑ m : Fin k, cwkBlock k d m idx
/-- Sharp ideal hyperbolic CW-vs-GHZ threshold `d*(k) = k^k - k + 1`. -/
def idealCWThreshold (k : ℕ) : ℕ := k ^ k - k + 1
/-- Liouville–Santaló geodesic density `2 / (v - u)^2` on ordered ideal endpoint pairs `u < v`. -/
def hypDensity (w : ℝ × ℝ) : ℝ≥0∞ :=
  if w.1 < w.2 then ENNReal.ofReal (((2 : ℕ) : ℝ) / (w.2 - w.1) ^ 2) else 0
/-- Radon measure on oriented hyperbolic geodesics `(u, v) ∈ ℝ × ℝ` with density `hypDensity`. -/
def hypMu : Measure (ℝ × ℝ) := (volume.prod volume).withDensity hypDensity
/-- Strict interior membership of `z ∈ ℍ²` inside the Euclidean semicircle with diameter `(u, v)`. -/
def inSemicircle (w : ℝ × ℝ) (z : UpperHalfPlane) : Prop :=
  w.1 < w.2 ∧ (z.re - w.1) * (z.re - w.2) + z.im ^ 2 < 0
/-- Binary geodesic half-plane side assignment for `z ∈ ℍ²` relative to wall `(u, v)`. -/
def hypSide (w : ℝ × ℝ) (z : UpperHalfPlane) : Bool := decide (inSemicircle w z)
/-- Hyperbolic Crofton half-perimeter (half `hypMu`-measure of geodesics separating `I`). -/
def hypCroftonWidth (I : Finset UpperHalfPlane) : ℝ :=
  ((1 : ℝ) / ((2 : ℕ) : ℝ)) * (hypMu {w : ℝ × ℝ |
    (∃ x ∈ I, hypSide w x = false) ∧ (∃ y ∈ I, hypSide w y = true)}).toReal
/-- Pillar 2: `SL(2,ℝ)`-invariant hyperbolic calibration, finite `k`-gon widths, all-`k ≥ 4` dichotomy at `d = k^(k+1)`, and sharp ideal iff. -/
theorem hyperbolic_polygon_crofton_curvature_separation :
    ((∀ z₁ z₂ : UpperHalfPlane, hypCroftonWidth ({z₁, z₂} : Finset UpperHalfPlane) = dist z₁ z₂) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (I : Finset UpperHalfPlane),
        hypCroftonWidth (I.image (fun z => g • z)) = hypCroftonWidth I)) ∧
    (∀ {k : ℕ}, 4 ≤ k → ∀ {r : ℝ}, 0 < r → r < 1 →
      ∃ emb : Fin k ↪ UpperHalfPlane,
        (∀ m : Fin k, let θ := 2 * Real.pi * (m : ℝ) / (k : ℝ)
          (emb m).re = (-2 * r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2) ∧
          (emb m).im = (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) ∧
        let L := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
        let D := Real.arcosh (1 + 8 * r ^ 2 * Real.sin (2 * Real.pi / (k : ℝ)) ^ 2 / (1 - r ^ 2) ^ 2)
        hypCroftonWidth (Finset.univ.map emb) = ((k : ℝ) / 2) * L ∧
        (∀ m : Fin k, hypCroftonWidth ((Finset.univ.erase m).map emb) = (1 / 2 : ℝ) * (((k : ℝ) - 2) * L + D))) ∧
    (∀ {k : ℕ}, 4 ≤ k →
      let r := 1 - 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 2))
      let d := k ^ (k + 1)
      (∃ emb : Fin k ↪ UpperHalfPlane,
        (∀ m : Fin k, let θ := 2 * Real.pi * (m : ℝ) / (k : ℝ)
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
      (∀ {L : ℝ}, 0 < L → ((k : ℝ) / 2 * L) * Real.logb 2 (d : ℝ) <
        (((k : ℝ) - 2 + 2 * Real.cos (Real.pi / (k : ℝ))) / 2 * L) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
          ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ))) ∧
    (∀ {k d : ℕ}, 3 ≤ k → 2 ≤ d → ∀ {L : ℝ}, 0 < L →
      ((((k - 1 : ℕ) : ℝ) / 2 * L) * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
          ((k : ℝ) / 2 * L) * Real.logb 2 (k : ℝ) < ((k : ℝ) / 2 * L) * Real.logb 2 (d : ℝ) ↔
        idealCWThreshold k ≤ d)) := by
  sorry

end ATG.Geometry
namespace ATG.Tier3
open scoped BigOperators Classical
open ATG.Tier2 ATG.Geometry
/-- Order-`k` diagonal tensor with diagonal weights `w : Fin d → R`. -/
def diagKTensor (R : Type*) [CommRing R] (k d : ℕ) (w : Fin d → R) : PlacedTensor R (Fin k) (fun _ => d) :=
  fun idx => ∑ j : Fin d, if ∀ m : Fin k, idx m = j then w j else 0
/-- Uniform `k`-party `d`-level `GHZ` tensor `∑_{j=0}^{d-1} e_j^{⊗ k}`. -/
def ghzKTensor (R : Type*) [CommRing R] (k d : ℕ) : PlacedTensor R (Fin k) (fun _ => d) :=
  diagKTensor R k d (fun _ => 1)
/-- Recursive `m`-th sitewise Kronecker tensor power `T^{⊗ m}` on bond profile `x ↦ (n x)^m`. -/
def PlacedTensor.tprodPow {R S : Type*} [CommSemiring R] [Fintype S] [DecidableEq S]
    {n : BondProfile S} (T : PlacedTensor R S n) : (m : ℕ) → PlacedTensor R S (fun x => (n x) ^ m)
  | 0 => fun _ => 1
  | m + 1 => PlacedTensor.tprod (PlacedTensor.tprodPow T m) T
/-- Pillar 1: Unconditional all-`k ≥ 3` modulo-`p^q` tensor-power CW vs. GHZ non-restriction at `idealCWThreshold k`. -/
theorem unconditional_modp_cwk_pow_at_idealThreshold
    (p : ℕ) (hp : p.Prime) {k d t q : ℕ}
    (hk : 3 ≤ k) (hd : idealCWThreshold k ≤ d) (ht : 1 ≤ t) (hq : 1 ≤ q)
    (G_int : PlacedTensor ℤ (Fin k) (fun _ => d ^ (k * t)))
    (f : ∀ _x : Fin k, Matrix (Fin (d ^ (k * t))) (Fin (d ^ (k * t))) ℂ) :
    PlacedTensor.restrict f (PlacedTensor.tprodPow (littleCWK k d) (k * t)) ≠
      fun idx => PlacedTensor.tprodPow (ghzKTensor ℂ k d) (k * t) idx + (p : ℂ) ^ q * (G_int idx : ℂ) := by
  sorry
/-- Shared-index hyperedge on nonempty finite site subset `sites` of bond dimension `dim > 0`. -/
structure Hyperedge (S : Type) where
  sites : Finset S
  hne   : sites.Nonempty
  dim   : ℕ
  hdim  : 0 < dim
/-- Finite list of independent shared-index hyperedges forming a tensor wire diagram on `S`. -/
abbrev SharedIndexDiagram (S : Type) := List (Hyperedge S)
/-- Sitewise product of hyperedge dimensions incident to each terminal site `x : S`. -/
def SharedIndexDiagram.bondProfile {S : Type} [DecidableEq S] :
    SharedIndexDiagram S → BondProfile S
  | []      => fun _ => 1
  | e :: es => fun x => (if x ∈ e.sites then e.dim else 1) * SharedIndexDiagram.bondProfile es x
/-- Complex placed tensor obtained by taking the sitewise tensor product of all diagram hyperedges. -/
def SharedIndexDiagram.eval {S : Type} [Fintype S] [DecidableEq S] :
    (diag : SharedIndexDiagram S) → PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag)
  | []      => fun _ => 1
  | e :: es => PlacedTensor.tprod (PlacedTensor.sharedIndex e.sites e.dim) (SharedIndexDiagram.eval es)
/-- Boolean indicator checking whether hyperedge `e` straddles the bipartition `(A, Aᶜ)`. -/
def crossesCut {S : Type} [DecidableEq S] (e : Hyperedge S) (A : Finset S) : Bool :=
  decide ((∃ x ∈ e.sites, x ∈ A) ∧ (∃ y ∈ e.sites, y ∉ A))
/-- Combinatorial cut dimension `∏_{e crosses A} e.dim` across bipartition `A`. -/
def diagramCutDim {S : Type} [DecidableEq S] (diag : SharedIndexDiagram S) (A : Finset S) : ℕ :=
  (diag.map fun e => if crossesCut e A then e.dim else 1).prod
/-- Squared Frobenius norm `∑_{idx} ‖T idx‖²` of a complex placed tensor. -/
def tensorNormSq {S : Type} [Fintype S] [DecidableEq S] {n : BondProfile S} (T : PlacedTensor ℂ S n) : ℝ :=
  ∑ idx : ((x : S) → Fin (n x)), ‖T idx‖ ^ 2
/-- Frobenius (Euclidean) norm `‖T‖_F = √(tensorNormSq T)` of a complex placed tensor. -/
def tensorNorm {S : Type} [Fintype S] [DecidableEq S] {n : BondProfile S} (T : PlacedTensor ℂ S n) : ℝ :=
  Real.sqrt (tensorNormSq T)
/-- Finset of proper nonempty subsets `A ⊂ S` (`A ≠ ∅`, `A ≠ univ`). -/
def nontrivialCuts (S : Type*) [Fintype S] [DecidableEq S] : Finset (Finset S) :=
  Finset.univ.filter fun A : Finset S => A.Nonempty ∧ A ≠ Finset.univ
/-- Set of hyperbolic geodesics whose `false`/`true` side partition of `emb` coincides with `(A, Aᶜ)`. -/
def hypCutWalls {S : Type*} [Fintype S] [DecidableEq S] (emb : S ↪ UpperHalfPlane) (A : Finset S) :
    Set (ℝ × ℝ) := {w | ∀ x : S, hypSide w (emb x) = false ↔ x ∈ A}
/-- Hyperbolic Crofton cut energy `½ ∑_{A nontrivial} μ_ℍ(hypCutWalls A) log₂ rank(flattenCut T A)`. -/
def hypCroftonCutEnergy {S : Type*} [Fintype S] [DecidableEq S] (emb : S ↪ UpperHalfPlane)
    {n : BondProfile S} (T : PlacedTensor ℂ S n) : ℝ :=
  ((1 : ℝ) / ((2 : ℕ) : ℝ)) * ∑ A ∈ nontrivialCuts S,
    (hypMu (hypCutWalls emb A)).toReal * Real.logb ((2 : ℕ) : ℝ) ((PlacedTensor.flattenCut T A).rank : ℝ)
/-- Geometric wire cost `∑_e hypCroftonWidth(e.sites) log₂(e.dim)` of `diag` placed on `ℍ²`. -/
def hypDiagramCroftonCost {S : Type} [Fintype S] [DecidableEq S]
    (emb : S ↪ UpperHalfPlane) (diag : SharedIndexDiagram S) : ℝ :=
  (diag.map fun e => hypCroftonWidth (e.sites.map emb) * Real.logb ((2 : ℕ) : ℝ) (e.dim : ℝ)).sum
/-- Pillar 3: Simultaneous prime-`p` two-error cut-rank & Crofton cut-energy stability, plus unquantized rank-1 collapse. -/
theorem hyperbolic_diagram_two_error_stability :
    (∀ {S : Type} [Fintype S] [DecidableEq S] (diag : SharedIndexDiagram S) (A : Finset S)
        {p b q : ℕ} (_hp : Nat.Prime p) (_hq : 0 < q)
        (Z_int G_int : PlacedTensor ℤ S (SharedIndexDiagram.bondProfile diag)),
      let Z : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) := fun idx => (p : ℂ) ^ (-(b : ℤ)) * (Z_int idx : ℂ)
      let G : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) := fun idx => (p : ℂ) ^ q * (G_int idx : ℂ)
      let L : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) := fun idx => SharedIndexDiagram.eval diag idx - Z idx - G idx
      let D_A : ℕ := diagramCutDim diag A
      let β : ℝ := (b : ℝ) / ((b : ℝ) + (q : ℝ))
      tensorNorm L < 1 →
      (1 - β) * (D_A : ℝ) - ((PlacedTensor.flattenCut Z A).rank : ℝ) ≤
        ((D_A : ℝ) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ))) * Real.logb 2 (1 + tensorNorm L / Real.sqrt (D_A : ℝ))) ∧
    (∀ {S : Type} [Fintype S] [DecidableEq S] (emb : S ↪ UpperHalfPlane) (diag : SharedIndexDiagram S)
        {p b q : ℕ} (_hp : Nat.Prime p) (_hq : 0 < q)
        (Z_int G_int : PlacedTensor ℤ S (SharedIndexDiagram.bondProfile diag)),
      let Z : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) := fun idx => (p : ℂ) ^ (-(b : ℤ)) * (Z_int idx : ℂ)
      let G : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) := fun idx => (p : ℂ) ^ q * (G_int idx : ℂ)
      let L : PlacedTensor ℂ S (SharedIndexDiagram.bondProfile diag) := fun idx => SharedIndexDiagram.eval diag idx - Z idx - G idx
      let β : ℝ := (b : ℝ) / ((b : ℝ) + (q : ℝ))
      tensorNorm L < 1 → ∀ (η : ℝ), 0 < η → η ≤ 1 →
        β + Real.logb 2 (1 + tensorNorm L) / (((b : ℝ) + (q : ℝ)) * Real.logb 2 (p : ℝ)) ≤ 1 - η →
        hypDiagramCroftonCost emb diag - hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η) ≤
          hypCroftonCutEnergy emb Z) ∧
    (∀ {p q : ℕ} (_hp : Nat.Prime p) (_hq : 0 < q) {ε : ℝ}, 0 < ε →
      let n_si : BondProfile (Fin 2) := fun x => if x ∈ (Finset.univ : Finset (Fin 2)) then 2 else 1
      ∃ (G_int : PlacedTensor ℤ (Fin 2) n_si) (Z_unquant L : PlacedTensor ℂ (Fin 2) n_si),
        PlacedTensor.sharedIndex (R := ℂ) (S := Fin 2) Finset.univ 2 =
          (fun idx => Z_unquant idx + (p : ℂ) ^ q * (G_int idx : ℂ) + L idx) ∧
        (PlacedTensor.flattenCut Z_unquant ({0} : Finset (Fin 2))).rank = 1 ∧ tensorNorm L < ε) := by
  sorry

end ATG.Tier3
namespace ATG
open scoped Classical
open UpperHalfPlane
/-- Joint constructive non-vacuity witnesses exercising Pillars 1, 2, and 3 strictly away from vacuous or zero margins. -/
theorem nonvacuity_atg_challenge_bundle :
    (Nat.Prime 2 ∧ ATG.Geometry.idealCWThreshold 3 = 25 ∧
      ATG.Geometry.idealCWThreshold 4 = 253 ∧ ATG.Geometry.idealCWThreshold 5 = 3121) ∧
    (∃ emb : Fin 4 ↪ UpperHalfPlane, 0 < ATG.Geometry.hypCroftonWidth (Finset.univ.map emb) ∧
      ∀ m : Fin 4, ATG.Geometry.hypCroftonWidth ((Finset.univ.erase m).map emb) * Real.logb 2 (((4 ^ 5 : ℕ) - 1 : ℕ) : ℝ) +
        ATG.Geometry.hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (4 : ℝ) <
        ATG.Geometry.hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 ((4 ^ 5 : ℕ) : ℝ)) ∧
    (∃ (emb : Fin 2 ↪ UpperHalfPlane) (diag : ATG.Tier3.SharedIndexDiagram (Fin 2))
        (Z_int G_int : ATG.Tier2.PlacedTensor ℤ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag)) (η : ℝ),
      let Z : ATG.Tier2.PlacedTensor ℂ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag) :=
        fun idx => (2 : ℂ) ^ (-(1 : ℤ)) * (Z_int idx : ℂ)
      let G : ATG.Tier2.PlacedTensor ℂ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag) :=
        fun idx => (2 : ℂ) ^ 8 * (G_int idx : ℂ)
      let L : ATG.Tier2.PlacedTensor ℂ (Fin 2) (ATG.Tier3.SharedIndexDiagram.bondProfile diag) :=
        fun idx => ATG.Tier3.SharedIndexDiagram.eval diag idx - Z idx - G idx
      0 < η ∧ η ≤ 1 ∧ ATG.Tier3.tensorNorm L < 1 ∧
      (1 : ℝ) / ((1 : ℝ) + (8 : ℝ)) + Real.logb 2 (1 + ATG.Tier3.tensorNorm L) / (((1 : ℝ) + (8 : ℝ)) * Real.logb 2 (2 : ℝ)) ≤ 1 - η ∧
      0 < ATG.Tier3.hypDiagramCroftonCost emb diag - ATG.Geometry.hypCroftonWidth (Finset.univ.map emb) * Real.logb 2 (1 / η)) := by
  sorry

end ATG
