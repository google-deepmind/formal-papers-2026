/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeProductPlug

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

namespace Product
open QuantumLearning.StopBridge
variable {J : Mat (D × D)} {X₀ : Mat B} {G₀ : Mat C} {D₀ E₀ : Type}
  {W₀ : Matrix C B ℂ} {u₀ : Col B} {R : ℕ → Mat (D × D)}


/-- `route` is given by `(back ((1:Mat (Slots n D)) ⊗ₖ plug W) H).submatrix (regroup n D B).symm
(regroup n D B).symm`. -/
def route (W : Matrix (D × E) B ℂ) (H : Mat (Slots n D × D × E)) :
    Mat (Slots (n+1) D × B) :=
  (back ((1:Mat (Slots n D)) ⊗ₖ plug W) H).submatrix
    (regroup n D B).symm (regroup n D B).symm

omit [DecidableEq B] [Fintype B] [DecidableEq E] in
theorem route_psd (W : Matrix (D × E) B ℂ) {H : Mat (Slots n D × D × E)}
    (hh : H.PosSemidef) : (route W H).PosSemidef :=
  (back_psd _ hh).submatrix _

omit [DecidableEq B] [DecidableEq E] in
theorem route_trace (W : Matrix (D × E) B ℂ) (H : Mat (Slots n D × D × E))
    (R : ℕ → Mat (D × D)) (P : Mat B) :
    (route W H * (product (n+1) R ⊗ₖ P)).trace =
      (H * (product n (skip 1 R) ⊗ₖ send (R 0) (push W P))).trace := by
  rw [← Dyadic.trace_pair (regroup n D B),regroup_eq,route,submatrix_submatrix]
  simp only [Equiv.symm_comp_self,submatrix_id_id,back_right,plug_eq]

/-- `row` is given by `Matrix.of fun _ j => M y j.2`. -/
def row (D : Type) (M : Matrix Y B ℂ) (y : Y) : Matrix Unit (Slots 0 D × B) ℂ :=
  Matrix.of fun _ j => M y j.2

/-- `detect` is given by `back (row D M y) 1`. -/
def detect (D : Type) (M : Matrix Y B ℂ) (y : Y) : Mat (Slots 0 D × B) :=
  back (row D M y) 1

omit [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype Y] in
theorem detect_psd (D : Type) (M : Matrix Y B ℂ) (y : Y) :
    (detect D M y).PosSemidef := back_psd _ PosSemidef.one

omit [DecidableEq B] [DecidableEq D] [Fintype Y] in
theorem detect_trace (M : Matrix Y B ℂ) (R : ℕ → Mat (D × D)) (P : Mat B) (y : Y) :
    (detect D M y * (product 0 R ⊗ₖ P)).trace = push M P y y := by
  rw [detect,back_trace,Matrix.one_mul]
  simp [trace,diag_apply,push,row,product,tensor,Matrix.mul_apply,Fintype.sum_prod_type]

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
