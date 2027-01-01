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

public import Papers.quantum_learning_and_measurement.StopBridgeLifetimeTrim
public import Papers.quantum_learning_and_measurement.StopBridgeDyadTensor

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


/-- `back` is given by `Wᴴ * H * W`. -/
def back (W : Matrix C B ℂ) (H : Mat C) := Wᴴ * H * W

omit [DecidableEq B] [DecidableEq C] [Fintype B] in
theorem back_psd (W : Matrix C B ℂ) (h : G₀.PosSemidef) : (back W G₀).PosSemidef :=
  h.conjTranspose_mul_mul_same W

omit [DecidableEq B] [DecidableEq C] in
theorem back_trace (W : Matrix C B ℂ) (G : Mat C) (P : Mat B) :
    (back W G * P).trace = (G * push W P).trace := by
  rw [back,push,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm Wᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem push_right (H : Mat E) (W : Matrix C B ℂ) (P : Mat B) :
    push ((1:Mat E) ⊗ₖ W) (H ⊗ₖ P) = H ⊗ₖ push W P := by
  rw [push,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

omit [DecidableEq B] [DecidableEq C] in
theorem back_right (H : Mat E) (W : Matrix C B ℂ) (P : Mat B) (G : Mat (E × C)) :
    (back ((1:Mat E) ⊗ₖ W) G * (H ⊗ₖ P)).trace =
      (G * (H ⊗ₖ push W P)).trace := by
  rw [back_trace,push_right]

/-- `transfer` is given by `Matrix.of fun i j => if i.1 = j then a i.2 () else 0`. -/
def transfer (a : Col B) (E : Type) [DecidableEq E] : Matrix (E × B) E ℂ :=
  Matrix.of fun i j => if i.1 = j then a i.2 () else 0

omit [Fintype B] [DecidableEq B] in
theorem transfer_input (a : Col B) (H : Mat E) :
    push (transfer a E) H = H ⊗ₖ project a := by
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  simp [push,transfer,project,Matrix.mul_apply,ite_mul,mul_ite]
  ring

omit [DecidableEq B] in
theorem transfer_trace (a : Col B) (G : Mat (E × B)) (H : Mat E) :
    (back (transfer a E) G * H).trace = (G * (H ⊗ₖ project a)).trace := by
  rw [back_trace,transfer_input]

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
