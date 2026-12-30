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

public import Papers.quantum_learning_and_measurement.StopBridgeCubature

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
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]


omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem linear_send (J : Mat (D × D)) :
    IsLinearMap ℝ (fun Q : Mat (D × E) => send J Q) := by
  constructor
  · intro P Q
    ext i j
    simp [send,mul_add,sum_add_distrib]
  · intro r P
    ext i j
    simp only [send,of_apply,Matrix.smul_apply,mul_smul_comm,Finset.smul_sum]

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem linear_choi (Q : Mat (D × E)) : IsLinearMap ℝ (fun J => send J Q) := by
  constructor
  · intro J K
    ext i j
    simp [send,add_mul,sum_add_distrib]
  · intro r J
    ext i j
    simp only [send,of_apply,Matrix.smul_apply,smul_mul_assoc,Finset.smul_sum]

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem linear_push (A : Matrix C B ℂ) : IsLinearMap ℝ (push A) := by
  constructor
  · intro P Q
    simp [push,Matrix.mul_add,Matrix.add_mul]
  · intro r P
    simp [push,Matrix.mul_smul,Matrix.smul_mul]

omit [DecidableEq B] in
theorem linear_mass : IsLinearMap ℝ (fun P : Mat B => P.trace.re) := by
  constructor <;> intros <;> simp

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
