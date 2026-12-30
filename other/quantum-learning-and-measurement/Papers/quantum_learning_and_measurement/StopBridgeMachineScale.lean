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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineSummary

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}

variable {H₀ H₁ : Type} {r₁ : Meter} {slots₀ : H₀ → Meter} {g₁ : Gate D H₀ r₁ slots₀}
  {M₀ : Graph D} {h₀ : M₀.H} {V₀ : Value D}

namespace Graph
variable {M : Graph D} {g : Gate D M.H r₁ M.slots} {N : X₁ → Graph D}


omit [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem push_smul (c : ℝ) (V : Matrix C B ℂ) (P : Mat B) :
    push V (c • P) = c • push V P := by
  rw [push,Matrix.mul_smul,Matrix.smul_mul,push]

omit [DecidableEq D] [Fintype E] [DecidableEq E] in
theorem send_smul (c : ℝ) (J : Mat (D × D)) (P : Mat (D × E)) :
    send J (c • P) = c • send J P := by
  ext i j
  simp only [send,of_apply,Matrix.smul_apply,smul_sum,mul_smul_comm]

theorem eval_smul (M : Graph D) (n : ℕ) (h : M.H) (c : ℝ)
    (P : Mat (M.slots h).cell.X) (J : Mat (D × D)) (b : Bool) :
    M.eval n h (c • P) J b = c • M.eval n h P J b := by
  induction n generalizing h with
  | zero =>
    rw [first,first,smul_sum]
    apply sum_congr rfl
    intro x _
    rw [initial,initial,push_smul,trace_smul,Complex.smul_re,smul_assoc]
  | succ n ih =>
    rw [step,step,smul_sum]
    apply sum_congr rfl
    intro x _
    simp only [future,push_smul,send_smul,trace_smul,Complex.smul_re,smul_assoc]
    split
    · rw [smul_add,smul_sum]
      exact congrArg (· + _) (sum_congr rfl fun y _ => ih _ _)
    rfl

theorem scalar_unit {P : Mat Unit} (hp : P.PosSemidef) :
    P = P.trace.re • project (1:Col Unit) := by
  have hu := trace_re_eq PosSemidef.one hp
  rw [rp_one_left,one_mul] at hu
  ext i j
  cases i
  cases j
  simpa [project,trace] using hu.symm

end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
