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

public import Papers.quantum_learning_and_measurement.StopBridgeStack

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

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Prepare
variable [DecidableEq I] {R₀ : I → Matrix (D × E) B ℂ}


theorem extract_push (i : I) (Q : Mat (D × E × I)) (d a : D) (e b : E) :
    push (extract D E i) Q (d,e) (a,b) = Q (d,e,i) (a,b,i) := by
  simp [push,Matrix.mul_apply,extract]

theorem commute (i : I) (J : Mat (D × D)) (Q : Mat (D × E × I)) :
    push (extract D E i) (send J Q) = send J (push (extract D E i) Q) := by
  ext ⟨d,e⟩ ⟨a,b⟩ : 1
  simp only [extract_push,send,of_apply]

omit [DecidableEq C] [DecidableEq B] [DecidableEq E] [Fintype E] in
theorem push_pair (A : Matrix E C ℂ) (V : Matrix C B ℂ) (P : Mat B) :
    push A (push V P) = push (A * V) P := by
  simp only [push,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq B] in
theorem read_stack (M : I → Matrix (D × E) B ℂ) (i : I)
    (J : Mat (D × D)) (P : Mat B) :
    push (extract D E i) (send J (push (stack M) P)) = send J (push (M i) P) := by
  rw [commute,push_pair,extract_stack]

omit [DecidableEq B] in
theorem recover_stack (M : I → Matrix (D × E) B ℂ)
    (J : Mat (D × D)) (P : Mat B) :
    pass (extract D E) (send J (push (stack M) P)) = send J (pass M P) := by
  unfold pass
  simp only [read_stack]
  exact (map_sum (IsLinearMap.mk' _ (linear_send J)) _ _).symm

end Prepare
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
