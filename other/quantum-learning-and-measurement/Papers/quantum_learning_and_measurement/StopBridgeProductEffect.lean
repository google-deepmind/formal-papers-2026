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

public import Papers.quantum_learning_and_measurement.StopBridgeProductTest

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

variable {B' Y' : I → Type} [∀ i, Fintype (B' i)] [∀ i, DecidableEq (B' i)]
  [∀ i, Fintype (Y' i)] {R' : ∀ i, Matrix (B' i) B ℂ} {G' : ∀ i, Flow D (B' i) (Y' i)}
  {F' : Flow D (D × E) Y} {M' : Matrix Y B ℂ}


/-- `binary` is given by `∑ y, (if i then T y else 1-T y) • H y`. -/
def binary (H : Y → Mat (Slots n D)) (T : Y → ℝ) (i : Bool) :=
  ∑ y, (if i then T y else 1-T y) • H y

omit [Fintype D] [DecidableEq D] in
theorem binary_sum (H : Y → Mat (Slots n D)) (T : Y → ℝ) :
    (∑ i, binary H T i) = ∑ y, H y := by
  rw [Fintype.sum_bool,binary,binary,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [← add_smul]

theorem binary_test (h : JointTester H) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    JointTester (binary H T) := by
  refine ⟨fun i => posSemidef_sum _ fun y _ => (h.positive y).smul ?_,?_⟩
  · cases i
    · exact sub_nonneg.mpr (ht y).2
    exact (ht y).1
  intro C hc
  rw [binary_sum]
  exact h.normalized C hc

omit [DecidableEq D] in
theorem binary_eval (H : Y → Mat (Slots n D)) (T : Y → ℝ) (J : Mat (D × D)) :
    rp (binary H T true) (copies n J) =
      accept (fun y => rp (H y) (copies n J)) T := by
  rw [binary,rp_comm,Finite.rp_sum_right,accept]
  refine sum_congr rfl fun y _ => ?_
  rw [rp_smul,rp_comm,mul_comm]
  rfl

theorem adaptive_effect (hu : Adaptive D cap S U) (hl : ∀ y, U.length y = n)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ H : Bool → Mat (Slots n D), JointTester H ∧
      ∀ J, Channel J → rp (H true) (copies n J) = accept (U.output J) T := by
  obtain ⟨H,h,he⟩ := adaptive_test hu hl
  refine ⟨binary H T,binary_test h ht,fun J hJ => ?_⟩
  rw [binary_eval,show (fun y => rp (H y) (copies n J)) = U.output J from funext (he J hJ)]

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
