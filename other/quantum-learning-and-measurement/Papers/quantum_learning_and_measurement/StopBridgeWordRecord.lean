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

public import Papers.quantum_learning_and_measurement.StopBridgeForwardArray

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {Ω : Y → Type} [∀ y, Fintype (Ω y)]

theorem word_record (c : (y : Y) → Ω y → ℂ) (e : (y : Y) → X → Ω y → ℕ)
    (ha : ∀ y, ∑ s, c y s = a₀ y)
    (hb : ∀ x y, b₀ x y = arcValue (c y) (e y) x)
    (he : ∀ y s, ∑ x, e y x s = h * N y)
    (hn : ∑ y, ‖a₀ y‖ ^ 2 = 1)
    (hs : ∀ x z, ‖z‖ = 1 → ∑ y, ‖b₀ x y z‖ ^ 2 = 1) :
    PolynomialRecord a₀ b₀ N h := by
  refine ⟨hn,hs,?_,?_,?_⟩
  · intro x y
    simp only [hb,arcValue,one_pow,mul_one,ha]
  · intro x y z _
    rw [hb]
    unfold arcValue
    fun_prop
  intro y
  simp only [hb,(arc_derivative ..).deriv,one_pow,mul_one]
  rw [sum_comm]
  simp only [← Finset.mul_sum,← Nat.cast_sum,he,Nat.cast_mul,← Finset.sum_mul,ha]
  ring

omit [Fintype D] [DecidableEq D] in
theorem path_record (c : (y : Y) → Ω y → ℂ)
    (path : (y : Y) → Ω y → Fin (N y) → D)
    (ha : ∀ y, ∑ s, c y s = a₀ y)
    (hb : ∀ x y z, b₀ x y z = ∑ s, c y s * z ^ (∑ i, A x (path y s i)))
    (he : Balanced A h) (hn : ∑ y, ‖a₀ y‖ ^ 2 = 1)
    (hs : ∀ x z, ‖z‖ = 1 → ∑ y, ‖b₀ x y z‖ ^ 2 = 1) :
    PolynomialRecord a₀ b₀ N h := by
  apply word_record c (fun y x s => ∑ i, A x (path y s i))
    ha (fun x y => funext (hb x y)) _ hn hs
  intro y s
  rw [sum_comm]
  simp only [he _,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm (N y)]

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
