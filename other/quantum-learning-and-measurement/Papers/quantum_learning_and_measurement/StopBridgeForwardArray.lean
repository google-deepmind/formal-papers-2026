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

public import Papers.quantum_learning_and_measurement.StopBridgeActual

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

/-- `Balanced` is given by `∀ j, ∑ x, A x j = h`. -/
def Balanced (A : X → D → ℕ) (h : ℕ) := ∀ j, ∑ x, A x j = h

/-- `gate` is given by `Matrix.diagonal (fun j => z ^ a j)`. -/
def gate (a : D → ℕ) (z : ℂ) : Mat D := Matrix.diagonal (fun j => z ^ a j)

/-- `exposure` is given by `∑ i, A x (s i).1`. -/
def exposure (n : ℕ) (A : X → D → ℕ) (x : X) (s : Slots n D) :=
  ∑ i, A x (s i).1

omit [Fintype D] in
theorem gate_values (a : D → ℕ) (z : ℂ) (i j : D) :
    gate a z i j = if i = j then z ^ a i else 0 := diagonal_apply _ _ _

omit [Fintype D] in
theorem gate_one (a : D → ℕ) : gate a 1 = 1 := by simp [gate]

theorem gate_unitary (a : D → ℕ) (hz : ‖z‖ = 1) : (gate a z)ᴴ * gate a z = 1 := by
  have hd : (gate a z)ᴴ = Matrix.diagonal (fun i => conj (z^a i)) := by
    ext i j
    by_cases h : i = j
    · simp [gate_values,h]
    simp [gate_values,h,Ne.symm h]
  rw [hd,gate,diagonal_mul_diagonal]
  simp only [Complex.conj_mul',norm_pow,hz,one_pow,Complex.ofReal_one,diagonal_one]

omit [DecidableEq D] [Fintype D] in
theorem Balanced.total (ha : Balanced A h) (s : Slots n D) :
    ∑ x, exposure n A x s = h * n := by
  unfold exposure
  rw [sum_comm]
  simp only [ha _,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n]

omit [Fintype D] [Fintype X] in
theorem gate_product (s : Slots n D) (A : X → D → ℕ) (x : X) (z : ℂ) :
    productKet n (gate (A x) z) s =
      productKet n (1:Mat D) s * z ^ exposure n A x s := by
  rw [exposure,← prod_pow_eq_pow_sum,productKet,productKet,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [choiKet,gate_values,Matrix.one_apply]
  split <;> simp

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
