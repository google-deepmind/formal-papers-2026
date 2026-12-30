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

public import Papers.quantum_learning_and_measurement.StopBridgePrice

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

variable {L : Mat D → ℝ≥0∞} {k c ε η ρ : ℝ}

variable {F : Mat D → Y → ℂ} {Ω : Y → Type} [∀ y, Fintype (Ω y)]

/-- `actualCost` is given by `divergence (squareLaw (F 1)) (squareLaw (F V))`. -/
def actualCost (F : Mat D → Y → ℂ) (V : Mat D) :=
  divergence (squareLaw (F 1)) (squareLaw (F V))

/-- `pathModel` in the companion construction. -/
def pathModel (F : Mat D → Y → ℂ) (N : Y → ℕ) :=
  (∀ V : Mat D, Vᴴ * V = 1 → ∑ y, ‖F V y‖^2 = 1) ∧
  ∃ (Ω : Y → Type) (_ : ∀ y, Fintype (Ω y))
      (c : (y : Y) → Ω y → ℂ) (path : (y : Y) → Ω y → Fin (N y) → D),
    ∀ u : D → ℂ, ∀ y, F (Matrix.diagonal u) y = ∑ s, c y s * ∏ j, u (path y s j)

theorem pathModel.record (hf : pathModel F N) (ha : Balanced A h) :
    PolynomialRecord (F 1) (fun x y z => F (gate (A x) z) y) N h := by
  obtain ⟨hs,Ω,hΩ,C,R,hr⟩ := hf
  let _ := hΩ
  apply path_record C R _ _ ha (hs 1 (by simp)) (fun x _ hz => hs _ (gate_unitary _ hz))
  · intro y
    simpa only [diagonal_one,prod_const_one,mul_one] using (hr (fun _ => 1) y).symm
  intro x y z
  rw [gate,hr]
  simp only [prod_pow_eq_pow_sum]

theorem pathModel.budget (hf : pathModel F N) :
    budgeted (actualCost F) (2 * calls (F 1) N) := by
  intro A h ha
  rw [mul_left_comm,← mul_assoc]
  exact (hf.record ha).actual

theorem calls_nonneg (a : Y → ℂ) (N : Y → ℕ) : 0 ≤ calls a N :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem pathModel.arc (hf : pathModel F N) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : ∀ V, qualifies ε V → ENNReal.ofReal k ≤ actualCost F V) :
    (Fintype.card D:ℝ) * √(1-ε^2) / (π*ε) * k ≤ 2 * calls (F 1) N :=
  hf.budget.arc (mul_nonneg (by norm_num) (calls_nonneg _ _)) hd he he' hl

theorem pathModel.cyclic (hf : pathModel F N) (hd : 3 ≤ Fintype.card D)
    (he : ε ≤ 1) (hl : ∀ V, qualifies ε V → ENNReal.ofReal k ≤ actualCost F V) :
    (Fintype.card D:ℝ) / (3*π) * k ≤ 2 * calls (F 1) N :=
  hf.budget.cyclic (mul_nonneg (by norm_num) (calls_nonneg _ _)) hd he hl

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
