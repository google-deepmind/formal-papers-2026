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

public import Papers.quantum_learning_and_measurement.StopBridgeLogConstant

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

variable {B : Bool → Mat (Slots n D)} {P Q : Bool → ℝ}

/-- `ordinary` is given by `2 ≤ Fintype.card D ∧ 0 < ε ∧ ε ≤ 1 ∧ (ε ≤ 1/2 ∨ 3 ≤ Fintype.card D)`.
-/
def ordinary (D : Type) [Fintype D] (ε : ℝ) :=
  2 ≤ Fintype.card D ∧ 0 < ε ∧ ε ≤ 1 ∧ (ε ≤ 1/2 ∨ 3 ≤ Fintype.card D)

theorem budgeted.price (hu : budgeted L c) (hc : 0 ≤ c) (ho : ordinary D ε)
    (hk : 0 ≤ k) (hl : ∀ V, qualifies ε V → ENNReal.ofReal k ≤ L V) :
    (Fintype.card D:ℝ) / (6*π*ε) * k ≤ c := by
  have hh (v : ℝ) (hv : 1/(6*π*ε) ≤ v) :
      (Fintype.card D:ℝ) / (6*π*ε) * k ≤ Fintype.card D * v * k := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hk
  by_cases he : ε ≤ 1/2
  · refine (hh _ (arc_factor ho.2.1 he)).trans ?_
    rw [← mul_div_assoc]
    exact hu.arc hc ho.1 ho.2.1 ho.2.2.1 hl
  refine (hh _ (cyclic_factor (le_of_not_ge he))).trans ?_
  rw [← div_eq_mul_one_div]
  exact hu.cyclic hc (ho.2.2.2.resolve_left he) ho.2.2.1 hl

theorem covered.price (hs : covered H ε ρ) (ht : JointTester H)
    (ho : ordinary D ε) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    (Fintype.card D:ℝ) / (6*π*ε) * log (1/ρ) ≤ n :=
  (joint_budgeted ht).price (by positivity) ho
    (log_nonneg ((one_le_div hr).mpr hr')) (hs.cost_bound hr)

theorem confidence.exact (hc : confidence B ε η) (ht : JointTester B)
    (hn : law B 1 true = 1) (ho : ordinary D ε) (he : 0 < η) (he' : η ≤ 1) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 12 * π * n := by
  have hh := (hc.perfect ht hn).price ht ho (sqrt_pos.mpr he) (sqrt_le_one.mpr he')
  rw [perfect_log he.le]
  have hp := ho.2.1
  field_simp at hh ⊢
  linarith

theorem confidence.bilateral (hc : confidence B ε η) (ht : JointTester B)
    (hn : law B 1 false ≤ η) (ho : ordinary D ε) (he : 0 < η) (he' : η ≤ 1 / 3) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 192 * π * n := by
  have he2 : η ≤ 1/2 := by linarith
  have hr := radius_pos he he2
  have hu : radius η ≤ 1 := le_of_pow_le_pow_left₀ (by norm_num : 32 ≠ 0)
    (by norm_num) (by rw [one_pow]; exact (radius_pow he he').trans (by linarith))
  have hh := (hc.two ht he he2 hn).price ht ho hr hu
  have hp := ho.2.1
  refine (mul_le_mul_of_nonneg_left (radius_log he he') (by positivity :
    (0:ℝ) ≤ (Fintype.card D:ℝ) / ε)).trans ?_
  field_simp at hh ⊢
  linarith

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
