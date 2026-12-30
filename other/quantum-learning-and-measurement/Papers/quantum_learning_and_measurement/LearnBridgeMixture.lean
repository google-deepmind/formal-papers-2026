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

public import Papers.quantum_learning_and_measurement.LearnBridgeBeta
public import Papers.quantum_learning_and_measurement.LearnBridgeMomentExt

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From a transform identity to equality in distribution

No independence between the row count and the projected word is
required. The mixing weights need not sum to one, allowing an entire
shell of probability zero.
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace QuantumLearning.Block.Learn

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {s x : ℝ} {a b n : ℕ}

variable {J : Type*} [Fintype J] {shape : J → ℕ} {w : J → ℝ}

/-- `betaMix` is given by `∑ j, ENNReal.ofReal (w j) • betaCount (shape j) b`. -/
def betaMix (b : ℕ) (shape : J → ℕ) (w : J → ℝ) :=
  ∑ j, ENNReal.ofReal (w j) • betaCount (shape j) b

theorem betaMix_finite (ha : ∀ j, 0 < shape j) (hb : ∀ j, shape j ≤ b) (w : J → ℝ) :
    IsFiniteMeasure (betaMix b shape w) := by
  constructor
  rw [betaMix, _root_.sum_apply, ENNReal.sum_lt_top]
  intro j _
  have := betaCount_prob (ha j) (hb j)
  rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

theorem betaMix_unit (b : ℕ) (shape : J → ℕ) (w : J → ℝ) :
    OnUnit (betaMix b shape w) := by
  rw [OnUnit, ae_iff, betaMix, _root_.sum_apply]
  apply sum_eq_zero
  intro j _
  have h := betaCount_unit (shape j) b
  rw [OnUnit, ae_iff] at h
  rw [_root_.smul_apply, h, smul_zero]

theorem betaMix_moment (ha : ∀ j, 0 < shape j) (hb : ∀ j, shape j ≤ b)
    (hw : ∀ j, 0 ≤ w j) (n : ℕ) :
    (∫ x, x^n ∂betaMix b shape w) = ∑ j, (rising (shape j) n / rising b n) * w j := by
  have hi (j : J) : Integrable (fun x => x^n) (ENNReal.ofReal (w j) • betaCount (shape j) b) := by
    have := betaCount_prob (ha j) (hb j)
    exact (onUnit_pow (betaCount_unit _ _) n).smul_measure ENNReal.ofReal_ne_top
  rw [betaMix, integral_finsetSum_measure (fun j _ => hi j)]
  apply sum_congr rfl
  intro j _
  rw [integral_smul_measure, betaCount_moment (ha j) (hb j), ENNReal.toReal_ofReal (hw j),
    smul_eq_mul, mul_comm]

theorem beta_identity (hu : OnUnit μ) (hpos : 0 < b) (ha : ∀ j, 0 < shape j)
    (hb : ∀ j, shape j ≤ b) (hw : ∀ j, 0 ≤ w j) (h : TransformIdentity μ b shape w) :
    μ = betaMix b shape w := by
  have := betaMix_finite ha hb w
  exact onUnit_ext hu (betaMix_unit _ _ _) fun n =>
    (mixture_moments hu hpos h n).trans (betaMix_moment ha hb hw n).symm


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
