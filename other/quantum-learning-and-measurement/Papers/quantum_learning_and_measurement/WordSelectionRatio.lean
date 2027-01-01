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

public import Papers.quantum_learning_and_measurement.WordSelectionBisection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ratio approximation at unknown signal strength
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {A : Type*}

variable {α x y : ℝ} (P : Scheme A) {s : ℕ}

theorem Scheme.solve (hα : α ∈ Icc (0 : ℝ) 1) (hy : 0 ≤ y)
    (hs : 1 + P.cost (P.ask 0) ≤ factor s)
    (ho : ∀ q : ℝ, 0 ≤ q → α * (x - q*y) ≤ P.x (P.ask q) - q * P.cost (P.ask q)) :
    0 ≤ P.ratio (P.result s) ∧ 128 / 129 * (α * (x / (1+y))) ≤ P.ratio (P.result s) := by
  have start : 0 ≤ P.ratio (P.ask 0) := div_nonneg P.start (P.denom _).le
  have hpos : 0 < 1 + y := by positivity
  have budget : P.x (P.ask 0) ≤ factor s * P.ratio (P.ask 0) := by
    calc
      _ = (1 + P.cost (P.ask 0)) * P.ratio (P.ask 0) := by
        rw [Scheme.ratio, mul_div_cancel₀ _ (P.denom _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hs start
  apply P.retain _ _ _ start
  · refine le_trans ?_ budget
    have hv := ho 0 le_rfl
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith [mul_nonneg P.start hy]
  · intro q hq hr
    rw [← mul_div_assoc, le_div_iff₀ hpos] at hr
    apply (P.test _ _).mpr
    refine le_trans ?_ (ho q hq)
    linarith [mul_le_mul_of_nonneg_right hα.2 (mul_nonneg hq hy)]

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
