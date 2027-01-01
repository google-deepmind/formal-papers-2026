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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthChord
public import Papers.quantum_learning_and_measurement.PaperAuditFifthDisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tangent estimates for the phase and the visibility
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {T v : ℝ}

theorem exp_lower (hv : 0 < v) :
    ((1 + (7/16)/v)/2)^2 / (31/20) ≤ Real.exp (-(penalty v)) := by
  let w := ((7/16)/v - 1)/2
  have ht : 0 ≤ (1 + (7/16)/v)/2 := by positivity
  have h : (1 + (7/16)/v)/2 ≤ Real.exp w := by
    rw [show (1 + (7/16)/v)/2 = w + 1 by unfold w; ring]
    exact Real.add_one_le_exp w
  rw [show -penalty v = w + w - 7/16 by unfold w penalty; ring, Real.exp_sub,
    Real.exp_add, ← sq]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ht h 2) (Real.exp_pos _) exp_short

theorem sin_lower (ht : 0 < T) (ht' : T ≤ 1) (hv : 0 < v) :
    1467/2000 * T * v * (1 - sineLoss v * T^2) ≤ Real.sin (price T * v / 2) := by
  have hp := price_pos ht ht'
  have hmax : price T * v / 2 ≤ 1467/2000 * T * v := by
    unfold price
    linarith only [show 0 ≤ T^3 * v by positivity]
  have hx : 0 ≤ price T * v / 2 := by positivity
  apply le_trans _ (Real.sin_ge_sub_cube hx)
  have hm := pow_le_pow_left₀ hx hmax 3
  unfold price at hm ⊢
  unfold sineLoss
  linarith only [hm, show 0 ≤ T^3 * v^3 by positivity]

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
