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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthAccumulation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The visibility margin as two sums of nonnegative terms
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


/-- `margin` is given by `1467/2000 * (v + 7/16)^2 * (17/18 - 9/100*v^2) * (v + 8/25 *
((1+7/16)*v-7/16) * (1-v)^2) - 31/25*v^2`. -/
def margin (v : ℝ) :=
  1467/2000 * (v + 7/16)^2 * (17/18 - 9/100*v^2) *
    (v + 8/25 * ((1+7/16)*v-7/16) * (1-v)^2) - 31/25*v^2

private theorem early {v : ℝ} (hx : 0 ≤ 1 - 2 * v) (hy : 0 ≤ 23 * v - 7) :
    0 ≤ margin v := by
  let x := 1 - 2*v
  let y := 23*v - 7
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have h : 9^7 * 2560000000 * margin v =
      1300583506433050 * x^7 +
      2355402962196298 * x^6 * y^1 +
      811554301085394 * x^5 * y^2 +
      124902915751781 * x^4 * y^3 +
      10371724492802 * x^3 * y^4 +
      494293253457 * x^2 * y^5 +
      13509651940 * x^1 * y^6 +
      180735700 * y^7 := by
    unfold margin x y
    ring
  have hp : 0 ≤ 9^7 * 2560000000 * margin v := by rw [h]; positivity
  linarith only [hp]

private theorem late {v : ℝ} (hx : 0 ≤ 1 - v) (hy : 0 ≤ 2 * v - 1) :
    0 ≤ margin v := by
  let x := 1-v
  let y := 2*v-1
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have h : 2560000000 * margin v =
      180735700 * x^7 +
      748082940 * x^6 * y^1 +
      2086441857 * x^5 * y^2 +
      4396354302 * x^4 * y^3 +
      5236535493 * x^3 * y^4 +
      3359205358 * x^2 * y^5 +
      1093435050 * x^1 * y^6 +
      141028150 * y^7 := by
    unfold margin x y
    ring
  have hp : 0 ≤ 2560000000 * margin v := by rw [h]; positivity
  linarith only [hp]

theorem margin_pos {v : ℝ} (hv : 7 / 23 ≤ v) (hv' : v ≤ 1) :
    0 ≤ margin v := by
  rcases le_total v (1/2) with h | h
  · exact early (by linarith) (by linarith)
  · exact late (by linarith) (by linarith)

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
