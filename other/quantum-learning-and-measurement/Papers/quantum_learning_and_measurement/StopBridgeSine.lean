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

public import Papers.quantum_learning_and_measurement.StopBridgeSide

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Sine
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : E →L[ℝ] ℝ)

/-- `Q` is given by `(1 + (if y then 1 else -1) * Real.sin (a x)) / 2`. -/
def Q (y : Bool) (x : E) := (1 + (if y then 1 else -1) * Real.sin (a x)) / 2
/-- `D` is given by `((if y then 1 else -1) / 2 : ℝ) • a`. -/
def D (y : Bool) := ((if y then 1 else -1) / 2 : ℝ) • a

theorem derivative (y : Bool) (v : E) : HasDerivAt (line v (Q a y)) (D a y v) 0 := by
  have ht := (((((hasDerivAt_id' (0 : ℝ)).mul_const (a v)).sin).const_mul
    (if y then (1 : ℝ) else -1)).const_add 1).div_const 2
  simp only [zero_mul,one_mul,Real.cos_zero] at ht
  have he : line v (Q a y) =
      fun t : ℝ => (1 + (if y then 1 else -1) * Real.sin (t * a v)) / 2 := by
    ext t
    simp only [line,Q,map_smul,smul_eq_mul]
  rw [he]
  exact ht.congr_deriv (by change _ = ((if y then 1 else -1)/2) * a v; ring)

theorem law : Law (Q a) := by
  constructor
  · intro v
    refine ⟨fun y t => ?_,fun y => (derivative a y v).differentiableAt⟩
    change 0 ≤ Q a y (t • v)
    cases y <;> simp only [Q, Bool.false_eq_true, ite_false, ite_true] <;>
      linarith [Real.neg_one_le_sin (a (t • v)), Real.sin_le_one (a (t • v))]
  · intro x
    simp [Q]
    ring

/-- `reference` has type `Reference E Bool` in the companion construction. -/
def reference : Reference E Bool where
  Q := Q a
  D := D a
  law := law a
  slope := derivative a

theorem info (v : E) : (reference a).info v = a v ^ 2 := by
  rw [Reference.info,Reference.form,Fintype.sum_bool]
  change ((1 : ℝ)/2 * a v) * (1/2 * a v) / Q a true 0 +
    ((-1 : ℝ)/2 * a v) * (-1/2 * a v) / Q a false 0 = _
  simp [Q]
  ring

theorem blind {a : (ℝ × E) →L[ℝ] ℝ} (ha : a (1, 0) = 0) : (reference a).Blind := by
  intro y
  change ((if y then 1 else -1) / 2 : ℝ) * a (1,0) = 0
  rw [ha,mul_zero]

end Sine
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
