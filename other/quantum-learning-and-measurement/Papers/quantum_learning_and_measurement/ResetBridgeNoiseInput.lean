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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseClipping

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The physical qubit preparations with opposite population imbalances
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


/-- `ground` is given by `√((1+b)/2)`. -/
def ground (b : ℝ) := √((1+b)/2)
/-- `excited` is given by `√((1-b)/2)`. -/
def excited (b : ℝ) := √((1-b)/2)
/-- `left` is given by `![ground b,excited b]`. -/
def left (b : ℝ) : Q → ℂ := ![ground b,excited b]
/-- `right` is given by `![excited b,ground b]`. -/
def right (b : ℝ) : Q → ℂ := ![excited b,ground b]

theorem ground_sq (hb : b ∈ Set.Icc (0 : ℝ) 1) : ground b^2 = (1+b)/2 :=
  Real.sq_sqrt (by linarith only [hb.1])

theorem excited_sq (hb : b ∈ Set.Icc (0 : ℝ) 1) : excited b^2 = (1-b)/2 :=
  Real.sq_sqrt (by linarith only [hb.2])

theorem populations (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ‖left b 1‖^2 = (1-b)/2 ∧ ‖right b 1‖^2 = (1+b)/2 := by
  simp [left,right,Complex.norm_real,Real.norm_eq_abs,ground_sq hb,excited_sq hb]

theorem nonnegative (b : ℝ) (i : Q) :
    0 ≤ left b i ∧ 0 ≤ right b i := by
  have hg : 0 ≤ ground b := Real.sqrt_nonneg _
  have he : 0 ≤ excited b := Real.sqrt_nonneg _
  fin_cases i <;> simp [left,right,Complex.zero_le_real,hg,he]

theorem normalized (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    star (left b) ⬝ᵥ left b = 1 ∧ star (right b) ⬝ᵥ right b = 1 := by
  have h : ground b ^ 2 + excited b ^ 2 = 1 := by rw [ground_sq hb,excited_sq hb];ring
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  constructor
  · simpa [dotProduct, Fin.sum_univ_two, left, ← sq] using hc
  · simpa [dotProduct, Fin.sum_univ_two, right, ← sq] using (add_comm _ _).trans hc

theorem basis_inputs : left 1 = ![1,0] ∧ right 1 = ![0,1] := by
  norm_num [left,right,ground,excited]

theorem short_inputs (hv : Valid v) (hm : 0 < m) (hq : m * loss v ≤ 1) :
    left (strength m v) = ![1,0] ∧ right (strength m v) = ![0,1] := by
  have hu : useLoss m v = loss v :=
    min_eq_left ((le_div_iff₀ (by positivity : 0 < (m:ℝ))).mpr ((mul_comm _ _).trans_le hq))
  rw [strength_one hv hm hu]
  exact basis_inputs

end Encoder
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
