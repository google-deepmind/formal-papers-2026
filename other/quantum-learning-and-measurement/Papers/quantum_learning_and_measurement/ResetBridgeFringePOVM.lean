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

public import Papers.quantum_learning_and_measurement.ResetBridgeFringeMaximum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical two-outcome measurement of an arbitrary quadrature
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}


/-- `bit` is given by `if b then state (conj w) else state (-conj w)`. -/
def bit (w : ℂ) (b : Bool) := if b then state (conj w) else state (-conj w)

lemma bit_positive (hw : ‖w‖ = 1) (b : Bool) : (bit w b).PosSemidef := by
  cases b
  · exact state_psd (show ‖-conj w‖ ≤ 1 by simp [hw])
  · exact state_psd (show ‖conj w‖ ≤ 1 by simp [hw])

lemma bit_normalized (w : ℂ) : ∑ b, bit w b = 1 := by
  rw [Fintype.sum_bool]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [bit,state,correlation,Complex.real_smul]

lemma bit_law (hw : ‖w‖ = 1) (z : ℂ) :
    rp (bit w true) (state z) = (1+(w*z).re)/2 ∧
    rp (bit w false) (state z) = (1-(w*z).re)/2 := by
  constructor
  all_goals
    rw [state_affine (bit_positive hw _).isHermitian]
    norm_num [offset,bit,state,correlation,Complex.real_smul]
    ring

lemma bit_slope (hw : ‖w‖ = 1) (u : ℂ) :
    rp (bit w true) (differential u) = (w*u).re/2 ∧
    rp (bit w false) (differential u) = -(w*u).re/2 := by
  constructor
  all_goals
    rw [state_velocity (bit_positive hw _).isHermitian]
    norm_num [bit,state,correlation,Complex.real_smul]
    ring

lemma plus_minus {x : ℝ} (h : 0 < 1 - x ^ 2) (b : ℝ) :
    (b/2)^2 / ((1+x)/2) + (-b/2)^2 / ((1-x)/2) = b^2 / (1-x^2) := by
  have hp : 0 < 1+x := by nlinarith only [h]
  have hm : 0 < 1-x := by nlinarith only [h]
  rw [show 1-x^2 = (1+x)*(1-x) by ring]
  field_simp
  ring

theorem bit_information (hz : ‖z‖ < 1) (hw : ‖w‖ = 1) (u : ℂ) :
    oneFisher (bit w) (state z) (differential u) = quotient z u w := by
  rw [oneFisher,Fintype.sum_bool,(bit_law hw z).1,(bit_law hw z).2,
    (bit_slope hw u).1,(bit_slope hw u).2]
  exact plus_minus (positive_denominator hz hw) _

theorem maximum (hz : ‖z‖ < 1) (u : ℂ) :
    IsGreatest {a : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (E : Ω → Mat Q),
      (∀ y, (E y).PosSemidef) ∧ (∑ y, E y) = 1 ∧
      oneFisher E (state z) (differential u) = a} (value z u) := by
  constructor
  · obtain ⟨w,hw,he⟩ := (optimum hz u).1
    exact ⟨Bool,inferInstance,bit w,bit_positive hw,bit_normalized _,
      (bit_information hz hw u).trans he⟩
  · rintro _ ⟨_,_,_,he,ht,rfl⟩
    exact measurement_bound hz u he ht

end QuantumLearning.GuardedPhase.Fringe

end

end Papers.quantum_learning_and_measurement
