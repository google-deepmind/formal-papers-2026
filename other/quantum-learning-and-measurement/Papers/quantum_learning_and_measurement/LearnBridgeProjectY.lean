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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinSampling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two Y measurement amplitudes and their exact normalization
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- `y` is given by `halfRoot • (v.fst + (if sign then -Complex.I else Complex.I) • v.snd)`. -/
def y (sign : Bool) (v : Q E) :=
  halfRoot • (v.fst + (if sign then -Complex.I else Complex.I) • v.snd)

omit [CompleteSpace E] in
theorem y_plus (v : Q E) (D : Op E) :
    expect (y true v) D =
      (2:ℂ)⁻¹ * (expect v.fst D + expect v.snd D + expect v (Y * lift D)) := by
  simp only [expect_apply, y, ite_true, map_smul, map_add, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, map_neg, Complex.conj_I, show conj halfRoot = halfRoot from
      halfRoot_real, inner_apply, op_mul, fst_Y, snd_Y, lift_diag, fst_diag, snd_diag]
  ring_nf
  rw [show halfRoot^2 = (2:ℂ)⁻¹ by rw [sq,halfRoot_sq],Complex.I_sq]
  ring

omit [CompleteSpace E] in
theorem y_minus (v : Q E) (D : Op E) :
    expect (y false v) D =
      (2:ℂ)⁻¹ * (expect v.fst D + expect v.snd D - expect v (Y * lift D)) := by
  simp only [expect_apply, y, Bool.false_eq_true, ite_false, map_smul, map_add, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, Complex.conj_I,
    show conj halfRoot = halfRoot from halfRoot_real, inner_apply, op_mul, fst_Y, snd_Y,
    lift_diag, fst_diag, snd_diag]
  ring_nf
  rw [show halfRoot^2 = (2:ℂ)⁻¹ by rw [sq,halfRoot_sq],Complex.I_sq]
  ring

omit [CompleteSpace E] in
theorem y_normalized (v : Q E) : ‖y true v‖^2 + ‖y false v‖^2 = ‖v‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have he : expect (y true v) 1 + expect (y false v) 1 = expect v.fst 1 + expect v.snd 1 := by
    rw [y_plus,y_minus]
    ring
  simp only [expect_one] at he
  exact_mod_cast he

omit [CompleteSpace E] in
theorem y_signed_expect (v : Q E) (D : Op E) :
    expect (y true v) D - expect (y false v) D = expect v (Y * lift D) := by
  rw [y_plus,y_minus]
  ring


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
