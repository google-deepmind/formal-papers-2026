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

public import Papers.quantum_learning_and_measurement.OrderRelabel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Preserving all outcome probabilities, including their complex trace convention
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


theorem state_turn (x y z : ℂ) : rotate (state3 x y z) = state3 z x y := by
  ext i j
  obtain ⟨a,b,c,_⟩ := bits i
  obtain ⟨d,e,f,_⟩ := bits j
  simp only [rotate,state3,Matrix.of_apply,submatrix_apply,a,b,c,d,e,f]
  ring

theorem state_swap (x y z : ℂ) : exchange (state3 x y z) = state3 y x z := by
  ext i j
  obtain ⟨_,_,_,a,b,c,_⟩ := bits i
  obtain ⟨_,_,_,d,e,f,_⟩ := bits j
  simp only [exchange,state3,Matrix.of_apply,submatrix_apply,a,b,c,d,e,f]
  ring

theorem state_flip (x y z : ℂ) : reflect (state3 x y z) = state3 x y z := by
  ext i j
  obtain ⟨_,_,_,_,_,_,a,b,c,_⟩ := bits i
  obtain ⟨_,_,_,_,_,_,d,e,f,_⟩ := bits j
  simp only [reflect,state3,Matrix.of_apply,submatrix_apply,transpose_apply,
    a,b,c,d,e,f,← on_support,reverse_code]

/-- `eval3` is given by `(F*state3 x y z).trace`. -/
def eval3 (F : CM) (x y z : ℂ) := (F*state3 x y z).trace

theorem normal_iff (F : CM) : Normal F ↔ ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
    eval3 F x y z = 1 := by simp only [Normal,eval3,ev_trace]

theorem eval_turn (F : CM) (x y z : ℂ) : eval3 (rotate F) x y z = eval3 F y z x := by
  rw [eval3,eval3,← state_turn y z x]
  exact trace_permute F _ cycleIx

theorem eval_swap (F : CM) (x y z : ℂ) : eval3 (exchange F) x y z = eval3 F y x z := by
  rw [eval3,eval3,← state_swap y x z]
  exact trace_permute F _ swapIx

theorem eval_flip (F : CM) (x y z : ℂ) : eval3 (reflect F) x y z = eval3 F x y z := by
  unfold eval3
  simpa only [state_flip] using trace_reflect F (state3 x y z)

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
