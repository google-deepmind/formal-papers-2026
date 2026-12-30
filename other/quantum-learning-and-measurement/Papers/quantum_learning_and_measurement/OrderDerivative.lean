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

public import Papers.quantum_learning_and_measurement.OrderHarmonic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality of the full record implies equality of the computed Fisher information
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology
variable {Ω : Type} {E D : Ω → CM}

theorem phase_entry (i j : Ix) :
    HasDerivAt (fun x : ℝ => state3 (phasePath x) (phasePath x) (phasePath x) i j)
      (phaseDerivative i j) 0 := by
  simp_rw [product_phase]
  have h := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).mul_const
    ((weight i:ℂ)-weight j)).cexp.const_mul (phaseState i j)
  convert h using 1
  rw [phaseDerivative, Matrix.smul_apply,smul_eq_mul,toC_apply,← phase_commutator,
    Matrix.sub_apply,diagonal_mul,mul_diagonal,phaseState,toC_apply]
  simp
  ring

theorem probability_derivative (F : CM) :
    HasDerivAt (fun x : ℝ => eval3 F (phasePath x) (phasePath x) (phasePath x))
      ((F*phaseDerivative).trace) 0 := by
  simp only [eval3,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (phase_entry j i).const_mul (F i j)

theorem simulation_fisher [Fintype Ω] (h : Simulates E D) :
    oneFisher D phaseState phaseDerivative = oneFisher E phaseState phaseDerivative := by
  apply Finset.sum_congr rfl
  intro i _
  have h₀ := h i (phasePath 0)
  rw [eval3,eval3,phase_origin] at h₀
  have h₁ := probability_derivative (D i)
  simp_rw [h i] at h₁
  have h₂ := h₁.unique (probability_derivative (E i))
  simp only [rp,h₀,h₂]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
