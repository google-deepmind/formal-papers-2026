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

public import Papers.quantum_learning_and_measurement.ResetBridgeTangentRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Characterization by the derivative of the limiting square root
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


/-- `phi` is given by `Real.sqrt (2+x+2*Real.sqrt x)`. -/
def phi (x : ℝ) := Real.sqrt (2+x+2*Real.sqrt x)

lemma phi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < phi x := by
  unfold phi
  positivity

lemma phi_squared {x : ℝ} (hx : 0 ≤ x) : (phi x)^2 = 2+x+2*Real.sqrt x :=
  Real.sq_sqrt (by positivity)

theorem derivative {x : ℝ} (hx : 0 < x) :
    deriv phi x = (1 + 1/Real.sqrt x)/(2*phi x) := by
  have hh := ((hasDerivAt_id' x).const_add 2).add
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)
  have hs := hh.sqrt (by dsimp; positivity)
  have he : (1+2*(1/(2*Real.sqrt x)))/(2*phi x) = (1+1/Real.sqrt x)/(2*phi x) := by
    field_simp
  exact hs.deriv.trans he

lemma optimum_pos : 0 < optimum := zero_lt_one.trans optimum_range.1

lemma phi_at : phi optimum = (root^2+3*root+4)/4 := by
  have h := phi_squared optimum_pos.le
  rw [optimum,Real.sqrt_sq root_pos.le] at h
  have he := equation
  unfold polynomial at he
  have hh : (phi optimum)^2 = ((root^2+3*root+4)/4)^2 := by
    rw [optimum]
    linarith only [h,he]
  have hr := root_pos
  exact (sq_eq_sq₀ (phi_pos optimum_pos.le).le (by positivity)).mp hh

theorem derivative_at : deriv phi optimum = gradient := by
  rw [derivative optimum_pos,phi_at,optimum,Real.sqrt_sq root_pos.le,gradient]
  have hr := root_pos
  field_simp
  ring

theorem tangent_condition : phi optimum - optimum*deriv phi optimum = 2 := by
  rw [derivative_at,phi_at,optimum,gradient]
  have hr := root_pos
  have h := equation
  unfold polynomial at h
  field_simp
  linarith only [h]

theorem unique_tangent {x : ℝ} (hx : 1 < x) (h : phi x - x * deriv phi x = 2) :
    x = optimum := by
  have h₀ := zero_lt_one.trans hx
  have hp := phi_pos h₀.le
  have hy := Real.one_le_sqrt.mpr hx.le
  have hy' := Real.sqrt_pos.mpr h₀
  have hsq := Real.sq_sqrt h₀.le
  have he := phi_squared h₀.le
  rw [derivative h₀] at h
  have h₁ : x + Real.sqrt x = 2*phi x*(phi x-2) := by
    have ht : x*(1+1/Real.sqrt x) = x + Real.sqrt x := by
      field_simp
      linarith only [hsq]
    rw [← mul_div_assoc] at h
    rw [ht] at h
    linarith only [(div_eq_iff (show 2*phi x ≠ 0 by positivity)).mp
      (show (x+Real.sqrt x)/(2*phi x) = phi x-2 by linarith only [h])]
  have hh : (Real.sqrt x)^2 + 3*Real.sqrt x + 4 = 4*phi x := by
    linarith only [hsq,he,h₁]
  have hh' : polynomial (Real.sqrt x) = 0 := by
    unfold polynomial
    linarith only [congrArg (fun y => y^2) hh,he,hsq]
  rw [← hsq,unique hy hh',optimum]

end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
