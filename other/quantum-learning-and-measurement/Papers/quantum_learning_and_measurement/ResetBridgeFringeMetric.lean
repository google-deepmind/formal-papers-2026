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

public import Papers.quantum_learning_and_measurement.GuardedPhaseMeasurement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The real metric of a qubit quadrature
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}


/-- `covariance` is given by `(w * conj g).re - (w*z).re * (g*z).re`. -/
def covariance (z w g : ℂ) :=
  (w * conj g).re - (w*z).re * (g*z).re

/-- `variance` is given by `‖w‖^2 - (w*z).re^2`. -/
def variance (z w : ℂ) := ‖w‖^2 - (w*z).re^2

/-- `correction` is given by `(conj z * u).re / (1-‖z‖^2)`. -/
def correction (z u : ℂ) := (conj z * u).re / (1-‖z‖^2)

/-- `normal` is given by `conj u + (correction z u : ℂ) * conj z`. -/
def normal (z u : ℂ) := conj u + (correction z u : ℂ) * conj z

/-- `value` is given by `‖u‖^2 + (conj z * u).re^2 / (1-‖z‖^2)`. -/
def value (z u : ℂ) := ‖u‖^2 + (conj z * u).re^2 / (1-‖z‖^2)

/-- `quotient` is given by `(w*u).re^2 / (1-(w*z).re^2)`. -/
def quotient (z u w : ℂ) := (w*u).re^2 / (1-(w*z).re^2)

lemma determinant (z w g : ℂ) :
    variance z w * variance z g - (covariance z w g)^2 =
      (1-‖z‖^2) * (w*conj g).im^2 := by
  simp only [variance,covariance,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma variance_self (z w : ℂ) : variance z w = covariance z w w := by
  rw [variance,covariance,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm,sq (w*z).re]

lemma positive_gap (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖^2 := by
  nlinarith only [hz,norm_nonneg z]

lemma positive_denominator (hz : ‖z‖ < 1) (hw : ‖w‖ = 1) :
    0 < 1 - (w*z).re^2 := by
  have hn := Complex.abs_re_le_norm (w*z)
  rw [norm_mul,hw,one_mul] at hn
  nlinarith only [positive_gap hz,pow_le_pow_left₀ (abs_nonneg _) hn 2,sq_abs (w*z).re]

theorem correction_eq (hz : ‖z‖ < 1) (u : ℂ) :
    (normal z u*z).re = correction z u := by
  have hs : (conj u*z).re = (conj z*u).re := by
    simp [Complex.mul_re,mul_comm]
  have he : correction z u * (1-‖z‖^2) = (conj z*u).re :=
    div_mul_cancel₀ _ (positive_gap hz).ne'
  rw [normal,add_mul,Complex.add_re,hs,mul_assoc,mul_comm (conj z) z,Complex.mul_conj,
    Complex.re_ofReal_mul,Complex.ofReal_re,← Complex.sq_norm]
  linarith only [he]

theorem normal_identity (hz : ‖z‖ < 1) (u w : ℂ) :
    covariance z w (normal z u) = (w*u).re := by
  rw [covariance,correction_eq hz,normal,map_add,map_mul,starRingEnd_self_apply,
    starRingEnd_self_apply,Complex.conj_ofReal,mul_add,Complex.add_re,
    mul_left_comm w,Complex.re_ofReal_mul]
  ring

theorem aligned (z u : ℂ) : (normal z u*u).re = value z u := by
  rw [normal,add_mul,mul_assoc,mul_comm (conj u),Complex.mul_conj,Complex.add_re,
    Complex.ofReal_re,Complex.re_ofReal_mul,value,Complex.sq_norm u,correction,
    div_mul_eq_mul_div,← sq]

theorem weighted (hz : ‖z‖ < 1) (u : ℂ) :
    variance z (normal z u) = value z u := by
  rw [variance_self,normal_identity hz,aligned]

end QuantumLearning.GuardedPhase.Fringe

end

end Papers.quantum_learning_and_measurement
