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

public import Papers.quantum_learning_and_measurement.DustJacobian

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The second derivative of the quadratic area loss is the squared impulse
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


variable {E : ℝ → ℂ}

/-- `energy` is given by `∫ s in (0:ℝ)..t, (t-s)*‖impulse E s‖^2`. -/
def energy (E : ℝ → ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t, (t-s)*‖impulse E s‖^2
/-- `deficit` is given by `‖shear E t‖^2/2 - (twice E t).re`. -/
def deficit (E : ℝ → ℂ) (t : ℝ) := ‖shear E t‖^2/2 - (twice E t).re
/-- `change` is given by `(impulse E t * conj (shear E t)).re - (impulse (forcing E (shear E))
t).re`. -/
def change (E : ℝ → ℂ) (t : ℝ) :=
  (impulse E t * conj (shear E t)).re - (impulse (forcing E (shear E)) t).re

theorem real_deriv {z : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt z a t) :
    HasDerivAt (fun u => (z u).re) a.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem conj_deriv {z : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt z a t) :
    HasDerivAt (fun u => conj (z u)) (conj a) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h

theorem mag_deriv {z : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt z a t) :
    HasDerivAt (fun u => ‖z u‖^2/2) (a * conj (z t)).re t := by
  have he := (real_deriv (h.fun_mul (conj_deriv h))).div_const 2
  simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he
  convert he using 1
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem deficit_rate (he : Continuous E) (t : ℝ) :
    HasDerivAt (deficit E) (change E t) t :=
  (mag_deriv (shear_deriv he t)).fun_sub
    (real_deriv (evolve_deriv he (shear_cont he) t))

theorem change_rate (he : Continuous E) (t : ℝ) :
    HasDerivAt (change E) (‖impulse E t‖^2) t := by
  have h1 := real_deriv ((impulse_deriv he t).fun_mul (conj_deriv (shear_deriv he t)))
  have h2 := real_deriv (impulse_deriv (forcing_continuous he (shear_cont he)) t)
  have h := h1.fun_sub h2
  simp only [Complex.add_re,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  change HasDerivAt (change E) (_+_-_) t at h
  simpa only [forcing,pull,add_sub_cancel_left] using! h

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
