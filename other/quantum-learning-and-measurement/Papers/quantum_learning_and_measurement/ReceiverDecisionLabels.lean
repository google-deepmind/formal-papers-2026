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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionBasis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two physical energies in the internal configuration basis
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

/-- `frequency` is given by `μ*b^2/(2*hbar)*quadrupole u E`. -/
def frequency (μ b hbar : ℝ) (u E : ℂ) := μ*b^2/(2*hbar)*quadrupole u E

/-- `labelEnergy` is given by `two ((energy μ (b • u) E / hbar : ℝ):ℂ) 0 0 ((energy μ
(Complex.I*(b • u)) E / hbar : ℝ):ℂ)`. -/
def labelEnergy (μ b hbar : ℝ) (u E : ℂ) :=
  two ((energy μ (b • u) E / hbar : ℝ):ℂ) 0 0
    ((energy μ (Complex.I*(b • u)) E / hbar : ℝ):ℂ)

lemma physical_scale (b : ℝ) (u E : ℂ) :
    quadrupole (b • u) E = b^2 * quadrupole u E := by
  rw [quadrupole,quadrupole,projection_cartesian,projection_cartesian,
    Complex.real_smul,mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

lemma diagonal (μ b hbar : ℝ) (u E : ℂ) :
    labelEnergy μ b hbar u E =
      two (-(frequency μ b hbar u E:ℂ)) 0 0 (frequency μ b hbar u E:ℂ) := by
  have he : energy μ (b • u) E / hbar = -frequency μ b hbar u E := by
    rw [energy,physical_scale,frequency]
    ring
  rw [labelEnergy,turn_energy,neg_div,he,neg_neg,Complex.ofReal_neg]

theorem label_change (μ b hbar : ℝ) (u E : ℂ) (v : Qubit) :
    labelEnergy μ b hbar u E (splitter v) =
      splitter (generator (frequency μ b hbar u E) v) := by
  rw [diagonal]
  generalize frequency μ b hbar u E = r
  change two _ _ _ _ (encode v) = encode (generator r v)
  apply qubit_ext <;> simp only [encode,two_apply,ket_zero,ket_one,gen_apply]
  · linear_combination ((r:ℂ)*half*v 0) * (-Complex.I_sq)
  linear_combination ((r:ℂ)*half*v 0) * Complex.I_sq

theorem label_solution (μ b hbar : ℝ) (u E : ℂ) (a t : ℝ) :
    let r := frequency μ b hbar u E
    HasDerivAt (fun s => splitter (rotated (a+r*s)))
      (velocity (labelEnergy μ b hbar u E) (splitter (rotated (a+r*t)))) t := by
  dsimp only
  rw [velocity,label_change,← map_smul]
  let M := splitter.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact M.hasFDerivAt.comp_hasDerivAt t (pulse_derivative a (frequency μ b hbar u E) t)

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
