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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The sharp bound on energy for all allowed separations
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

/-- `energy` is given by `-(μ/2)*quadrupole x E`. -/
def energy (μ : ℝ) (x E : ℂ) := -(μ/2)*quadrupole x E

theorem interaction (μ : ℝ) (x E : ℂ) :
    energy μ x E = -(μ/2) * (x.re * (tide E x).re + x.im * (tide E x).im) := by
  rw [energy,quadrupole,projection_cartesian,(tide_entries E x).1,(tide_entries E x).2]
  simp only [sq,Complex.mul_re,Complex.mul_im]
  ring

theorem turn_energy (μ : ℝ) (x E : ℂ) :
    energy μ (Complex.I*x) E = -energy μ x E := by
  rw [energy,energy,right_angle,mul_neg]

lemma difference (μ : ℝ) (x E F : ℂ) :
    energy μ x E - energy μ x F = energy μ x (E-F) := by
  simp only [energy,quadrupole,projection,mul_sub,Complex.sub_re]

lemma energy_limit {μ b : ℝ} (hm : 0 ≤ μ) {x : ℂ} (hx : ‖x‖ ≤ b) (E F : ℂ) :
    |energy μ x E - energy μ x F| ≤ μ*b^2/2 * ‖E-F‖ := by
  rw [difference,energy,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ μ/2)]
  calc
    _ ≤ μ/2 * ‖conj (x^2)*(E-F)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
      (by positivity)
    _ = μ/2 * (‖x‖^2 * ‖E-F‖) := by rw [norm_mul,Complex.norm_conj,norm_pow]
    _ ≤ μ/2 * (b^2 * ‖E-F‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hx 2) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

lemma aligned (E : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ b μ : ℝ, energy μ (b • u) E = -(μ*b^2/2 * ‖E‖) := by
  obtain ⟨u,hu,he,_,_⟩ := axes E
  refine ⟨u,hu,fun b μ => ?_⟩
  have h : conj (u^2)*u^2 = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,norm_pow,hu]
    simp
  have hq : conj ((b • u)^2) * E = ((b^2 * ‖E‖:ℝ):ℂ) := by
    conv_lhs => rw [he]
    simp only [Complex.real_smul,mul_pow,map_mul,map_pow,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_pow]
    rw [map_pow] at h
    linear_combination ((b:ℂ)^2*(‖E‖:ℂ)) * h
  rw [energy,quadrupole,projection,hq,Complex.ofReal_re]
  ring

theorem maximum_energy {μ b : ℝ} (hm : 0 ≤ μ) (hb : 0 ≤ b) (E F : ℂ) :
    IsGreatest {v | ∃ x : ℂ, ‖x‖ ≤ b ∧ v = |energy μ x E - energy μ x F|}
      (μ*b^2/2 * ‖E-F‖) := by
  obtain ⟨u,hu,h⟩ := aligned (E-F)
  refine ⟨⟨b • u,?_,?_⟩,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,hu,mul_one]
  · rw [difference,h,abs_neg,abs_of_nonneg (by positivity)]
  rintro v ⟨x,hx,rfl⟩
  exact energy_limit hm hx E F

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
