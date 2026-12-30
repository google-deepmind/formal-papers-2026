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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSI
public import Papers.quantum_learning_and_measurement.ReceiverDecisionQuadrupole

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The transverse tidal tensor and its two principal axes
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

/-- `tide` is given by `E * conj x`. -/
def tide (E x : ℂ) := E * conj x

theorem tide_entries (E x : ℂ) :
    (tide E x).re = E.re*x.re + E.im*x.im ∧
    (tide E x).im = E.im*x.re - E.re*x.im := by
  simp [tide,Complex.mul_re,Complex.mul_im]
  ring

theorem twice (E x : ℂ) : tide E (tide E x) = (‖E‖^2:ℝ) • x := by
  rw [tide,tide,map_mul,starRingEnd_self_apply,← mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.real_smul]

theorem axes (E : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ E = ‖E‖ • (u^2) ∧
      tide E u = ‖E‖ • u ∧ tide E (Complex.I*u) = (-‖E‖) • (Complex.I*u) := by
  by_cases hz : E = 0
  · exact ⟨1, by simp, by simp [hz], by simp [hz,tide], by simp [hz,tide]⟩
  have hp : 0 < ‖E‖ := norm_pos_iff.mpr hz
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((‖E‖:ℂ)⁻¹*E) (show 0 < 2 by decide)
  have hn : ‖u‖ = 1 := by
    have h : ‖u‖^2 = 1 := by
      rw [← norm_pow,hu,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hp,inv_mul_cancel₀ hp.ne']
    nlinarith only [h,norm_nonneg u]
  have he : E = ‖E‖ • (u^2) := by
    rw [hu,Complex.real_smul,mul_inv_cancel_left₀ (by exact_mod_cast hp.ne')]
  have ht : tide E u = ‖E‖ • u := by
    have h : u*conj u = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]; simp
    change E * conj u = _
    conv_lhs => rw [he,smul_mul_assoc,sq,mul_assoc,h,mul_one]
  refine ⟨u,hn,he,ht,?_⟩
  rw [tide,map_mul,Complex.conj_I,neg_mul,mul_neg,mul_left_comm,← tide,ht,
    mul_smul_comm,neg_smul]

theorem spectrum (E : ℂ) (r : ℝ) :
    (∃ x : ℂ, x ≠ 0 ∧ tide E x = r • x) ↔ r = ‖E‖ ∨ r = -‖E‖ := by
  constructor
  · rintro ⟨x,hx,h⟩
    have he := congrArg norm h
    rw [tide,norm_mul,Complex.norm_conj,norm_smul,Real.norm_eq_abs] at he
    have hh := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) he
    exact (abs_eq (norm_nonneg E)).mp hh.symm
  obtain ⟨u,hu,_,hp,hn⟩ := axes E
  have hx : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rintro (rfl|rfl)
  · exact ⟨u,hx,hp⟩
  exact ⟨Complex.I*u,mul_ne_zero Complex.I_ne_zero hx,hn⟩

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
