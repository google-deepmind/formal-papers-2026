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

public import Papers.quantum_learning_and_measurement.DustUniformSecond

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The integral of the squared impulse controls the change in area
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

theorem jacobian : p.detJ = wedge (p.endpoint 1) (p.endpoint Complex.I) := by
  rw [plane_formula,wedge,Complex.mul_im,Complex.conj_im,Complex.conj_re]
  ring

theorem second_area :
    wedge (p.secondPoint 1) (p.secondPoint Complex.I) =
      (1+2*(twice p.E p.T).re - ‖shear p.E p.T‖^2)+‖twice p.E p.T‖^2 := by
  simp only [wedge,secondPoint,pull,Complex.conj_I,map_one,Complex.mul_im,Complex.mul_re,
    Complex.conj_im,Complex.conj_re,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem endpoint_unit {z : ℂ} (h : ‖z‖ = 1) : ‖p.endpoint z‖ ≤ 2 := by
  obtain ⟨hh,hx,hv⟩ := p.motion z
  simpa only [h,mul_one] using! p.ok.separation_bound p.half hh hx hv
    p.T p.last_time

theorem jacobian_error :
    |p.detJ - (1+2*(twice p.E p.T).re - ‖shear p.E p.T‖^2)| ≤ 11*p.ξ^3 := by
  have np := p.nonneg
  have hs : p.ξ^3 ≤ (1/4)^3 := pow_le_pow_left₀ np p.quarter 3
  have hu := p.second_error 1
  have hv := p.second_error Complex.I
  rw [norm_one,mul_one] at hu
  rw [Complex.norm_I,mul_one] at hv
  have hl : ‖p.secondPoint 1‖ ≤ 3 := by
    have hn := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hu)
    linarith only [hs,hn.1,p.endpoint_unit (norm_one (α := ℂ))]
  have he := wedge_delta (p.endpoint 1) (p.endpoint Complex.I) (p.secondPoint 1) (p.secondPoint
      Complex.I)
  have ha := he.trans (add_le_add
    (mul_le_mul hu (p.endpoint_unit Complex.norm_I) (norm_nonneg _) (by positivity))
    (mul_le_mul hl hv (norm_nonneg _) (by norm_num)))
  rw [← jacobian,second_area] at ha
  have hb := pow_le_pow_left₀ (norm_nonneg _) p.twice_bound 2
  have hc : (p.ξ^2)^2 ≤ p.ξ^3 := by
    calc
      _ = p.ξ^3*p.ξ := by ring
      _ ≤ p.ξ^3 := mul_le_of_le_one_right (by positivity) (p.quarter.trans (by norm_num))
  rw [abs_le] at ha ⊢
  constructor <;> linarith only [ha.1,ha.2,hb,hc,sq_nonneg ‖twice p.E p.T‖]

theorem det_error : |p.detJ - (1-2*energy p.E p.T)| ≤ 11*p.ξ^3 := by
  rw [identity_energy p.ok.field]
  convert p.jacobian_error using 1
  congr 1
  ring
end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
