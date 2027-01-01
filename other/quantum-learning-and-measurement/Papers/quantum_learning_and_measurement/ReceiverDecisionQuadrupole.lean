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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionHamiltonian
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every bounded quadrature is the moment of a pair in the unit disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


open ComplexConjugate

/-- `projection` is given by `(conj h * z).re`. -/
def projection (h z : ℂ) := (conj h * z).re
/-- `quadrupole` is given by `projection (u^2) z`. -/
def quadrupole (u z : ℂ) := projection (u^2) z

theorem projection_cartesian (h z : ℂ) : projection h z = h.re*z.re + h.im*z.im := by
  simp [projection,Complex.mul_re]

theorem right_angle (u z : ℂ) : quadrupole (Complex.I*u) z = -quadrupole u z := by
  simp [quadrupole,projection,mul_pow]

theorem size_limit {u : ℂ} (hu : ‖u‖ ≤ 1) (z w : ℂ) :
    |quadrupole u z - quadrupole u w| ≤ ‖z-w‖ := by
  unfold quadrupole projection
  rw [← Complex.sub_re,← mul_sub]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

theorem finite_control (f : ℂ →ₗ[ℝ] ℝ) (h : ∀ z, |f z| ≤ ‖z‖) :
    ∃ u : ℂ, ‖u‖ ≤ 1 ∧ ∀ z, f z = quadrupole u z := by
  let w : ℂ := ⟨f 1,f Complex.I⟩
  have hf (z : ℂ) : f z = projection w z := by
    have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
      rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
    conv_lhs => rw [he]
    rw [map_add,map_smul,map_smul,projection_cartesian]
    change z.re*f 1+z.im*f Complex.I = f 1*z.re+f Complex.I*z.im
    ring
  have hn : ‖w‖^2 ≤ ‖w‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (h w))
    rw [hf w,projection,← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 2 by decide)
  refine ⟨u,?_,fun z => by rw [quadrupole,hu,hf]⟩
  have hq : ‖u‖^2 = ‖w‖ := by rw [← norm_pow,hu]
  nlinarith only [hn,hq,sq_nonneg (‖w‖-1),sq_nonneg (‖u‖-1)]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
