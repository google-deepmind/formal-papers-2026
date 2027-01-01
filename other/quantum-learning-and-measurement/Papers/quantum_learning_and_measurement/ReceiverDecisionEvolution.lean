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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionGrowth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two arbitrary time-dependent Hamiltonians on a common Hilbert space
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

/-- `velocity` is given by `(-Complex.I) • (K v)`. -/
def velocity (K : H →ₗ[ℂ] H) (v : H) : H := (-Complex.I) • (K v)

theorem radial_zero {K : H →ₗ[ℂ] H} (hK : K.IsSymmetric) (u : H) :
    ⟪u,velocity K u⟫ = 0 := by
  have ha := congrArg Complex.im ((inner_conj_symm (𝕜:=ℂ) (K u) u).trans (hK u u))
  rw [Complex.conj_im] at ha
  rw [real_inner_eq_re_inner ℂ,velocity,inner_smul_right,RCLike.re_to_complex,Complex.mul_re]
  simp only [Complex.neg_re,Complex.I_re,Complex.neg_im,Complex.I_im]
  linarith only [ha]

theorem radial_limit {K J : H →ₗ[ℂ] H} (hK : K.IsSymmetric) (u v : H) :
    ⟪u-v,velocity K u-velocity J v⟫ ≤ ‖u-v‖ * ‖K v-J v‖ := by
  have split : velocity K u-velocity J v =
      velocity K (u-v) + (-Complex.I) • (K v-J v) := by
    simp only [velocity,map_sub,smul_sub]
    abel
  rw [split,inner_add_right,radial_zero hK,zero_add]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul]

theorem hamiltonian_distance {f g : ℝ → H} {K J : ℝ → H →ₗ[ℂ] H} {b : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hb : Continuous b)
    (hK : ∀ t ∈ Icc 0 T, (K t).IsSymmetric)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (velocity (K t) (f t)) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (velocity (J t) (g t)) t)
    (h : ∀ t ∈ Icc 0 T, ‖K t (g t) - J t (g t)‖ ≤ b t) :
    ‖f T-g T‖ ≤ ‖f 0-g 0‖ + ∫ t in (0:ℝ)..T, b t := by
  refine integrated_distance (f:=fun t => f t-g t)
    (v:=fun t => velocity (K t) (f t) - velocity (J t) (g t)) hT hb
    (fun t ht => (hf t ht).sub (hg t ht))
    (fun t ht => (norm_nonneg _).trans (h t ht)) ?_
  intro t ht
  exact (radial_limit (J:=J t) (hK t ht) (f t) (g t)).trans
    (mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _))

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
