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

public import Papers.quantum_learning_and_measurement.WordSpectralOverlap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sharp velocity bound for the same normalized family
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Real
variable [Fintype ι] {x : ι → ℝ} {v : ι → E} {b : ℝ}

lemma velocity (x : ι → ℝ) (v : ι → E) :
    HasDerivAt (packet x v) (∑ i, (Complex.I * (x i:ℂ)) • v i) 0 := by
  unfold packet
  simpa only [wave_zero,mul_one] using HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (wave_deriv (x i) 0).smul_const (v i))

lemma energy (x : ι → ℝ) (v : ι → E) :
    ‖deriv (packet x v) 0‖^2 = ∑ i, ∑ j, gram v i j * (x i * x j) := by
  rw [(velocity x v).deriv]
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (∑ i, (Complex.I * (x i:ℂ)) • v i)
  rw [sum_inner] at h
  simp only [inner_sum,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at h
  have hh := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.ofReal_re] at hh
  rw [← hh]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [inner_smul_left, inner_smul_right, Complex.mul_re,Complex.mul_im,gram]
  ring

lemma bridge_kernel (b x y : ℝ) :
    b^2 - b * |y-x| - x*y = min (b+x) (b+y) * min (b-x) (b-y) := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_left (by linarith),
      min_eq_right (by linarith)]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_right (by linarith),
    min_eq_left (by linarith)]
  ring

theorem bounded_energy (hn : ∀ t, ‖packet x v t‖ ^ 2 = 1) (hx : ∀ i, |x i| ≤ b) :
    ‖deriv (packet x v) 0‖^2 ≤ b^2 := by
  have h := functional hn (fun d => b^2-b*|d|)
  simp only [abs_zero,mul_zero,sub_zero] at h
  have hp := ((gram_positive v).weight (fun i => b+x i)
    (fun i => by linarith [abs_le.mp (hx i)])).weight (fun i => b-x i)
    (fun i => by linarith [abs_le.mp (hx i)]) Finset.univ
  rw [energy,← h,← sub_nonneg]
  refine hp.trans (le_of_eq ?_)
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub,bridge_kernel,mul_assoc]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
