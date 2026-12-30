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

public import Papers.quantum_learning_and_measurement.OrderCharge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The row budget proves positivity of each branch
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {n : Type} [Fintype n] [DecidableEq n] {M : Mat n}

omit [Fintype n] in
theorem fee_entry (h : M.IsHermitian) {s : n → ℝ} (p : ∀ i, 0 < s i)
    (v : n → ℂ) (i j : n) :
    (if i = j then 2 * ((M i i).re * ‖v i‖ ^ 2) else 0) -
      (fee M s i j * ‖v i‖ ^ 2 + fee M s j i * ‖v j‖ ^ 2) ≤
      2 * (star (v i) * (M i j * v j)).re := by
  by_cases e : i = j
  · subst j
    rw [mul_comm _ (v i), ← mul_assoc (star (v i)), Complex.star_def, mul_comm (conj _),
      Complex.mul_conj, ← Complex.sq_norm]
    rw [Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im]
    simp [fee, mul_comm]
  have k := neg_le_abs (star (v i) * (M i j * v j)).re
  have l := k.trans (Complex.abs_re_le_norm _)
  rw [norm_mul, norm_star, norm_mul] at l
  have b := cross_size ‖v i‖ ‖v j‖ ‖M i j‖ (s i) (s j) (norm_nonneg _) (p i) (p j)
  have eq : ‖M j i‖ = ‖M i j‖ := by rw [← h.apply i j,norm_star]
  simp only [fee,ite_eq_right e,ite_eq_right (Ne.symm e),eq]
  linarith only [l,b]

theorem dominates_psd (h : M.IsHermitian) {s : n → ℝ} (p : ∀ i, 0 < s i)
    (b : ∀ i, charge M s i ≤ (M i i).re) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg h ?_
  intro v
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,(expectation_real h v).symm⟩
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => fee_entry h p v i j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum] at a
  rw [Finset.sum_comm (f:=fun i j => fee M s j i * ‖v j‖ ^ 2)] at a
  have e : (∑ i, ∑ j, fee M s i j * ‖v i‖ ^ 2) ≤ ∑ i, (M i i).re * ‖v i‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (b i) (sq_nonneg _)
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  linarith only [e,a]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
