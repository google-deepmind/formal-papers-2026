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

public import Papers.quantum_learning_and_measurement.CertFinitePoints

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combining coordinate vectors and flat phase vectors
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem diagonal_correction (i j k l : D) :
    (1:Mat D) j i * ((1:Mat D) k i * (1:Mat D) l i) =
      (1:Mat D) i j * (1:Mat D) i l * (1:Mat D) k j := by
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq,one_mul,one_mul,mul_comm]
    simp [Matrix.one_apply,eq_comm]
  · rw [Matrix.one_apply_ne h,Matrix.one_apply_ne (Ne.symm h)]
    ring

theorem basis_four (i j k l : D) : (∑ a : D, project (basis a) i j * project (basis a) k l) =
      (1:Mat D) i j * (1:Mat D) i l * (1:Mat D) k j := by
  simp only [basis_project]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq,one_mul,diagonal_correction]
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj),zero_mul,zero_mul]
  · simp

theorem flat_four (i j k l : D) :
    (∑ x : Draw D, project (flat x) i j * project (flat x) k l) =
      (count D : ℂ) * ((1 : Mat D) i j * (1 : Mat D) k l +
        (1 : Mat D) i l * (1 : Mat D) k j - (1 : Mat D) i j * (1 : Mat D) i l * (1 : Mat D) k j)
        / ((dim D : ℂ)*(dim D : ℂ)) := by
  simp only [flat_project,div_mul_div_comm,← Finset.sum_div,four_moment]

theorem combine {d n x y : ℂ} (hd : d ≠ 0) (hd' : d + 1 ≠ 0) (hn : n ≠ 0) :
    (d*(d+1))⁻¹ * y + d / ((d+1)*n) * (n*(x-y)/(d*d)) = x/(d*(d+1)) := by
  field_simp
  ring

theorem mixture [Nonempty D] (i j k l : D) :
    (∑ x : D ⊕ Draw D, (prob x : ℂ) *
      (project (direction x) i j * project (direction x) k l)) =
      ((1 : Mat D) i j * (1 : Mat D) k l + (1 : Mat D) i l * (1 : Mat D) k j) / den D := by
  rw [Fintype.sum_sum_type]
  simp only [prob,direction,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,
    basis_four,flat_four,den,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_one]
  apply combine
  · exact Complex.ofReal_ne_zero.mpr dim_pos.ne'
  · rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos dim_pos zero_lt_one).ne'
  · exact Complex.ofReal_ne_zero.mpr count_pos.ne'

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
