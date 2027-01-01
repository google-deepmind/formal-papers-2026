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

public import Papers.quantum_learning_and_measurement.CertFiniteMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The vectors and probabilities of a finite projective design
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]

/-- `flat` is given by `Matrix.of fun i _ => phase (x i) / Real.sqrt (dim D)`. -/
def flat (x : Draw D) : Col D := Matrix.of fun i _ => phase (x i) / Real.sqrt (dim D)

/-- `basis` is given by `Matrix.of fun j _ => (1 : Mat D) j i`. -/
def basis (i : D) : Col D := Matrix.of fun j _ => (1 : Mat D) j i

/-- `direction` is given by `Sum.elim basis flat x`. -/
def direction (x : D ⊕ Draw D) : Col D := Sum.elim basis flat x

/-- `prob` is given by `Sum.elim (fun _ => (den D)⁻¹) (fun _ => dim D / ((dim D+1)*count D)) x`.
-/
def prob (x : D ⊕ Draw D) : ℝ :=
  Sum.elim (fun _ => (den D)⁻¹) (fun _ => dim D / ((dim D+1)*count D)) x

theorem basis_unit (i : D) : weight (basis i) = 1 := by
  rw [weight_sum]
  rw [Finset.sum_eq_single i]
  · simp [basis]
  · intro j _ hj; simp [basis,Matrix.one_apply_ne hj]
  · simp

omit [Fintype D] in
theorem basis_project (a i j : D) :
    project (basis a) i j = (1 : Mat D) i a * (1 : Mat D) j a := by
  simp [basis,project,Matrix.mul_apply,Matrix.one_apply]

omit [DecidableEq D] in
theorem flat_project (x : Draw D) (i j : D) :
    project (flat x) i j = phase (x i) * conj (phase (x j)) / (dim D : ℂ) := by
  have he : (Real.sqrt (dim D) : ℂ) * Real.sqrt (dim D) = (dim D : ℂ) := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by unfold dim; positivity)]
  simp only [project,flat,Matrix.mul_apply,Matrix.of_apply,Matrix.conjTranspose_apply,
    Complex.star_def,map_div₀,Complex.conj_ofReal,Fintype.sum_unique,div_mul_div_comm,he]

variable [Nonempty D]

omit [DecidableEq D] in
theorem flat_unit (x : Draw D) : weight (flat x) = 1 := by
  have h := dim_pos (n := D)
  rw [weight_sum]
  simp only [flat,Matrix.of_apply,norm_div,phase_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,one_pow,Real.sq_sqrt h.le,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change dim D * (1/dim D) = _
  rw [one_div,mul_inv_cancel₀ h.ne']

theorem prob_nonneg (x : D ⊕ Draw D) : 0 ≤ prob x := by
  rcases x with a | a
  · exact inv_nonneg.mpr den_pos.le
  · exact div_nonneg dim_pos.le (mul_nonneg (add_nonneg dim_pos.le zero_le_one) count_pos.le)

theorem prob_total : (∑ x : D ⊕ Draw D, prob x) = 1 := by
  have hn := dim_pos (n := D)
  have hc := count_pos (D := D)
  rw [Fintype.sum_sum_type]
  simp only [prob,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change dim D * (dim D * (dim D + 1))⁻¹ + count D * (dim D / ((dim D+1)*count D)) = _
  field_simp
  exact add_comm _ _

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
