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

public import Papers.quantum_learning_and_measurement.CertFiniteColumn

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First two moments of the mass in a flat frame
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}

theorem cauchy_count {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

omit [DecidableEq T] in
theorem flat_mean (h : ∀ i j, ‖F i j‖ = 1) (y : Ket D) :
    ∑ x : Draw D, ‖act (frame F x)ᴴ y‖^2 =
      count D * (dim T / dim D * ‖y‖^2) := by
  conv_lhs =>
    arg 2
    ext x
    rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  simp only [coef_sq,← Finset.sum_div,row_average,col_energy h,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  unfold dim
  ring

omit [DecidableEq T] in
theorem flat_second (h : ∀ i j, ‖F i j‖ = 1) (y : Ket D) :
    ∑ x : Draw D, (‖act (frame F x)ᴴ y‖^2)^2 ≤
      count D * 2 * (dim T / dim D * ‖y‖^2)^2 := by
  conv_lhs =>
    arg 2
    ext x
    rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    cauchy_count Finset.univ (fun j => ‖(act (frame F x)ᴴ y) j‖^2)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.card_univ]
  have hl (j : T) : ∑ x : Draw D, (‖(act (frame F x)ᴴ y) j‖^2)^2 ≤
      count D * 2 * (‖y‖^2)^2 / (dim D)^2 := by
    simp only [coef_sq,div_pow,← Finset.sum_div]
    have ha := row_sq (column F y j)
    rw [col_energy h] at ha
    exact div_le_div_of_nonneg_right ha (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hl j)
    (by positivity : 0 ≤ (Fintype.card T:ℝ))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold dim
  ring

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
