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

public import Papers.quantum_learning_and_measurement.CertLowerDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A scalar second moment with free local auxiliary dimension
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.Certification

variable {n X : Type} [Fintype n]

/-- `frob` is given by `∑ i, ∑ j, ‖A i j‖^2`. -/
def frob (A : Mat n) := ∑ i, ∑ j, ‖A i j‖^2

lemma frob_trace (A : Mat n) : (A * Aᴴ).trace = (frob A : ℂ) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    frob,Complex.ofReal_sum,Complex.sq_norm,Complex.mul_conj]

lemma sandwich (u : Col n) (A : Mat n) :
    project u * A * project u = (project u * A).trace • project u := by
  have he : (u * uᴴ * A).trace = (uᴴ * A * u) () () := by
    rw [Matrix.mul_assoc,trace_mul_comm,Matrix.trace,Fintype.sum_unique]
    rfl
  rw [project,he,Matrix.mul_assoc u uᴴ A,← Matrix.mul_assoc _ u uᴴ,
    Matrix.mul_assoc u (uᴴ * A) u]
  generalize uᴴ * A * u = B
  ext i j
  simp [Matrix.mul_apply]
  ring

lemma sandwich_trace (u : Col n) (A : Mat n) :
    (project u * A * project u * Aᴴ).trace = (‖(project u * A).trace‖^2 : ℝ) := by
  have hc : (project u * Aᴴ).trace = conj (project u * A).trace := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,project_hermitian,
      trace_mul_comm]
  rw [sandwich,Matrix.smul_mul,trace_smul,smul_eq_mul,hc,Complex.mul_conj,Complex.sq_norm]

variable [Fintype X] [DecidableEq n] {π : X → ℝ} {v : X → Col n}

theorem TwoDesign.trace_second (h : TwoDesign π v) (A : Mat n) :
    ∑ x, π x * ‖(project (v x) * A).trace‖^2 = (frob A + ‖A.trace‖^2) / den n := by
  have ht := congrArg (fun B => (B * Aᴴ).trace) (h.twirl A)
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.add_mul,trace_sum,
    Matrix.one_mul,trace_smul,trace_add,smul_eq_mul,sandwich_trace,
    frob_trace,trace_conjTranspose,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_add,div_eq_mul_inv,mul_comm]
  simp only [Complex.ofReal_mul]
  exact ht

variable {e : Type} [Fintype e]

/-- Matrix contraction on the auxiliary register. -/
def contract (b a : Col (n × e)) : Mat n :=
  of fun i j => ∑ t, b (i,t) () * conj (a (j,t) ())

omit [DecidableEq n] in
lemma contract_trace (b a : Col (n × e)) : (contract b a).trace = pair a b := by
  simp only [contract,of_apply,Matrix.trace,diag_apply,pair_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq n] in
lemma contract_frob (b a : Col (n × e)) :
    frob (contract b a) ≤ weight b * weight a := by
  rw [weight_sum,weight_sum,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold contract
  rw [of_apply]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,RCLike.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [DecidableEq n] in
lemma contract_pair [DecidableEq e] (A : Mat n) (b a : Col (n × e)) :
    pair a ((A ⊗ₖ (1 : Mat e)) * b) = (A * contract b a).trace := by
  simp only [pair_sum,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Matrix.trace,diag_apply,contract,of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A one-component matrix element of a random projection between arbitrary
vectors, even if the auxiliary system is arbitrarily large. -/
theorem TwoDesign.element_second [DecidableEq e] [Nonempty n] (h : TwoDesign π v)
    (a b : Col (n × e)) :
    ∑ x, π x * ‖pair a ((project (v x) ⊗ₖ (1 : Mat e)) * b)‖^2 ≤
      (weight b * weight a + ‖pair a b‖^2) / den n := by
  simp only [contract_pair,h.trace_second,contract_trace]
  exact div_le_div_of_nonneg_right (add_le_add (contract_frob _ _) le_rfl) den_pos.le


end Phase.Certification

end

end Papers.quantum_learning_and_measurement
