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

public import Papers.quantum_learning_and_measurement.BlockCoordinates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Hilbert–Schmidt estimates used in the statistical lower bound

We keep the operator norm for matrix topology. The squared Hilbert–Schmidt
norm is a separate quadratic function. This also establishes the completeness
identity for arbitrary Hermitian coordinates.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ]

/-- `hs` is given by `(Matrix.trace (star X * X)).re`. -/
def hs (X : Mat d) : ℝ := (Matrix.trace (star X * X)).re

/-- `pair` is given by `(Matrix.trace (B * X)).re`. -/
def pair (B X : Mat d) : ℝ := (Matrix.trace (B * X)).re

omit [DecidableEq d] in
theorem hs_nonneg (X : Mat d) : 0 ≤ hs X := by
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1

omit [DecidableEq d] in
theorem hs_self {X : Mat d} (hx : IsSelfAdjoint X) : hs X = pair X X := by
  rw [hs, hx.star_eq, pair]

omit [DecidableEq d] in
theorem hs_star (X : Mat d) : hs (star X) = hs X := by
  rw [hs, star_star, trace_mul_comm, hs]

omit [DecidableEq d] in
theorem hs_smul (r : ℝ) (X : Mat d) : hs (r • X) = r ^ 2 * hs X := by
  simp only [hs, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, trace_smul,
    Complex.smul_re, smul_eq_mul, sq, mul_assoc]

omit [DecidableEq d] in
theorem hs_cs (X Y : Mat d) :
    ‖Matrix.trace (star X * Y)‖ ^ 2 ≤ hs X * hs Y := by
  classical
  have h := PositiveLinearMap.norm_map_star_mul_sq_le (Matrix.tracePositiveLinearMap d ℂ ℂ) X Y
  have he (M : Mat d) : ‖Matrix.trace (star M * M)‖ = hs M :=
    (Complex.ofReal_re _).symm.trans (congrArg Complex.re
      (Complex.norm_of_nonneg' (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg))
  rw [← he X, ← he Y]
  exact h

omit [DecidableEq d] in
theorem norm_trace (X : Mat d) :
    ‖Matrix.trace X‖ ^ 2 ≤ Fintype.card d * hs X := by
  classical
  have h := hs_cs (1 : Mat d) X
  simpa only [star_one, one_mul, hs, trace_one, ← Complex.ofReal_natCast, Complex.ofReal_re] using h

omit [DecidableEq d] in
theorem pair_sq {B : Mat d} (hb : IsSelfAdjoint B) (X : Mat d) :
    pair B X ^ 2 ≤ hs B * hs X := by
  classical
  have h := hs_cs B X
  rw [hb.star_eq] at h
  refine (sq_le_sq.mpr ?_).trans h
  rw [abs_of_nonneg (norm_nonneg _)]
  exact Complex.abs_re_le_norm _

theorem hs_left {C : Mat d} (hc : ‖C‖ ≤ 1) (X : Mat d) :
    hs (C * X) ≤ hs X := by
  have h₁ : star C * C ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _),
      CStarRing.norm_star_mul_self, ← sq, sq_le_one_iff₀ (norm_nonneg _)]
    exact hc
  have h₂ := star_left_conjugate_le_conjugate h₁ X
  rw [mul_one, ← mul_assoc, mul_assoc (star X * star C), ← star_mul] at h₂
  exact Complex.re_le_re (OrderHomClass.mono (Matrix.tracePositiveLinearMap d ℂ ℂ) h₂)

theorem hs_right {C : Mat d} (hc : ‖C‖ ≤ 1) (X : Mat d) :
    hs (X * C) ≤ hs X := by
  rw [← hs_star, star_mul, ← hs_star X]
  exact hs_left (by rwa [norm_star]) _

omit [DecidableEq d] in
theorem pair_adj {B : Mat d} (hb : IsSelfAdjoint B) (X : Mat d) :
    pair B (star X) = pair B X := by
  have he : B * star X = star (X * B) := by rw [star_mul, hb.star_eq]
  rw [pair, he, star_eq_conjTranspose, trace_conjTranspose, Complex.star_def, Complex.conj_re,
    trace_mul_comm, pair]

/-- Hermitian part, as a real-linear map. -/
def herm : Mat d →ₗ[ℝ] Mat d where
  toFun X := (1 / 2 : ℝ) • (X + star X)
  map_add' X Y := by rw [star_add, add_add_add_comm, smul_add]
  map_smul' r X := by rw [star_smul, star_trivial, ← smul_add, smul_comm, RingHom.id_apply]

omit [Fintype d] [DecidableEq d] in
theorem herm_self (X : Mat d) : IsSelfAdjoint (herm X) := by
  change star ((1 / 2 : ℝ) • (X + star X)) = (1 / 2 : ℝ) • (X + star X)
  rw [star_smul, star_trivial, star_add, star_star, add_comm]

omit [DecidableEq d] in
theorem pair_herm {B : Mat d} (hb : IsSelfAdjoint B) (X : Mat d) :
    pair B (herm X) = pair B X := by
  change pair B ((1 / 2 : ℝ) • (X + star X)) = _
  unfold pair
  have h := pair_adj hb X
  unfold pair at h
  rw [mul_smul_comm, mul_add, trace_smul, Complex.smul_re, smul_eq_mul, trace_add,
    Complex.add_re, h]
  ring

omit [DecidableEq d] in
theorem hs_herm (X : Mat d) : hs (herm X) ≤ hs X := by
  classical
  have h := pair_sq (herm_self X) X
  rw [← pair_herm (herm_self X), ← hs_self (herm_self X)] at h
  by_contra! hgt
  nlinarith only [h, mul_pos (lt_of_le_of_lt (hs_nonneg X) hgt) (sub_pos.mpr hgt)]

theorem norm_herm (X : Mat d) : ‖herm X‖ ≤ ‖X‖ := by
  change ‖(1 / 2 : ℝ) • (X + star X)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h := norm_add_le X (star X)
  rw [norm_star] at h
  linarith

variable (q : Coordinates d κ)

/-- `assemble` is given by `∑ i, x i • q.H i`. -/
def assemble (x : κ → ℝ) : Mat d := ∑ i, x i • q.H i

theorem assemble_self (x : κ → ℝ) : IsSelfAdjoint (assemble q x) := by
  unfold IsSelfAdjoint assemble
  rw [star_sum]
  exact sum_congr rfl fun i _ => by rw [star_smul, star_trivial, (q.self i).star_eq]

theorem assemble_pair (x : κ → ℝ) (i : κ) :
    pair (q.H i) (assemble q x) = x i := by
  unfold pair assemble
  simp_rw [← Complex.coe_smul]
  rw [q.recover, Complex.ofReal_re]

theorem hs_assemble (x : κ → ℝ) : hs (assemble q x) = ∑ i, x i ^ 2 := by
  rw [hs_self (assemble_self q x), pair, ← q.parseval (assemble_self q x)]
  exact sum_congr rfl fun i _ => congrArg (· ^ 2) (assemble_pair q x i)

theorem unit_hs (i : κ) : hs (q.H i) = 1 := by
  rw [hs_self (q.self i), pair, q.orth, ite_eq_left rfl, Complex.one_re]

theorem completeness (a b c k : d) :
    ∑ i, q.H i a b * q.H i c k = if b = c ∧ a = k then 1 else 0 := by
  have h := congrArg (fun M : Mat d => M c k) (q.resolution (e b a))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, e] at h
  simpa only [trace_mul_single, MulOpposite.op_one, one_smul, single_apply] using h

theorem sandwich_sum (X : Mat d) :
    ∑ i, q.H i * X * q.H i = Matrix.trace X • (1 : Mat d) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext c; rw [sum_comm]
    arg 2; ext k; arg 2; ext i; rw [mul_right_comm]
  simp only [← Finset.sum_mul, completeness, ite_and, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte, sum_ite_irrel, sum_const_zero, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rfl

theorem trace_sandwich_sum (X : Mat d) :
    ∑ i, Matrix.trace (q.H i * (X * q.H i * X)) = Matrix.trace X ^ 2 := by
  simp only [← mul_assoc, ← trace_sum, ← Finset.sum_mul, sandwich_sum q,
    smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, sq]

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
