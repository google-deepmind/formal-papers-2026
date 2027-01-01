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

public import Papers.quantum_learning_and_measurement.BlockAlgebra

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# State inequalities and the cost of one virtual column

A state is a normalized positive functional on the full algebra. The comparison
of the diagonal terms is an operator inequality before taking the expectation.
The last estimate of the state section is a scaled Cauchy–Schwarz inequality,
so averaging it needs no division by a possibly vanishing variance.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

/-- Fields of `State` for state inequalities and the cost of one virtual column: `val`, `one`. -/
structure State (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  /-- `State.val` has type `A →ₚ[ℂ] ℂ`. -/
  val : A →ₚ[ℂ] ℂ
  /-- `State.one` has type `val 1 = 1`. -/
  one : val 1 = 1

namespace State

variable (ψ : State A)

/-- `R` is given by `Complex.reLm.comp (ψ.val.toLinearMap.restrictScalars ℝ)`. -/
def R : A →ₗ[ℝ] ℝ := Complex.reLm.comp (ψ.val.toLinearMap.restrictScalars ℝ)

theorem R_eq (x : A) : ψ.R x = (ψ.val x).re := rfl

theorem mono {x y : A} (h : x ≤ y) : ψ.R x ≤ ψ.R y := Complex.re_le_re (ψ.val.mono h)

theorem nonneg {x : A} (h : 0 ≤ x) : 0 ≤ ψ.R x := by
  simpa using ψ.mono h

theorem R_star (x : A) : ψ.R (star x) = ψ.R x := by
  rw [R_eq, map_star, Complex.star_def, Complex.conj_re, R_eq]

theorem norm_eq_R {x : A} (h : 0 ≤ x) : ‖ψ.val x‖ = ψ.R x := by
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re
    (Complex.norm_of_nonneg' (map_nonneg ψ.val h)))

theorem square_bound (x : A) : ψ.R (star x * x) ≤ ‖x‖ ^ 2 := by
  have h := ψ.mono (CStarAlgebra.star_mul_le_algebraMap_norm_sq x)
  rwa [Algebra.algebraMap_eq_smul_one, map_smul, ψ.R_eq 1, ψ.one,
    Complex.one_re, smul_eq_mul, mul_one] at h

theorem jensen (x : A) : ‖ψ.val x‖ ^ 2 ≤ ψ.R (star x * x) := by
  have h := PositiveLinearMap.norm_map_star_mul_sq_le ψ.val 1 x
  simpa only [star_one, one_mul, ψ.one, norm_one, ψ.norm_eq_R (star_mul_self_nonneg x)] using h

theorem contractive (x : A) : ‖ψ.val x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (ψ.jensen x).trans (ψ.square_bound x)

theorem R_le (x : A) : ψ.R x ≤ ‖x‖ := (Complex.re_le_norm _).trans (ψ.contractive x)

theorem young (t : ℝ) (ht : 0 ≤ t) {x y : A} (hx : IsSelfAdjoint x)
    (hy : ‖y‖ ^ 2 ≤ 3) :
    t * (2 * ψ.R (x * y)) ≤ ψ.R (x * x) + 3 * t ^ 2 := by
  have h := PositiveLinearMap.norm_map_star_mul_sq_le ψ.val x y
  rw [ψ.norm_eq_R (star_mul_self_nonneg x), ψ.norm_eq_R (star_mul_self_nonneg y),
    hx.star_eq] at h
  have hxy := h.trans (mul_le_mul_of_nonneg_left ((ψ.square_bound y).trans hy)
    (ψ.nonneg hx.mul_self_nonneg))
  have h₁ : ψ.R (x * y) ≤ ‖ψ.val (x * y)‖ := Complex.re_le_norm _
  linarith [sq_nonneg (‖ψ.val (x * y)‖ - 3 * t), mul_le_mul_of_nonneg_left h₁ ht]

end State

variable (m : Model D d) (w : Wires I D A)

private theorem tangent_sq_le (B : Mat d) :
    star (m.tangent B) * m.tangent B ≤
      (2 : ℂ) • (m.L * m.plain (star B * B) * m.L) := by
  have h : star m.L * m.L ≤ (2 : ℂ) • (1 : Mat D) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, Complex.ofReal_ofNat]
      using (CStarAlgebra.norm_le_iff_le_algebraMap _ (show (0 : ℝ) ≤ 2 by norm_num)
        (star_mul_self_nonneg m.L)).mp (by rw [CStarRing.norm_star_mul_self, ← sq]; exact m.lower)
  have h₁ := star_left_conjugate_le_conjugate h (m.signed B * m.L)
  rw [mul_smul_comm, mul_one, smul_mul_assoc, star_mul (m.signed B), m.selfL.star_eq] at h₁
  rw [← m.pair, ← m.adjoint]
  simpa only [m.tangent_apply, star_mul, m.selfL.star_eq, mul_assoc] using h₁

theorem diagonal_le (U : Mat d) (hU : star U * U = 1) (a : d) :
    (∑ b, star (m.tangent (U * e a b)) * m.tangent (U * e a b)) ≤
      (2 : ℂ) • (m.L * m.plain 1 * m.L) := by
  apply (Finset.sum_le_sum fun b _ => tangent_sq_le m (U * e a b)).trans
  have hu (b : d) : star (U * e a b) * (U * e a b) = e b b := by
    rw [star_mul, star_e, ← mul_assoc, mul_assoc _ (star U) U, hU, mul_one, e_mul_e]
  simp only [hu, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sum_e, le_refl]

theorem diagonal_cost (ψ : State A) (i : I) (U : Mat d) (hU : star U * U = 1) (a : d) :
    (∑ b, ψ.R (star (w.put i (m.tangent (U * e a b))) *
      w.put i (m.tangent (U * e a b)))) ≤ 4 := by
  simp only [← map_star, ← map_mul, ← map_sum]
  apply (ψ.mono (OrderHomClass.mono (w.put i) (diagonal_le m U hU a))).trans
  apply (ψ.R_le _).trans
  apply (NonUnitalStarAlgHom.norm_apply_le _ _).trans
  rw [norm_smul, Complex.norm_ofNat]
  have hp := ((IsStarProjection.one (Mat d)).map m.plain).norm_le
  have hb := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg m.L))
  have hc := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg m.L))
  nlinarith only [hc, m.lower]


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
