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

public import Papers.quantum_learning_and_measurement.BlockHilbert
public import Papers.quantum_learning_and_measurement.BlockModel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bounded chart for the lower bound

Instead of discarding bad samples from a random matrix prior, use the map
X ↦ β Re(X (1+iX)⁻¹) on the Hermitian space. It stays in the operator-norm
ball and has large divergence throughout a Frobenius ball of radius √d/16.
The derivative in direction B before Hermitian projection is R B R.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ]

/-- `denom` is given by `1 + Complex.I • X`. -/
def denom (X : Mat d) := 1 + Complex.I • X

/-- `res` is given by `Ring.inverse (denom X)`. -/
def res (X : Mat d) := Ring.inverse (denom X)

theorem denominator_sq {X : Mat d} (hx : IsSelfAdjoint X) :
    star (denom X) * denom X = 1 + star X * X := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  simp only [denom, star_add, star_one, star_smul, hx.star_eq, hi, neg_smul,
    add_mul, mul_add, smul_add, smul_neg, one_mul, mul_one, neg_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul, Complex.I_mul_I, one_smul, neg_neg]
  abel

theorem unit_denom {X : Mat d} (hx : IsSelfAdjoint X) : IsUnit (denom X) := by
  have h : 1 ≤ star (denom X) * denom X := by
    rw [denominator_sq hx]
    exact le_add_of_nonneg_right (star_mul_self_nonneg _)
  exact (IsUnit.mul_iff.mp (isStrictlyPositive_one.of_le h).isUnit).2

theorem denom_res {X : Mat d} (hx : IsSelfAdjoint X) : denom X * res X = 1 :=
  Ring.mul_inverse_cancel _ (unit_denom hx)

theorem res_energy {X : Mat d} (hx : IsSelfAdjoint X) :
    star (res X) * res X + star (X * res X) * (X * res X) = 1 := by
  have h : star (denom X * res X) * (denom X * res X) = 1 := by
    rw [denom_res hx, star_one, mul_one]
  rw [star_mul, ← mul_assoc, mul_assoc _ (star (denom X)) (denom X), denominator_sq hx,
    mul_add, mul_one, add_mul] at h
  simpa only [star_mul, mul_assoc] using h

theorem norm_contraction {Y : Mat d} (h : star Y * Y ≤ 1) : ‖Y‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self,
    CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)]
  exact h

theorem res_norm {X : Mat d} (hx : IsSelfAdjoint X) : ‖res X‖ ≤ 1 :=
  norm_contraction ((le_add_of_nonneg_right (star_mul_self_nonneg _)).trans (res_energy hx).le)

/-- `raw` is given by `Complex.I • (res X - 1)`. -/
def raw (X : Mat d) : Mat d := Complex.I • (res X - 1)

theorem raw_eq {X : Mat d} (hx : IsSelfAdjoint X) : raw X = X * res X := by
  have h := denom_res hx
  rw [denom, add_mul, one_mul, smul_mul_assoc] at h
  have h' : res X - 1 = -(Complex.I • (X * res X)) := by
    rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq h
  rw [raw, h', smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

theorem raw_norm {X : Mat d} (hx : IsSelfAdjoint X) : ‖raw X‖ ≤ 1 := by
  rw [raw_eq hx]
  exact norm_contraction ((le_add_of_nonneg_left (star_mul_self_nonneg _)).trans (res_energy hx).le)

theorem res_close {X : Mat d} (hx : IsSelfAdjoint X) : hs (res X - 1) ≤ hs X := by
  have he : hs (raw X) = hs (res X - 1) := by
    have hi : star Complex.I = -Complex.I := Complex.conj_I
    rw [raw, hs, star_smul, hi, smul_mul_assoc, mul_smul_comm, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, hs]
  rw [← he, raw_eq hx]
  exact hs_right (res_norm hx) _

theorem trace_res_lower {X : Mat d} (hx : IsSelfAdjoint X)
    (hball : hs X ≤ (Fintype.card d : ℝ) / 256) :
    7 / 8 * (Fintype.card d : ℝ) ^ 2 ≤ (Matrix.trace (res X) ^ 2).re := by
  let n : ℝ := Fintype.card d
  have hn : 0 ≤ n := by unfold n; positivity
  have h₀ := (norm_trace (res X - 1)).trans
    (mul_le_mul_of_nonneg_left ((res_close hx).trans hball) hn)
  rw [trace_sub, trace_one] at h₀
  have h₁ : ‖Matrix.trace (res X) - (Fintype.card d : ℂ)‖ ≤ n / 16 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ n / 16)]
    unfold n
    linarith only [h₀]
  have hre := (Complex.abs_re_le_norm _).trans h₁
  have him := (Complex.abs_im_le_norm _).trans h₁
  rw [Complex.sub_re, Complex.natCast_re, abs_le] at hre
  rw [Complex.sub_im, Complex.natCast_im, sub_zero] at him
  have hr : 15 * n / 16 ≤ (Matrix.trace (res X)).re := by
    unfold n at *
    linarith only [hre.1]
  have hr' := pow_le_pow_left₀ (by positivity) hr 2
  have hi := pow_le_pow_left₀ (abs_nonneg _) him 2
  rw [sq_abs] at hi
  rw [sq (Matrix.trace _), Complex.mul_re]
  unfold n at *
  linarith only [hr', hi]

/-- `chart` is given by `β • herm (raw X)`. -/
def chart (β : ℝ) (X : Mat d) : Mat d := β • herm (raw X)

theorem chart_self (β : ℝ) (X : Mat d) : IsSelfAdjoint (chart β X) :=
  IsSelfAdjoint.smul (star_trivial _) (herm_self _)

theorem chart_bound {X : Mat d} (hx : IsSelfAdjoint X) {β : ℝ} (hβ : 0 ≤ β) :
    ‖chart β X‖ ≤ β := by
  rw [chart, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
  exact mul_le_of_le_one_right hβ ((norm_herm _).trans (raw_norm hx))

theorem chart_admissible {X : Mat d} (hx : IsSelfAdjoint X) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2) : Admissible (chart β X) :=
  ⟨chart_self _ _, (chart_bound hx hβ).trans hβ'⟩

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
