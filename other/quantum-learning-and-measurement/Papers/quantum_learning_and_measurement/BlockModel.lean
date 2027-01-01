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

public import Papers.quantum_learning_and_measurement.BlockCausal
public import Papers.quantum_learning_and_measurement.BlockCoordinates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing the weights and the √2 normalization

The local assumptions used by the swap proof follow from the Hermitian ball.
We construct the positive square root of X and prove the inverse bound by
multiplying out a single resolvent identity.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D κ : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [Fintype κ] [DecidableEq κ]

namespace Split

variable (s : Split D d) {H : Mat d}

/-- `base` is given by `1 + s.signed H`. -/
def base (H : Mat d) : Mat D := 1 + s.signed H

theorem base_nonneg (ha : Admissible H) : 0 ≤ s.base H := by
  have h₁ : IsSelfAdjoint (s.signed H) := by
    unfold IsSelfAdjoint
    rw [s.adjoint, ha.1.star_eq]
  have h₂ : ‖s.signed H‖ ≤ 1 := (s.signed_norm H).trans (ha.2.trans (by norm_num))
  have h₃ : algebraMap ℝ (Mat D) ‖s.signed H‖ ≤ 1 := by
    simpa only [map_one] using algebraMap_mono (Mat D) h₂
  exact neg_le_iff_add_nonneg'.mp
    ((neg_le_neg h₃).trans (IsSelfAdjoint.neg_algebraMap_norm_le_self _ h₁))

theorem base_unit (ha : Admissible H) : IsUnit (s.base H) := by
  have h : ‖-s.signed H‖ < 1 := by
    rw [norm_neg]
    exact (s.signed_norm H).trans_lt (ha.2.trans_lt (by norm_num))
  simpa only [sub_neg_eq_add, base] using isUnit_one_sub_of_norm_lt_one h

theorem base_upper (ha : Admissible H) : ‖s.base H‖ ≤ 3 / 2 := by
  apply (norm_add_le _ _).trans
  linarith only [(IsStarProjection.one (Mat D)).norm_le, s.signed_norm H, ha.2]

theorem inv_bound (ha : Admissible H) {M : Mat D} (hM : M * s.base H = 1) : ‖M‖ ≤ 2 := by
  rw [base, mul_add, mul_one] at hM
  have hnorm := norm_sub_le (1 : Mat D) (M * s.signed H)
  rw [← eq_sub_of_add_eq hM] at hnorm
  have hm := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((s.signed_norm H).trans ha.2) (norm_nonneg M))
  linarith only [hnorm, hm, (IsStarProjection.one (Mat D)).norm_le]

theorem sqrt_cancel (ha : Admissible H) :
    (CFC.sqrt (s.base H))⁻¹ * CFC.sqrt (s.base H) = 1 := by
  apply Matrix.nonsing_inv_mul
  rw [← Matrix.isUnit_iff_isUnit_det, ← isUnit_pow_iff (show 2 ≠ (0 : ℕ) by norm_num),
    CFC.sq_sqrt _ (s.base_nonneg ha)]
  exact s.base_unit ha

/-- `model` in realizing the weights and the √2 normalization. -/
def model (H : Mat d) (ha : Admissible H) : Model D d where
  toSplit := s
  S := CFC.sqrt (s.base H)
  L := (CFC.sqrt (s.base H))⁻¹
  selfS := (CFC.sqrt_nonneg _).isSelfAdjoint
  selfL := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.inv.isSelfAdjoint
  cancel := s.sqrt_cancel ha
  upper := by
    rw [← (CFC.sqrt_nonneg (s.base H)).isSelfAdjoint.norm_mul_self,
      CFC.sqrt_mul_sqrt_self _ (s.base_nonneg ha)]
    exact s.base_upper ha
  lower := by
    have hL := (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (s.base H))).isHermitian.inv.isSelfAdjoint
    rw [← hL.norm_mul_self]
    apply s.inv_bound ha
    conv_lhs => rhs; rw [← CFC.sqrt_mul_sqrt_self _ (s.base_nonneg ha)]
    rw [← mul_assoc, mul_assoc _ (CFC.sqrt (s.base H))⁻¹, s.sqrt_cancel ha, mul_one,
      s.sqrt_cancel ha]

theorem model_X (ha : Admissible H) : (s.model H ha).X = 1 + s.signed H :=
  CFC.sqrt_mul_sqrt_self _ (s.base_nonneg ha)

/-- `DoublesTrace` is given by `∀ B C, Matrix.trace (s.signed B * s.signed C) = 2 * Matrix.trace
(B * C)`. -/
def DoublesTrace : Prop :=
  ∀ B C, Matrix.trace (s.signed B * s.signed C) = 2 * Matrix.trace (B * C)

theorem isometry_doubles (J : Matrix D (Bool × d) ℂ) (hJ : Jᴴ * J = 1)
    (Z : Mat Bool) (hz : IsSelfAdjoint Z) (hzz : Z * Z = 1) :
    (Split.ofIsometry J hJ Z hz hzz).DoublesTrace :=
  Split.paired_trace J hJ Z hz hzz

/-- Directions used by the likelihood in BlockFisher. -/
def dir (B : Mat d) := (1 / Real.sqrt 2) • s.signed B

theorem dir_self {B : Mat d} (hB : IsSelfAdjoint B) : IsSelfAdjoint (s.dir B) := by
  unfold IsSelfAdjoint dir
  rw [star_smul, s.adjoint, hB.star_eq, star_trivial]

theorem dir_orth (hs : s.DoublesTrace) (q : Coordinates d κ) (a b : κ) :
    Matrix.trace (s.dir (q.H a) * s.dir (q.H b)) = if a = b then 1 else 0 := by
  rw [dir, dir, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, hs, q.orth,
    smul_smul, ← sq, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  split <;> norm_num [← Complex.coe_smul, smul_eq_mul]

end Split


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
