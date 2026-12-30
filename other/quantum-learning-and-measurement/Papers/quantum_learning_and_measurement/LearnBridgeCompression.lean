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

public import Papers.quantum_learning_and_measurement.LearnBridgeSupport
public import Papers.quantum_learning_and_measurement.BlockPositive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Weighted dimension comparison by a partial isometry

When restriction from one invariant subspace to another is injective,
the first has no larger trace weight under any positive matrix commuting
with both projections.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {P R X Y : Mat D}

omit [DecidableEq D] in
theorem trace_mono (hx : 0 ≤ X) (h : P ≤ R) :
    (Matrix.trace (P * X)).re ≤ (Matrix.trace (R * X)).re := by
  classical
  have ht := (Complex.nonneg_iff.mp (Registers.trace_positive (sub_nonneg.mpr h) hx)).1
  rwa [sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at ht

omit [DecidableEq D] in
theorem star_comm (hx : IsSelfAdjoint X) (h : Commute Y X) : Commute (star Y) X := by
  have e := congrArg star h.symm.eq
  change star Y * X = X * star Y
  simpa only [star_mul, hx.star_eq] using e

theorem restricted_support (hp : IsStarProjection P)
    (hin : ∀ B, B * P = B → B * R = 0 → B = 0) :
    supp (P * R * star (P * R)) = P := by
  let A := P * R
  let H := A * star A
  have hH : 0 ≤ H := mul_star_self_nonneg A
  have hep : P * A = A := by unfold A; rw [← mul_assoc, show P * P = P from hp.isIdempotentElem]
  have hph : P * H = H := by unfold H; rw [← mul_assoc, hep]
  have hps : P * supp H = supp H := supp_minimal hph
  let B := P - supp H
  have hbp : B * P = B := by
    unfold B
    rw [sub_mul, show P * P = P from hp.isIdempotentElem,
      adjoint_absorb hp.isSelfAdjoint (supp_self H hH) hps]
  have hbh : B * H = 0 := by unfold B; rw [sub_mul, hph, supp_mul hH, sub_self]
  have hbr : B * R = 0 := by
    rw [← hbp, mul_assoc]
    change B * A = 0
    rw [← mul_star_self_eq_zero, star_mul, ← mul_assoc, mul_assoc B A, hbh, zero_mul]
  exact (sub_eq_zero.mp (hin _ hbp hbr)).symm

omit [DecidableEq D] in
theorem weighted_compression (hp : IsStarProjection P) (hr : IsStarProjection R)
    (hx : 0 ≤ X) (hpx : Commute P X) (hrx : Commute R X)
    (hin : ∀ B, B * P = B → B * R = 0 → B = 0) :
    (Matrix.trace (P * X)).re ≤ (Matrix.trace (R * X)).re := by
  classical
  let A := P * R
  let H := A * star A
  let V := whiten H * A
  have hv : V * star V = P := by
    unfold V
    rw [star_mul, (whiten_self H).star_eq, ← mul_assoc, mul_assoc (whiten H) A]
    exact restricted_support hp hin
  have hvr : V * R = V := by
    unfold V A
    rw [mul_assoc, mul_assoc, show R * R = R from hr.isIdempotentElem]
  have hpa : P * A = A := by unfold A; rw [← mul_assoc, show P * P = P from hp.isIdempotentElem]
  have hph : P * H = H := by unfold H; rw [← mul_assoc, hpa]
  have hh : Commute H P :=
    (adjoint_absorb hp.isSelfAdjoint (mul_star_self_nonneg A).isSelfAdjoint hph).trans hph.symm
  have hpv : P * V = V := by unfold V; rw [← mul_assoc, ← (whiten_comm hh).eq, mul_assoc, hpa]
  have hq : IsStarProjection (star V * V) := by
    constructor
    · unfold IsIdempotentElem
      rw [mul_assoc, ← mul_assoc V, hv, hpv]
    · exact IsSelfAdjoint.star_mul_self _
  have hqle : star V * V ≤ R := by
    have he : star V * V * R = star V * V := by rw [mul_assoc, hvr]
    have he' : R * (star V * V) = star V * V := by
      simpa only [star_mul, hr.isSelfAdjoint.star_eq, star_star] using congrArg star he
    exact sub_nonneg.mp (subtract_projection hr hq he').nonneg
  have hax : Commute A X := hpx.mul_left hrx
  have hvx : Commute V X :=
    (whiten_comm (hax.mul_left (star_comm hx.isSelfAdjoint hax))).mul_left hax
  have he : Matrix.trace (P * X) = Matrix.trace (star V * V * X) := by
    calc
      _ = Matrix.trace (V * star V * X) := by rw [hv]
      _ = Matrix.trace (star V * X * V) := by rw [trace_mul_cycle (star V) X V]
      _ = _ := by rw [mul_assoc, ← hvx.eq, ← mul_assoc]
  rw [he]
  exact trace_mono hx hqle


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
