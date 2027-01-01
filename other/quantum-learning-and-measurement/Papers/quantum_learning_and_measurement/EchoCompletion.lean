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

public import Papers.quantum_learning_and_measurement.EchoTensor
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completing each matrix to a channel with the operator-norm weight
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.CombFactor
open scoped Kronecker

variable {m : ℕ} {n h : Type} [Fintype n] [DecidableEq n] [Fintype h]
  {K : Matrix h (Slots m n) ℂ}

omit [DecidableEq n] [Fintype n] in
theorem choi_positive (X : Mat n) : (choiOp X).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem complement_factor (X : Mat n) :
    ∃ Y : Mat n, Xᴴ * X + Yᴴ * Y = (‖X‖^2:ℝ) • (1 : Mat n) := by
  have ht := CStarAlgebra.star_mul_le_algebraMap_norm_sq X
  rw [Algebra.algebraMap_eq_smul_one] at ht
  let A := (‖X‖^2:ℝ) • (1 : Mat n) - Xᴴ * X
  have ha : 0 ≤ A := sub_nonneg.mpr ht
  have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  exact ⟨CFC.sqrt A, by rw [h,CFC.sqrt_mul_sqrt_self _ ha]; unfold A; abel⟩

theorem echo_completion (X : Mat n) :
    ∃ Y : Mat (n × n), Channel Y ∧ ((‖X‖^2:ℝ) • Y - choiOp X).PosSemidef := by
  by_cases hh : X = 0
  · subst X
    refine ⟨_,unitary_channel (1 : Mat n) (by simp),?_⟩
    have h0 : choiOp (0 : Mat n) = 0 := by
      ext i j
      simp [choiOp,vecMulVec,choiKet]
    simp [h0,Matrix.PosSemidef.zero]
  let a := ‖X‖^2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨B,hb⟩ := complement_factor X
  let P := choiOp X + choiOp B
  have hp : P.PosSemidef := (choi_positive X).add (choi_positive B)
  have ht : traceOut P = a • (1 : Mat n) := by
    have he : traceOut P = traceOut (choiOp X) + traceOut (choiOp B) := by
      ext i j
      simp [P,traceOut,Finset.sum_add_distrib]
    rw [he,choiOp,choiOp,fold_kets,fold_kets,← transpose_add,hb,
      transpose_smul,transpose_one]
  have he : a • (a⁻¹ • P) = P := by rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  refine ⟨a⁻¹ • P,⟨hp.smul (by positivity : (0:ℝ) ≤ a⁻¹),?_⟩,?_⟩
  · rw [← Complex.coe_smul,traceOut_smul,ht,Complex.coe_smul,smul_smul,
      inv_mul_cancel₀ ha.ne',one_smul]
  change (a • (a⁻¹ • P) - choiOp X).PosSemidef
  rw [he,show P = choiOp X + choiOp B by rfl,add_sub_cancel_left]
  exact choi_positive B

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
