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

public import Papers.quantum_learning_and_measurement.LearnBridgeTensors
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inverting a positive operator on its support

These operations are defined also for zero eigenvalues and allow the
measurement to be constructed without a choice of eigenbasis.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {A B P Q : Mat D}

/-- `whiten` is given by `cfc (fun x : ℝ => Real.sqrt x⁻¹) A`. -/
def whiten (A : Mat D) := cfc (fun x : ℝ => Real.sqrt x⁻¹) A

/-- `supp` is given by `whiten A * A * whiten A`. -/
def supp (A : Mat D) := whiten A * A * whiten A

theorem whiten_self (A : Mat D) : IsSelfAdjoint (whiten A) :=
  cfc_predicate _ _

theorem whiten_comm (h : Commute A B) : Commute (whiten A) B :=
  h.cfc_real _

theorem supp_comm (h : Commute A B) : Commute (supp A) B :=
  ((whiten_comm h).mul_left h).mul_left (whiten_comm h)

theorem supp_mul (ha : 0 ≤ A) : supp A * A = A := by
  let f : ℝ → ℝ := fun x => Real.sqrt x⁻¹
  have cont (g : ℝ → ℝ) := A.finite_real_spectrum.continuousOn g
  have hid : cfc (id : ℝ → ℝ) A = A := cfc_id ℝ A ha.isSelfAdjoint
  have he : cfc (fun x => f x * id x * f x * id x) A = cfc (id : ℝ → ℝ) A := by
    apply cfc_congr
    intro x hx
    have hx₀ : 0 ≤ x := spectrum_nonneg_of_nonneg ha hx
    simp only [id, f]
    rw [mul_right_comm _ x (Real.sqrt x⁻¹), ← sq, Real.sq_sqrt (inv_nonneg.mpr hx₀)]
    by_cases hz : x = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ hz, one_mul]
  rw [cfc_mul _ _ _ (cont _) (cont _), cfc_mul _ _ _ (cont _) (cont _),
    cfc_mul _ _ _ (cont _) (cont _), hid] at he
  exact he

theorem supp_self (A : Mat D) (ha : 0 ≤ A) : IsSelfAdjoint (supp A) := by
  unfold IsSelfAdjoint supp
  rw [star_mul, star_mul, (whiten_self A).star_eq, ha.isSelfAdjoint.star_eq, mul_assoc]

theorem mul_supp (ha : 0 ≤ A) : A * supp A = A :=
  (supp_comm (Commute.refl A)).symm.eq.trans (supp_mul ha)

theorem supp_minimal (h : B * A = A) : B * supp A = supp A := by
  rw [supp, (whiten_comm (Commute.refl A)).eq, ← mul_assoc, ← mul_assoc, h]

theorem supp_projection (ha : 0 ≤ A) : IsStarProjection (supp A) :=
  ⟨supp_minimal (supp_mul ha), supp_self A ha⟩

theorem supp_annihilate (h : B * A = 0) : B * supp A = 0 := by
  rw [supp, (whiten_comm (Commute.refl A)).eq, ← mul_assoc, ← mul_assoc, h,
    zero_mul, zero_mul]

omit [DecidableEq D] in
theorem adjoint_absorb (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (h : P * Q = Q) : Q * P = Q := by
  simpa only [star_mul, hp.star_eq, hq.star_eq] using congrArg star h

omit [DecidableEq D] in
theorem subtract_projection (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : P * Q = Q) : IsStarProjection (P - Q) := by
  refine ⟨?_, hp.isSelfAdjoint.sub hq.isSelfAdjoint⟩
  have h' := adjoint_absorb hp.isSelfAdjoint hq.isSelfAdjoint h
  have hp' : P * P = P := hp.isIdempotentElem
  have hq' : Q * Q = Q := hq.isIdempotentElem
  unfold IsIdempotentElem
  rw [sub_mul, mul_sub, mul_sub, hp', h, h', hq', sub_self, sub_zero]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
