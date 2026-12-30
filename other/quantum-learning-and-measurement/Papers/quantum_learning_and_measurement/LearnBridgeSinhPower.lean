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

public import Papers.quantum_learning_and_measurement.LearnBridgeSchurPower
public import Papers.quantum_learning_and_measurement.LearnBridgeSignLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summing the kernel inequalities for Gaussian sign rounding
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Law X} {Q : Law Y} {a u : X → E} {b : Y → E} {r c : ℝ}

theorem Law.hasSum (P : Law X) {f : ℕ → X → ℝ} {s : X → ℝ}
    (h : ∀ x, HasSum (fun n => f n x) (s x)) :
    HasSum (fun n => P.avg (f n)) (P.avg s) := by
  exact hasSum_sum (s := univ) (f := fun x n => P.p x * f n x) (fun x _ => (h x).mul_left (P.p x))

/-- `sinhForm` is given by `P.avg (fun x => P.avg (fun y => f x * f y * Real.sinh ⟪u x,u y⟫))`. -/
def sinhForm (P : Law X) (u : X → E) (f : X → ℝ) :=
  P.avg (fun x => P.avg (fun y => f x * f y * Real.sinh ⟪u x,u y⟫))

omit [FiniteDimensional ℝ E] in
theorem sinh_expansion (P : Law X) (u : X → E) (f : X → ℝ) :
    HasSum (fun n => quad P u f (2*n+1) / (2*n+1).factorial) (sinhForm P u f) := by
  unfold quad sinhForm
  simp_rw [div_eq_mul_inv, ← P.right]
  refine P.hasSum fun x => P.hasSum fun y => ?_
  simpa only [div_eq_mul_inv, mul_assoc] using
    (Real.hasSum_sinh ⟪u x,u y⟫).mul_left (f x * f y)

theorem sinh_bounds (hr : 0 < r) (hu : FrameBound P u r) (h : ∀ x, ‖u x‖ ≤ 1)
    (f : X → ℝ) :
    ‖vector P u f‖^2 ≤ sinhForm P u f ∧
    sinhForm P u f ≤ Real.exp 1 * (r * P.avg (fun x => f x^2)) := by
  have hs := sinh_expansion P u f
  have hp : 0 ≤ r * P.avg (fun x => f x^2) :=
    mul_nonneg hr.le (P.nonneg fun _ => sq_nonneg _)
  constructor
  · have h₀ := hs.summable.le_tsum 0 (fun j _ =>
      div_nonneg (powers hr hu h (2*j) f).1 (by positivity))
    rw [hs.tsum_eq] at h₀
    simpa [vector_square] using h₀
  · have he := (Real.hasSum_sinh 1).mul_right (r * P.avg (fun x => f x^2))
    have hle : Real.sinh 1 ≤ Real.exp 1 := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos 1, Real.exp_pos (-1)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hle hp)
    rw [← hs.tsum_eq, ← he.tsum_eq]
    apply hs.summable.tsum_le_tsum _ he.summable
    intro j
    rw [one_pow, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (powers hr hu h (2*j) f).2 (by positivity)

/-- `Rounded` is given by `(∀ i x, |g i x| ≤ 1) ∧ ∀ x y, R.avg (fun i => g i x * g i y) = Real.exp
(-1) * Real.sinh ⟪u x,u y⟫`. -/
def Rounded (u : X → E) (R : Law Y) (g : Y → X → ℝ) : Prop :=
  (∀ i x, |g i x| ≤ 1) ∧
  ∀ x y, R.avg (fun i => g i x * g i y) = Real.exp (-1) * Real.sinh ⟪u x,u y⟫

omit [FiniteDimensional ℝ E] in
theorem rounded_square {g : Y → X → ℝ} (h : Rounded u Q g) (P : Law X) (f : X → ℝ) :
    Q.avg (fun i => P.avg (fun x => f x * g i x)^2) =
      Real.exp (-1) * sinhForm P u f := by
  have he (i : Y) : P.avg (fun x => f x * g i x)^2 =
      P.avg (fun x => P.avg (fun y => f x * f y * (g i x * g i y))) := by
    rw [sq, ← P.right]
    apply P.avg_congr
    intro x
    rw [← P.left]
    exact P.avg_congr fun y => by ring
  simp_rw [he]
  rw [Q.comm]
  simp_rw [Q.comm P, Q.left, h.2]
  unfold sinhForm
  rw [← P.left]
  apply P.avg_congr
  intro x
  rw [← P.left]
  exact P.avg_congr fun y => by ring

theorem rounded_bounds {g : Y → X → ℝ} (h : Rounded u Q g)
    (hr : 0 < r) (hu : FrameBound P u r) (h₁ : ∀ x, ‖u x‖ ≤ 1) (f : X → ℝ) :
    Real.exp (-1) * ‖vector P u f‖^2 ≤ Q.avg (fun i => P.avg (fun x => f x*g i x)^2) ∧
    Q.avg (fun i => P.avg (fun x => f x*g i x)^2) ≤ r * P.avg (fun x => f x^2) := by
  rw [rounded_square h]
  obtain ⟨hl, hh⟩ := sinh_bounds hr hu h₁ f
  refine ⟨mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le,
    (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_⟩
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
