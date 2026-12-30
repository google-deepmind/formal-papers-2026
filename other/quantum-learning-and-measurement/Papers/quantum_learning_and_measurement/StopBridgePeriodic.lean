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

public import Papers.quantum_learning_and_measurement.StopBridgeCircle

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}


/-- `shift` is given by `P i (θ+t)`. -/
def shift {α : Type} (P : Ω → ℝ → α) (θ : ℝ) (i : Ω) (t : ℝ) := P i (θ+t)

/-- Fields of `Model` for the companion construction: `smooth`, `total`, `periodic`,
`information`. -/
structure Model (P : Ω → ℝ → ℝ) (J : ℝ) : Prop where
  /-- `Model.smooth` has type `∀ θ, Smooth (shift P θ)`. -/
  smooth : ∀ θ, Smooth (shift P θ)
  /-- `Model.total` has type `∀ θ, ∑ i, P i θ = 1`. -/
  total : ∀ θ, ∑ i, P i θ = 1
  /-- `Model.periodic` has type `∀ i, Function.Periodic (P i) (2*π)`. -/
  periodic : ∀ i, Function.Periodic (P i) (2*π)
  /-- `Model.information` has type `∀ θ, StopFilter.information (shift P θ) ≤ J`. -/
  information : ∀ θ, StopFilter.information (shift P θ) ≤ J

/-- `risk` is given by `∑ i, d (g i - θ) * P i θ`. -/
def risk (d : ℝ → ℝ) (P : Ω → ℝ → ℝ) (g : Ω → ℝ) (θ : ℝ) :=
  ∑ i, d (g i - θ) * P i θ

/-- `bias` is given by `∑ i, Real.sin (g i - θ) * P i θ`. -/
def bias (P : Ω → ℝ → ℝ) (g : Ω → ℝ) (θ : ℝ) :=
  ∑ i, Real.sin (g i - θ) * P i θ

/-- `cross` is given by `∑ i, Real.sin (g i - θ) * deriv (P i) θ`. -/
def cross (P : Ω → ℝ → ℝ) (g : Ω → ℝ) (θ : ℝ) :=
  ∑ i, Real.sin (g i - θ) * deriv (P i) θ

namespace Model

theorem nonneg (h : Model P J) (i : Ω) (θ : ℝ) : 0 ≤ P i θ := by
  simpa only [shift,add_zero] using (h.smooth θ).nonneg i 0

theorem bound_nonneg (h : Model P J) : 0 ≤ J :=
  (h.smooth 0).information_nonneg.trans (h.information _)

theorem diff (h : Model P J) (i : Ω) (θ : ℝ) : DifferentiableAt ℝ (P i) θ := by
  have hd := (h.smooth θ).diff i
  have ht : DifferentiableAt ℝ (fun t => t - θ) θ :=
    ((hasDerivAt_id' θ).sub_const θ).differentiableAt
  have he : (shift P θ i) ∘ (fun t => t - θ) = P i :=
    funext fun t => by simp [shift]
  rw [← he]
  exact DifferentiableAt.comp θ (by simpa using hd) ht

theorem risk_continuous (h : Model P J) (g : Ω → ℝ) :
    Continuous (risk chord P g) := by
  unfold risk
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
    (continuous_const.sub continuous_id')))).mul (show Differentiable ℝ (P i) from h.diff
        i).continuous

theorem bias_deriv (h : Model P J) (g : Ω → ℝ) (θ : ℝ) :
    HasDerivAt (bias P g) (cross P g θ - 1 + risk chord P g θ / 2) θ := by
  have hd := HasDerivAt.fun_sum (u := univ) fun i _ =>
    (((hasDerivAt_id' θ).const_sub (g i)).sin).fun_mul (h.diff i θ).hasDerivAt
  refine hd.congr_deriv ?_
  rw [cross,risk,← h.total θ,Finset.sum_div,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [chord,h.total]; ring

theorem bias_periodic (h : Model P J) (g : Ω → ℝ) : Function.Periodic (bias P g) (2*π) := by
  intro θ
  unfold bias
  exact sum_congr rfl fun i _ => by rw [← sub_sub,Real.sin_sub_two_pi,h.periodic i θ]

variable {d : ℝ → ℝ}

theorem risk_sandwich (h : Model P J) (hd : Loss d) (g : Ω → ℝ) (θ : ℝ) :
    0 ≤ risk chord P g θ ∧ risk chord P g θ ≤ risk d P g θ ∧ risk d P g θ ≤ π^2 := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (chord_nonneg _) (h.nonneg i θ),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd.lower _) (h.nonneg i θ),?_⟩
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd.upper _ |>.trans
    (angle_loss.bounded _)) (h.nonneg i θ)).trans_eq (by rw [← Finset.mul_sum,h.total,mul_one])

theorem score_sq (h : Model P J) (g : Ω → ℝ) (θ : ℝ) :
    cross P g θ ^ 2 ≤ J * risk chord P g θ := by
  have hs := (h.smooth θ).score_product (fun i => Real.sin (g i - θ))
  have he (i : Ω) : deriv (shift P θ i) 0 = deriv (P i) θ := by
    rw [show shift P θ i = fun t => P i (θ+t) from rfl,deriv_comp_const_add,add_zero]
  simp only [he] at hs
  refine hs.trans ?_
  rw [mul_comm]
  apply mul_le_mul (h.information _)
  · simp only [shift,add_zero]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (chord_lower _) (h.nonneg i _)
  · exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ((h.smooth θ).nonneg i _)
  exact h.bound_nonneg

end Model
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
