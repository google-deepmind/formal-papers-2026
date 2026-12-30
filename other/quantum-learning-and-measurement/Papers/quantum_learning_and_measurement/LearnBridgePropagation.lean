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

public import Papers.quantum_learning_and_measurement.LearnBridgeTimeComposition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Contractive Heisenberg evolution and its composition law
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l b r t a x : ℝ} {m n : ℕ}

/-- `toEffect` is given by `left (star U) * right U`. -/
def toEffect (U : Op E) : Action E := left (star U) * right U

theorem toEffect_apply (U X : Op E) :
    toEffect U X = star U * X * U := by
  rw [mul_assoc]
  rfl

theorem toEffect_mul (U V : Op E) : toEffect (U * V) = toEffect V * toEffect U := by
  apply ContinuousLinearMap.ext
  intro X
  change toEffect (U * V) X = toEffect V (toEffect U X)
  simp only [toEffect_apply, star_mul, mul_assoc]

theorem iso_le {U : Op E} (h : ContinuousLinearMap.adjoint U * U = 1) : ‖U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro e
  have he : inner ℂ (U e) (U e) = inner ℂ e e := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun L : Op E => inner ℂ e (L e)) h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have hs : ‖U e‖^2 = ‖e‖^2 := by exact_mod_cast he
  rw [one_mul]
  nlinarith [norm_nonneg e]

theorem toEffect_norm {U : Op E} (h : ‖U‖ ≤ 1) : ‖toEffect U‖ ≤ 1 := by
  refine (norm_mul_le (left (star U)) (right U)).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg (left (star U))) ((right_bound U).trans h)).trans ?_
  exact (left_bound _).trans ((norm_star U).le.trans h)

/-- `evolve` is given by `value (terms F l r) 1`. -/
def evolve (F : ℝ → Op E) (l r : ℝ) := value (terms F l r) 1

/-- `channel` is given by `toEffect (evolve F l r)`. -/
def channel (F : ℝ → Op E) (l r : ℝ) := toEffect (evolve F l r)

theorem channel_norm (h : Generator F a) (hs : Skew F) (hlr : l ≤ r) :
    ‖channel F l r‖ ≤ 1 :=
  toEffect_norm (iso_le (norm_preserving h hs hlr 1 (by simp)))

theorem channel_comp (h : Generator F a) (hl : l ≤ b) (hr : b ≤ r) :
    channel F l r = channel F l b * channel F b r := by
  rw [channel, evolve, value_comp h hl hr (by simp : |(1:ℝ)| ≤ 1), toEffect_mul]
  rfl

theorem channel_series (h : Generator F a) (hlr : l ≤ r) :
    channel F l r = value (sandwich (terms F l r) (terms F l r)) 1 := by
  apply ContinuousLinearMap.ext
  intro X
  have hu := h.controlled ContinuousLinearMap.norm_id_le hlr
  rw [channel, toEffect_apply, value_sandwich hu hu (by simp), ContinuousLinearMap.star_eq_adjoint]
  rfl


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
