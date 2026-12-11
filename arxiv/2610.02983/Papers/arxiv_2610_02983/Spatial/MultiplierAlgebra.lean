module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.WeightedL2

/-! Algebra of actual bounded multiplication operators on L² equivalence classes. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983.BoundedMultiplier
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The constant multiplier with value and bound one. -/
@[expose] def one : BoundedMultiplier ν where
  value := fun _ => 1
  measurable := aestronglyMeasurable_const
  bound := 1
  bound_nonneg := zero_le_one
  bounded := Filter.Eventually.of_forall fun _ => by simp

/-- The pointwise product of bounded multipliers, with bound given by the product of their
bounds. -/
@[expose] def mul (w a : BoundedMultiplier ν) : BoundedMultiplier ν where
  value := fun x => w.value x * a.value x
  measurable := w.measurable.mul a.measurable
  bound := w.bound*a.bound
  bound_nonneg := mul_nonneg w.bound_nonneg a.bound_nonneg
  bounded := by
    filter_upwards [w.bounded, a.bounded] with x hw ha
    rw [abs_mul]
    exact mul_le_mul hw ha (abs_nonneg _) w.bound_nonneg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem one_map (u : Lp E 2 ν) : (one (ν := ν)).map u = u := by
  apply Lp.ext
  filter_upwards [(one (ν := ν)).map_ae u] with x hx
  simpa [one] using hx

theorem one_seminorm (u : Lp E 2 ν) : (one (ν := ν)).seminorm u = ‖u‖ := by
  change ‖(one (ν := ν)).map u‖ = ‖u‖
  rw [one_map]

theorem mul_map (w a : BoundedMultiplier ν) (u : Lp E 2 ν) :
    (w.mul a).map u = w.map (a.map u) := by
  apply Lp.ext
  filter_upwards [(w.mul a).map_ae u, w.map_ae (a.map u), a.map_ae u] with x h1 h2 h3
  rw [h1, h2, h3]
  exact mul_smul _ _ _

theorem map_inverse (w a : BoundedMultiplier ν)
    (h : ∀ᵐ x ∂ν, w.value x * a.value x = 1) (u : Lp E 2 ν) :
    w.map (a.map u) = u := by
  apply Lp.ext
  filter_upwards [w.map_ae (a.map u), a.map_ae u, h] with x h1 h2 hx
  rw [h1, h2, ← mul_smul, hx, one_smul]
end Papers.arxiv_2610_02983.BoundedMultiplier
