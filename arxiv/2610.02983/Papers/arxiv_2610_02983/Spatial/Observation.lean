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

public import Papers.arxiv_2610_02983.Spatial.CellComparison

/-! The observation is restriction to a measurable spatial set inside the same L² space. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.BoundedMultiplier
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure Ω}

/-- The bounded multiplier equal to the indicator of the measurable set S. -/
@[expose] def cutoff (S : Set Ω) (hS : MeasurableSet S) : BoundedMultiplier ν where
  value := S.indicator (fun _ => (1:ℝ))
  measurable := aestronglyMeasurable_const.indicator hS
  bound := 1
  bound_nonneg := zero_le_one
  bounded := Filter.Eventually.of_forall fun x => by by_cases hx : x ∈ S <;> simp [hx]

/-- The observation seminorm obtained by restricting a field to S before applying the seminorm
of the multiplier w. -/
@[expose]
def observation (w : BoundedMultiplier ν) (S : Set Ω) (hS : MeasurableSet S) :
    Seminorm ℝ (Lp E 2 ν) := w.seminorm.comp (cutoff S hS).linearMap

theorem observation_le (w : BoundedMultiplier ν) (S : Set Ω) (hS : MeasurableSet S)
    (u : Lp E 2 ν) : w.observation S hS u ≤ w.seminorm u := by
  change ‖w.map ((cutoff S hS).map u)‖ ≤ ‖w.map u‖
  have hb : ‖w.map ((cutoff S hS).map u)‖ ≤ 1 * ‖w.map u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [w.map_ae ((cutoff S hS).map u), w.map_ae u, (cutoff S hS).map_ae u]
      with x hw hv hc
    rw [hw, hv, hc]
    by_cases hx : x ∈ S <;> simp [cutoff, hx]
  simpa only [one_mul] using hb
end Papers.arxiv_2610_02983.BoundedMultiplier

namespace Papers.arxiv_2610_02983.BoundedMultiplier
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ν : Measure Ω}

/-- The squared observation norm is exactly the integral on the observed region. -/
theorem observation_sq_integral (w : BoundedMultiplier ν) (S : Set Ω) (hS : MeasurableSet S)
    (u : Lp H 2 ν) :
    (w.observation S hS u)^2 = ∫ x in S, |w.value x|^2 * ‖u x‖^2 ∂ν := by
  change (w.seminorm ((cutoff S hS).map u))^2 = _
  rw [w.seminorm_sq_integral, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [(cutoff S hS).map_ae u] with x hx
  rw [hx]
  by_cases hh : x ∈ S <;> simp [cutoff, hh]
end Papers.arxiv_2610_02983.BoundedMultiplier

public noncomputable section
open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SpatialProfile
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ν : Measure Ω} [SFinite ν] (ρ : SpatialProfile ν)

/-- The same temporal comparison for the actual observed-region seminorm. -/
theorem observation_time_comparison {w : TimeWeight} {g : TimeGrid} {β : ℝ}
    (h : TimeWeightRegularity w g β) (S : Set Ω) (hS : MeasurableSet S)
    (s : Orientation) (τ a τStar : ℝ) (hτ : |τ + a / 2| ≤ τStar)
    (hm : β * g.dt * w.max ^ 2 ≤ 1 / 2) (hmw : (4 * β * (τStar + ρ.bound)) * g.dt * w.max ^ 2 ≤ 1)
    (u : g.Sequence (Lp H 2 ν)) :
    let p := fun t => (ρ.multiplier w τ t).observation S hS
    TimeSquareIntegrable g w.q a p (s.extension g u) ∧
      timeSq g w.q a p (s.extension g u) ≤ 9*g.powerSq (w.nodes g) a (fun i => p (g.nodeTime i)) u ∧
      g.powerSq (w.nodes g) a (fun i => p (g.nodeTime i)) u ≤
        9*timeSq g w.q a p (s.extension g u) :=
  ρ.powerSq_timeSq_comparison_comp h (BoundedMultiplier.cutoff S hS).linearMap s τ a τStar hτ hm hmw
      u
end Papers.arxiv_2610_02983.SpatialProfile

end
