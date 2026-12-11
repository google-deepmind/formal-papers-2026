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

public import Papers.arxiv_2610_02983.Weights.TimeL2Multiplier

/-! Genuine bounded linear weighted Bochner maps, and continuity of the manuscript time squares. -/
public noncomputable section

open MeasureTheory Filter
namespace Papers.arxiv_2610_02983.SpatialProfile
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Ω} (ρ : SpatialProfile ν) (g : TimeGrid) (w : TimeWeight) (τ : ℝ)
  (hq : AEStronglyMeasurable w.q g.timeMeasure)

/-- The continuous linear map on time-L² paths that applies the spatial Carleman multiplier at
each time. -/
@[expose]
def weightedTimeCLM : Lp (Lp E 2 ν) 2 g.timeMeasure →L[ℝ] Lp (Lp E 2 ν) 2 g.timeMeasure :=
  (ρ.timeMap g w τ hq).mkContinuous
    (max 1 (w.max^τ)*Real.exp (ρ.bound*w.max)) (ρ.timeMap_norm_le g w τ hq)


theorem timeSq_eq_weightedTimeCLM_norm_sq (s : ℝ) (u : Lp (Lp E 2 ν) 2 g.timeMeasure) :
    timeSq g w.q s (fun t => (ρ.multiplier w τ t).seminorm) u=
      ‖ρ.weightedTimeCLM g w (τ+s/2) hq u‖^2 :=
  ρ.timeSq_eq_norm_toLp_sq g w τ s hq (Lp.memLp u)

include hq in
theorem continuous_timeSq (s : ℝ) :
    Continuous (fun u : Lp (Lp E 2 ν) 2 g.timeMeasure =>
      timeSq g w.q s (fun t => (ρ.multiplier w τ t).seminorm) u) := by
  simp_rw [ρ.timeSq_eq_weightedTimeCLM_norm_sq g w τ hq s]
  exact ((ρ.weightedTimeCLM g w (τ+s/2) hq).continuous.norm).pow 2

end Papers.arxiv_2610_02983.SpatialProfile
