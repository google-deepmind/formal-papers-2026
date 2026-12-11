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
public import Papers.arxiv_2610_02983.Continuous.FrozenErrorResidual
public import Papers.arxiv_2610_02983.Continuous.NormDomination

/-! Identify the actual weak-trajectory and Euler error function with its
Bochner L² class. The continuous representative keeps the original H traces. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983.SpatialProfile
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Ω} (ρ : SpatialProfile ν) (g : TimeGrid) (w : TimeWeight) (τ : ℝ)
  (hq : AEStronglyMeasurable w.q g.timeMeasure)

theorem timeMap_bochnerNorm (f : Lp (Lp E 2 ν) 2 g.timeMeasure) :
    bochnerL2Norm g.timeMeasure (fun t => (ρ.multiplier w τ t).map (f t)) =
      ‖ρ.timeMap g w τ hq f‖ :=
  (bochnerL2Norm_congr_ae (ρ.timeMap_ae g w τ hq f).symm).trans (bochnerL2Norm_coe _)

theorem timeMap_extension_bochnerNorm (s : Orientation) (u : g.Sequence (Lp E 2 ν)) :
    bochnerL2Norm g.timeMeasure (fun t => (ρ.multiplier w τ t).map (s.extension g u t)) =
      ‖ρ.timeMap g w τ hq (s.extensionLp g u)‖ := by
  apply (bochnerL2Norm_congr_ae ?_).trans (ρ.timeMap_bochnerNorm g w τ hq (s.extensionLp g u))
  exact (s.extensionLp_ae g u).symm.mono fun t ht => congrArg _ ht
end Papers.arxiv_2610_02983.SpatialProfile

namespace Papers.arxiv_2610_02983.CoerciveForm.PeriodicGraph
variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {b : CoerciveForm H W} {g : TimeGrid} (p : b.PeriodicGraph g)

/-- The Euler nodes and the periodic trajectory solving the discrete and continuous equations
for the same frozen data. -/
@[expose]
def frozenEulerPair (s : Orientation) (μ : g.Sequence ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (f : g.Sequence H) (hp : b.evolution g s (s.frozenMultiplier g μ) p = s.extensionLp g f) :
    FrozenEulerPair g s μ b.operator f where
  nodes := b.eulerSolution g s μ hμ f
  trajectory := p.toTrajectory
  discrete_equation := b.eulerSolution_equation g s μ hμ f
  continuous_equation := by
    filter_upwards [(b.evolution_eq_iff g s (s.frozenMultiplier g μ) p (s.extensionLp g f)).mp hp,
      s.extensionLp_ae g f] with t ht hf
    exact ht.trans hf
end Papers.arxiv_2610_02983.CoerciveForm.PeriodicGraph

namespace Papers.arxiv_2610_02983.CoerciveForm.PeriodicGraph
variable {d : ℕ} {ν : Measure (SpatialCoordinates d)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {b : CoerciveForm (Lp ℝ 2 ν) W} {g : TimeGrid} (p : b.PeriodicGraph g)
  (ρ : SpatialProfile ν) (w : TimeWeight) (τ : ℝ)
  (hq : AEStronglyMeasurable w.q g.timeMeasure)

theorem weighted_derivative_bochnerNorm :
    bochnerL2Norm g.timeMeasure (fun t => (ρ.multiplier w τ t).map (p.toTrajectory.derivative t)) =
      ‖ρ.timeMap g w τ hq p.derivative‖ := ρ.timeMap_bochnerNorm g w τ hq p.derivative

theorem weighted_error_bochnerNorm (s : Orientation) (u : g.Sequence (Lp ℝ 2 ν)) :
    bochnerL2Norm g.timeMeasure (fun t => (ρ.multiplier w τ t).map
      (p.toTrajectory.value t - s.extension g u t)) =
      ‖ρ.timeMap g w τ hq (g.pathL2 p.path - s.extensionLp g u)‖ := by
  apply (bochnerL2Norm_congr_ae ?_).trans
    (ρ.timeMap_bochnerNorm g w τ hq (g.pathL2 p.path - s.extensionLp g u))
  filter_upwards [g.pathL2_ae p.path,s.extensionLp_ae g u,
    Lp.coeFn_sub (g.pathL2 p.path) (s.extensionLp g u)] with t hv hu hs
  simp only [Pi.sub_apply] at hs
  rw [hs,hv,hu]
  rfl
end Papers.arxiv_2610_02983.CoerciveForm.PeriodicGraph
