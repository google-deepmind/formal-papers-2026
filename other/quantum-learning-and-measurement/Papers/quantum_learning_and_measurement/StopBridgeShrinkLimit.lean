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

public import Papers.quantum_learning_and_measurement.StopBridgeShrink

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

theorem Disk.error_limit (hf : Disk f) (hr : band r) :
    Tendsto (fun s => errorIntegral (shrink f s) r) (𝓝[<] 1) (𝓝 (errorIntegral f r)) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (residual_continuous.comp_continuousOn hf.continuous)
  have hi : Integrable (fun t => radial r t * C) angles :=
    radial_integrable (u:=fun _ => C) hr
      (ContinuousOn.circleIntegrable zero_le_one continuousOn_const)
  unfold errorIntegral
  apply tendsto_integral_filter_of_dominated_convergence (fun t => radial r t * C) _ _ hi
  · refine .of_forall fun t => ?_
    have ht := hf.pointwise (sphere_subset_closedBall (circle_sphere t))
    exact ((residual_continuous.tendsto _).comp ht).const_mul _
  · exact .of_forall fun s =>
      (error_integrable (AnalyticOnNhd.continuousOn (hf.shrunk s)) hr).aestronglyMeasurable
  filter_upwards [band_eventual] with s hs
  refine .of_forall fun t => ?_
  rw [norm_mul,Real.norm_eq_abs (radial r t),abs_of_nonneg (radial_nonneg hr t),
    shrink,ite_eq_left hs]
  exact mul_le_mul_of_nonneg_left (hC _ (ball_subset_closedBall
    (enter hs (sphere_subset_closedBall (circle_sphere t))))) (radial_nonneg hr t)

theorem Disk.fatou (hf : Disk f) (r : ℝ) :
    approached (loss f) r ≤ liminf (fun s => approached (loss (shrink f s)) r) (𝓝[<] 1) := by
  have hm (s : ℝ) : Measurable (loss (shrink f s)) :=
    (continuous_entropy.comp (boundary_continuous
      (AnalyticOnNhd.continuousOn (hf.shrunk s)))).measurable
  have hh (s : ℝ) := (radial_measurable r).ennreal_ofReal.mul (hm s)
  refine le_trans ?_ (lintegral_liminf_le (μ:=angles) (u:=𝓝[<] (1:ℝ)) hh)
  refine lintegral_mono fun t => ?_
  exact (ENNReal.Tendsto.const_mul (hf.loss_limit t)
    (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.ge

theorem Disk.mean (hf : Disk f) (hr : band r) (hn : f r ≠ 0) :
    approached (loss f) r ≤ ENNReal.ofReal (errorIntegral f r + correction f r) := by
  have hl := ENNReal.tendsto_ofReal ((hf.error_limit hr).add (hf.offset_limit hr hn))
  refine (hf.fatou r).trans ((liminf_le_liminf ?_).trans_eq hl.liminf_eq)
  filter_upwards [(hf.pointwise (ball_subset_closedBall hr.ball)).eventually
    (eventually_ne_nhds hn)] with s hs
  exact analytic_mean (hf.shrunk s) hr hs

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
