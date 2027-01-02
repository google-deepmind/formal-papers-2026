/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Complex extension of a real analytic function near zero -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter FormalMultilinearSeries
open scoped Topology

/-- The real Taylor coefficients define a holomorphic germ that restricts to the original
real analytic function. Passing from real to complex scalars preserves their norms. -/
theorem exists_complex_germ_of_real_analytic {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ x : ℝ in 𝓝 0, F (x : ℂ) = (f x : ℂ) := by
  obtain ⟨p,hp⟩ := hf
  let q := ofScalars ℂ fun n ↦ (p.coeff n : ℂ)
  have hr : p.radius ≤ q.radius := radius_le_of_le fun n ↦ by simp [q]
  refine ⟨q.sum, (q.hasFPowerSeriesOnBall (hp.radius_pos.trans_le hr)).analyticAt, ?_⟩
  filter_upwards [hp.eventually_hasSum] with x hx
  have hs := Complex.hasSum_ofReal.mpr hx
  change (∑' n, q n (fun _ ↦ (x : ℂ))) = (f x : ℂ)
  simpa [q, mul_comm] using hs.tsum_eq

end Papers.arxiv_2612_50207.SphericalDesign
