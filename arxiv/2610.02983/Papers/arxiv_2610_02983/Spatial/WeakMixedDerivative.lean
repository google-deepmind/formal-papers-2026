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

public import Papers.arxiv_2610_02983.Spatial.SpatialTestDerivative

/-! Commutation of two genuine L² weak derivatives, deduced from all
original smooth tests, without assuming classical derivatives of the state. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.IsWeakSpatialDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set E} {e f : E} {u ue uf uef ufe : Lp ℝ 2 ν}

theorem mixed_commute (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (he : IsWeakSpatialDerivative ν S e u ue)
    (hf : IsWeakSpatialDerivative ν S f u uf)
    (hef : IsWeakSpatialDerivative ν S f ue uef)
    (hfe : IsWeakSpatialDerivative ν S e uf ufe) : uef=ufe := by
  apply sub_eq_zero.mp
  apply spatial_eq_zero_of_tests hS hν
  intro φ
  have he' := he (φ.derivativeTest f)
  have hf' := hf (φ.derivativeTest e)
  rw [φ.derivativeTest_toLp] at he' hf'
  rw [φ.derivativeTest_derivativeLp_commute f e ν] at he'
  rw [inner_sub_left]
  have h1 := hef φ
  have h2 := hfe φ
  linarith

end Papers.arxiv_2610_02983.IsWeakSpatialDerivative
