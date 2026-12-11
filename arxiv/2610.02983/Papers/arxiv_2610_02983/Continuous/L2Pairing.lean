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

public import Papers.arxiv_2610_02983.Continuous.TimeInterval
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space

/-! Vector-valued L² testing uses actual scalar test functions. It is a
continuous Hilbert pairing, so weak derivative identities pass to limits. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983
variable {α H : Type*} [MeasurableSpace α] (μ : Measure α)
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The continuous linear map sending a vector v to the L² function x ↦ φ(x) • v. -/
@[expose]
def scalarTensor (φ : Lp ℝ 2 μ) : H →L[ℝ] Lp H 2 μ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).flip.compLpL₂ 2 μ).flip φ

theorem scalarTensor_ae (φ : Lp ℝ 2 μ) (h : H) :
    scalarTensor μ φ h =ᵐ[μ] (fun t => φ t • h) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).flip h).coeFn_compLp φ

theorem inner_scalarTensor (f : Lp H 2 μ) (φ : Lp ℝ 2 μ) (h : H) :
    inner ℝ f (scalarTensor μ φ h) = ∫ t, φ t * inner ℝ (f t) h ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarTensor_ae μ φ h] with t ht
  rw [ht, real_inner_smul_right]

theorem integrable_scalar_smul (f : Lp H 2 μ) (φ : Lp ℝ 2 μ) :
    Integrable (fun t => φ t • f t) μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp φ).smul (Lp.memLp f))

variable [CompleteSpace H]

/-- The closed Hilbert pairing is exactly a test of the H-valued Bochner integral. -/
theorem inner_scalarTensor_integral (f : Lp H 2 μ) (φ : Lp ℝ 2 μ) (h : H) :
    inner ℝ f (scalarTensor μ φ h) = inner ℝ (∫ t, φ t • f t ∂μ) h := by
  rw [inner_scalarTensor]
  have he := (innerSL ℝ h).integral_comp_comm (integrable_scalar_smul μ f φ)
  simp only [innerSL_apply_apply, real_inner_smul_right] at he
  calc
    _ = ∫ t, φ t * inner ℝ h (f t) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        dsimp only
        rw [real_inner_comm h (f t)]
    _ = inner ℝ h (∫ t, φ t • f t ∂μ) := he
    _ = _ := real_inner_comm _ _

end Papers.arxiv_2610_02983
