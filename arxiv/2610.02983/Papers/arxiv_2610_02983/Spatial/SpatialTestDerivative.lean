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

public import Papers.arxiv_2610_02983.Spatial.WeakDerivativeUnique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Differentiating an actual compactly supported smooth test retains its
support. The two classical test derivatives commute as actual L² classes. -/
public noncomputable section

open MeasureTheory Set
open scoped ContDiff
namespace Papers.arxiv_2610_02983.SpatialTest
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E}

/-- The spatial test function obtained by differentiating in direction e. -/
@[expose] def derivativeTest (φ : SpatialTest S) (e : E) : SpatialTest S where
  value x := fderiv ℝ φ.value x e
  smooth := (φ.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := φ.compact.fderiv_apply ℝ e
  support := (tsupport_fderiv_apply_subset ℝ e).trans φ.support

theorem derivativeTest_toLp (φ : SpatialTest S) (e : E)
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν] :
    (φ.derivativeTest e).toLp ν = φ.derivativeLp ν e := by
  apply Lp.ext
  exact ((φ.derivativeTest e).toLp_ae ν).trans (φ.derivativeLp_ae ν e).symm

theorem derivativeTest_derivativeLp_commute (φ : SpatialTest S) (e f : E)
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν] :
    (φ.derivativeTest e).derivativeLp ν f = (φ.derivativeTest f).derivativeLp ν e := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ φ.value) := φ.smooth.fderiv_right (by simp)
  have he (x : E) (v w : E) :
      fderiv ℝ (fun y => fderiv ℝ φ.value y v) x w = fderiv ℝ (fderiv ℝ φ.value) x w v := by
    have h := fderiv_clm_apply (hdf.differentiable (by simp) x) (differentiableAt_const v)
    simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add] at h
    exact congrArg (fun A : E →L[ℝ] ℝ => A w) h
  apply Lp.ext
  filter_upwards [(φ.derivativeTest e).derivativeLp_ae ν f,
    (φ.derivativeTest f).derivativeLp_ae ν e] with x hx hy
  rw [hx,hy]
  change fderiv ℝ (fun y => fderiv ℝ φ.value y e) x f =
    fderiv ℝ (fun y => fderiv ℝ φ.value y f) x e
  rw [he,he]
  exact φ.smooth.contDiffAt.isSymmSndFDerivAt (by simp) f e

end Papers.arxiv_2610_02983.SpatialTest
