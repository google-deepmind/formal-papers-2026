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

public import Papers.arxiv_2610_02983.Spatial.LipschitzWeakDerivative
public import Papers.arxiv_2610_02983.Spatial.FirstOrderSobolevJet
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Actual H¹ jets of every smooth compactly supported spatial test. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SpatialTest
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (φ : SpatialTest S)

theorem memLp_fderiv : MemLp (fderiv ℝ φ.value) 2 (volume.restrict S) :=
  (φ.smooth.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (φ.compact.fderiv ℝ)

/-- The L² class on S of the Fréchet derivative of the spatial test. -/
@[expose]
def fderivLp : Lp (SpatialCoordinates d →L[ℝ] ℝ) 2 (volume.restrict S) :=
  φ.memLp_fderiv.toLp (fderiv ℝ φ.value)

theorem fderivLp_ae : φ.fderivLp =ᵐ[volume.restrict S] fderiv ℝ φ.value := MemLp.coeFn_toLp _

/-- The first-order weak Sobolev jet of a spatial test, comprising its value and its Fréchet
derivative on S. -/
@[expose] def sobolevJet : WeakSobolevJet d 1 (volume.restrict S) S := by
  apply firstOrderJet (φ.toLp (volume.restrict S)) φ.fderivLp
  intro i
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.compact φ.smooth (by simp)
  apply weakSpatialDerivative_of_lipschitz hC _ _ _ (φ.toLp_ae (volume.restrict S))
  filter_upwards [OperatorMultiplier.const_map_ae
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)) φ.fderivLp,φ.fderivLp_ae]
        with x hx hd
  rw [hd] at hx
  exact hx.trans ((φ.smooth.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv).symm

theorem sobolevJet_value : WeakSobolevJet.value φ.sobolevJet = φ.toLp (volume.restrict S) :=
  firstOrderJet_value _ _ _

end Papers.arxiv_2610_02983.SpatialTest
