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

public import Papers.arxiv_2610_02983.Spatial.PhysicalFiniteSpace
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Continuous diagonal families on the actual finite physical Hilbert space. -/
public noncomputable section

open Set
namespace Papers.arxiv_2610_02983.PhysicalFiniteSpace
variable {ι : Type*} [Fintype ι] {mass : ℝ} {hmass : 0 < mass}

/-- The continuous linear family that sends nodal coefficients to the corresponding diagonal
multiplier on the physical finite space. -/
@[expose] def multiplierFamily : (ι → ℝ) →L[ℝ]
    (PhysicalFiniteSpace ι mass hmass →L[ℝ] PhysicalFiniteSpace ι mass hmass) :=
  LinearMap.toContinuousLinearMap {
    toFun := multiplier
    map_add' := by
      intro b c
      apply ContinuousLinearMap.ext
      intro f
      apply valuesEquiv.injective
      funext i
      change (b i+c i)*f i=b i*f i+c i*f i
      ring
    map_smul' := by
      intro c b
      apply ContinuousLinearMap.ext
      intro f
      apply valuesEquiv.injective
      funext i
      change (c*b i)*f i=c*(b i*f i)
      ring }

theorem multiplierFamily_apply (b : ι → ℝ) (f : PhysicalFiniteSpace ι mass hmass) (i : ι) :
    multiplierFamily b f i=b i*f i := rfl

theorem multiplierFamily_hasDerivWithinAt (b : ℝ → ι → ℝ) (b' : ι → ℝ)
    (S : Set ℝ) (t : ℝ)
    (hb : ∀ i, HasDerivWithinAt (fun s => b s i) (b' i) S t) :
    HasDerivWithinAt (fun s => multiplierFamily (hmass := hmass) (b s))
      (multiplierFamily b') S t := by
  let L : (ι → ℝ) →L[ℝ]
      (PhysicalFiniteSpace ι mass hmass →L[ℝ] PhysicalFiniteSpace ι mass hmass) := multiplierFamily
  have hL : HasFDerivAt L L (b t) := L.hasFDerivAt
  have hb' : HasDerivWithinAt b b' S t := hasDerivWithinAt_pi.mpr hb
  exact HasFDerivAt.comp_hasDerivWithinAt (l := L) (l' := L) t hL hb'

end Papers.arxiv_2610_02983.PhysicalFiniteSpace
