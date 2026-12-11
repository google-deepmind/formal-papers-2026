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
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Global weak H¹ membership from actual Lipschitz and a.e. derivative data. -/
public noncomputable section

open MeasureTheory Set
open scoped NNReal
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem weakSpatialDerivative_of_lipschitz_full {f : SpatialCoordinates d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (e : SpatialCoordinates d)
    (u v : Lp ℝ 2 (volume : Measure (SpatialCoordinates d)))
    (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] (fun x => lineDeriv ℝ f x e)) :
    IsWeakSpatialDerivative volume Set.univ e u v := by
  rw [IsWeakSpatialDerivative.iff_integral]
  intro φ
  obtain ⟨D,hφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.compact φ.smooth (by simp)
  have hi := hf.integral_lineDeriv_mul_eq (μ := volume) hφ φ.compact e
  have hd (x : SpatialCoordinates d) : lineDeriv ℝ φ.value x (-e) = -(fderiv ℝ φ.value x e) := by
    rw [((φ.smooth.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,map_neg]
  simp_rw [hd,neg_mul] at hi
  rw [integral_neg] at hi
  have huI : (∫ x, fderiv ℝ φ.value x e*u x) = ∫ x, fderiv ℝ φ.value x e*f x :=
    integral_congr_ae (hu.mono fun _ hx => by dsimp only; rw [hx])
  have hvI : (∫ x, φ.value x*v x) = ∫ x, lineDeriv ℝ f x e*φ.value x :=
    integral_congr_ae (hv.mono fun _ hx => by dsimp only at hx ⊢; rw [hx,mul_comm])
  rw [huI,hvI]
  linarith

/-- The global first-order weak jet of a Lipschitz function with prescribed `L²` value and
almost-everywhere derivative. -/
@[expose] def lipschitzGlobalJet {f : SpatialCoordinates d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (u : Lp ℝ 2 (volume : Measure (SpatialCoordinates d)))
    (A : Lp (SpatialCoordinates d →L[ℝ] ℝ) 2 (volume : Measure (SpatialCoordinates d)))
    (hu : u =ᵐ[volume] f) (hA : ∀ᵐ x ∂volume, HasFDerivAt f (A x) x) :
    WeakSobolevJet d 1 volume Set.univ := by
  apply firstOrderJet u A
  intro i
  apply weakSpatialDerivative_of_lipschitz_full hf _ _ _ hu
  filter_upwards [OperatorMultiplier.const_map_ae
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)) A,hA] with x hx hAx
  exact hx.trans (hAx.hasLineDerivAt _).lineDeriv.symm

theorem lipschitzGlobalJet_value {f : SpatialCoordinates d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (u : Lp ℝ 2 (volume : Measure (SpatialCoordinates d)))
    (A : Lp (SpatialCoordinates d →L[ℝ] ℝ) 2 (volume : Measure (SpatialCoordinates d)))
    (hu : u =ᵐ[volume] f) (hA : ∀ᵐ x ∂volume, HasFDerivAt f (A x) x) :
    WeakSobolevJet.value (lipschitzGlobalJet hf u A hu hA) = u := firstOrderJet_value _ _ _

end Papers.arxiv_2610_02983
