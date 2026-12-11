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

public import Papers.arxiv_2610_02983.Spatial.SubdomainRestriction
public import Papers.arxiv_2610_02983.Spatial.LipschitzWeakDerivative
public import Papers.arxiv_2610_02983.Spatial.FirstOrderSobolevJet
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-! The genuine weak gradient of an affine L² representative is its
actual affine derivative. This applies to every weak H¹ state locally. -/
public noncomputable section

open MeasureTheory Set
open scoped NNReal
namespace Papers.arxiv_2610_02983
variable {d : ℕ} (p : SpatialCoordinates d →ᵃ[ℝ] ℝ)

/-- The continuous linear part of the scalar affine map, equal to its derivative. -/
@[expose] def affineScalarDerivative : SpatialCoordinates d →L[ℝ] ℝ :=
  (⟨p,p.continuous_of_finiteDimensional⟩ : SpatialCoordinates d →ᴬ[ℝ] ℝ).contLinear

theorem affineScalar_hasFDerivAt (x : SpatialCoordinates d) :
    HasFDerivAt p (affineScalarDerivative p) x :=
  (⟨p,p.continuous_of_finiteDimensional⟩ : SpatialCoordinates d →ᴬ[ℝ] ℝ).hasFDerivAt

theorem affineScalar_lipschitz : LipschitzWith ‖affineScalarDerivative p‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have he : p x-p y = affineScalarDerivative p (x-y) := (p.linear_apply_vsub x y).symm
  rw [he]
  exact (affineScalarDerivative p).le_opNorm (x-y)

theorem weakDerivative_eq_affine {S : Set (SpatialCoordinates d)} (hS : IsOpen S)
    [IsFiniteMeasure (volume.restrict S)] (e : SpatialCoordinates d)
    (u v : Lp ℝ 2 (volume.restrict S))
    (hu : u =ᵐ[volume.restrict S] p)
    (hw : IsWeakSpatialDerivative (volume.restrict S) S e u v) :
    v =ᵐ[volume.restrict S] (fun x => fderiv ℝ p x e) := by
  let c := affineScalarDerivative p e
  let w : Lp ℝ 2 (volume.restrict S) := (memLp_const c (p := 2) (μ :=
    volume.restrict S)).toLp (fun _ => c)
  have hc : w =ᵐ[volume.restrict S] (fun _ => c) := MemLp.coeFn_toLp _
  have hw' : IsWeakSpatialDerivative (volume.restrict S) S e u w := by
    apply weakSpatialDerivative_of_lipschitz (affineScalar_lipschitz p) e u w hu
    filter_upwards [hc] with x hx
    rw [hx,((affineScalar_hasFDerivAt p x).hasLineDerivAt e).lineDeriv]
  have he := hw.unique hS (ae_restrict_mem hS.measurableSet) hw'
  rw [he]
  filter_upwards [hc] with x hx
  rw [hx,(affineScalar_hasFDerivAt p x).fderiv]

theorem WeakSobolevJet.gradient_eq_affine {S : Set (SpatialCoordinates d)} (hS : IsOpen S)
    [IsFiniteMeasure (volume.restrict S)]
    (u : WeakSobolevJet d 1 (volume.restrict S) S)
    (hu : WeakSobolevJet.value u =ᵐ[volume.restrict S] p) :
    WeakSobolevJet.field 1 u =ᵐ[volume.restrict S] (fun x => derivativeOneFiber (fderiv ℝ p x))
      := by
  have hc (i : Fin d) : ∀ᵐ x ∂volume.restrict S,
      WeakSobolevJet.field 1 u x (Sym.oneEquiv i) =
        fderiv ℝ p x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    have hw : IsWeakSpatialDerivative (volume.restrict S) S (EuclideanSpace.basisFun (Fin d) ℝ i)
        (WeakSobolevJet.value u)
          (derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field 1 u)) :=
      WeakSobolevJet.field_weak_derivative u 0 Sym.nil i
    have he := weakDerivative_eq_affine p hS (EuclideanSpace.basisFun (Fin d) ℝ i) _ _ hu hw
    filter_upwards [he,derivativeComponent_ae (Sym.cons i Sym.nil) (WeakSobolevJet.field 1 u)]
        with x hx hd
    exact hd.symm.trans hx
  filter_upwards [ae_all_iff.mpr hc] with x hx
  ext α
  change WeakSobolevJet.field 1 u x α =
    fderiv ℝ p x (EuclideanSpace.basisFun (Fin d) ℝ (Sym.oneEquiv.symm α))
  simpa only [Equiv.apply_symm_apply] using hx (Sym.oneEquiv.symm α)

end Papers.arxiv_2610_02983
