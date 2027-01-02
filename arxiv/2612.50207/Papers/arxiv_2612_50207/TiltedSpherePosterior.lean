/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SpherePosteriorAveraging
public import Papers.arxiv_2612_50207.SphereCoordinateIntegration
import Mathlib.Tactic

/-! # Coordinate integration by parts for the tilted sphere posterior -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Metric Real

private theorem weighted_sphere_coordinate {d : ℕ} [NeZero d]
    (i : Fin d) (ℓ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hℓ : ContDiff ℝ 1 ℓ) (hf : ContDiff ℝ 1 f) :
    ((d : ℝ) - 1) * (∫ u, exp (ℓ u.val) * (u.val i * f u.val) ∂uniformSphereMeasure d) =
        ∫ u, exp (ℓ u.val) * ((fderiv ℝ f u.val) (EuclideanSpace.single i 1 - u.val i • u.val) +
          f u.val * (fderiv ℝ ℓ u.val) (EuclideanSpace.single i 1 - u.val i • u.val))
          ∂uniformSphereMeasure d := by
  have hb := uniformSphere_coordinate_ibp i (fun u ↦ exp (ℓ u) * f u) (hℓ.exp.mul hf)
  refine Eq.trans ?_ (hb.symm.trans ?_)
  · congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u ↦ by ring
  · apply integral_congr_ae
    filter_upwards with u
    rw [fderiv_fun_mul ((hℓ.differentiable (by decide) _).exp) (hf.differentiable (by decide) _),
        fderiv_exp (hℓ.differentiable (by decide) _)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring

variable (p q : ℕ)
local notation "E" => EuclideanSpace ℝ (Fin (p+1))
local notation "F" => EuclideanSpace ℝ (Fin (q+1))
local notation "Θ" => SphericalParameters p q

private theorem continuous_tangent_left (f : E × F → ℝ)
    (hf : ContDiff ℝ 1 f) (i : Fin (p+1)) :
    Continuous (fun θ : Θ ↦ fderiv ℝ (fun u ↦ f (u,θ.2.val)) θ.1.val (EuclideanSpace.single i 1 - θ.1.val i • θ.1.val)) := by
  let t := fun θ : Θ ↦ EuclideanSpace.single i 1 - θ.1.val i • θ.1.val
  have he (θ : Θ) : fderiv ℝ (fun u ↦ f (u,θ.2.val)) θ.1.val =
      (fderiv ℝ f (θ.1.val, θ.2.val)).comp (ContinuousLinearMap.inl ℝ E F) :=
    (((hf.differentiable (by decide) (θ.1.val, θ.2.val)).hasFDerivAt).comp θ.1.val
      (hasFDerivAt_prodMk_left _ _)).fderiv
  simp_rw [he]
  exact (hf.continuous_fderiv_apply (by decide)).comp
    (show Continuous (fun θ : Θ ↦ ((θ.1.val, θ.2.val), (t θ, (0:F)))) by dsimp [t]; fun_prop)

/-- Coordinate integration by parts on the first sphere under the normalized
exponential tilt. The derivative acts on the test function and on the log likelihood. -/
theorem tiltedSphere_coordinate_ibp_left (ℓ f : E × F → ℝ)
    (hℓ : ContDiff ℝ 1 ℓ) (hf : ContDiff ℝ 1 f) (i : Fin (p+1)) :
    (((p+1 : ℕ) : ℝ) - 1) * (∫ θ, θ.1.val i * f (θ.1.val, θ.2.val) ∂tiltedSpherePosterior p q ℓ) =
      ∫ θ, (fderiv ℝ (fun u ↦ f (u,θ.2.val)) θ.1.val) (EuclideanSpace.single i 1 - θ.1.val i • θ.1.val) +
        f (θ.1.val, θ.2.val) * (fderiv ℝ (fun u ↦ ℓ (u,θ.2.val)) θ.1.val) (EuclideanSpace.single i 1 - θ.1.val i • θ.1.val)
        ∂tiltedSpherePosterior p q ℓ := by
  have hc : Continuous (fun θ : Θ ↦ f (θ.1.val, θ.2.val)) := by fun_prop
  apply tiltedSphere_integral_left p q ℓ hℓ.continuous _ _ _ (by fun_prop)
    ((continuous_tangent_left p q f hf i).add (hc.mul (continuous_tangent_left p q ℓ hℓ i)))
  intro v
  exact weighted_sphere_coordinate i (fun u ↦ ℓ (u,v.val)) (fun u ↦ f (u,v.val))
    (by fun_prop) (by fun_prop)

private theorem continuous_tangent_right (f : E × F → ℝ)
    (hf : ContDiff ℝ 1 f) (i : Fin (q+1)) :
    Continuous (fun θ : Θ ↦ fderiv ℝ (fun v ↦ f (θ.1.val,v)) θ.2.val (EuclideanSpace.single i 1 - θ.2.val i • θ.2.val)) := by
  let t := fun θ : Θ ↦ EuclideanSpace.single i 1 - θ.2.val i • θ.2.val
  have he (θ : Θ) : fderiv ℝ (fun v ↦ f (θ.1.val,v)) θ.2.val =
      (fderiv ℝ f (θ.1.val, θ.2.val)).comp (ContinuousLinearMap.inr ℝ E F) :=
    (((hf.differentiable (by decide) (θ.1.val, θ.2.val)).hasFDerivAt).comp θ.2.val
      (hasFDerivAt_prodMk_right _ _)).fderiv
  simp_rw [he]
  exact (hf.continuous_fderiv_apply (by decide)).comp
    (show Continuous (fun θ : Θ ↦ ((θ.1.val, θ.2.val), ((0:E), t θ))) by dsimp [t]; fun_prop)

/-- Coordinate integration by parts on the second sphere under the normalized
exponential tilt. The derivative acts on the test function and on the log likelihood. -/
theorem tiltedSphere_coordinate_ibp_right (ℓ f : E × F → ℝ)
    (hℓ : ContDiff ℝ 1 ℓ) (hf : ContDiff ℝ 1 f) (i : Fin (q+1)) :
    (((q+1 : ℕ) : ℝ) - 1) * (∫ θ, θ.2.val i * f (θ.1.val, θ.2.val) ∂tiltedSpherePosterior p q ℓ) =
      ∫ θ, (fderiv ℝ (fun v ↦ f (θ.1.val,v)) θ.2.val) (EuclideanSpace.single i 1 - θ.2.val i • θ.2.val) +
        f (θ.1.val, θ.2.val) * (fderiv ℝ (fun v ↦ ℓ (θ.1.val,v)) θ.2.val) (EuclideanSpace.single i 1 - θ.2.val i • θ.2.val)
        ∂tiltedSpherePosterior p q ℓ := by
  have hc : Continuous (fun θ : Θ ↦ f (θ.1.val, θ.2.val)) := by fun_prop
  apply tiltedSphere_integral_right p q ℓ hℓ.continuous _ _ _ (by fun_prop)
    ((continuous_tangent_right p q f hf i).add (hc.mul (continuous_tangent_right p q ℓ hℓ i)))
  intro u
  exact weighted_sphere_coordinate i (fun v ↦ ℓ (u.val,v)) (fun v ↦ f (u.val,v))
    (by fun_prop) (by fun_prop)

end Papers.arxiv_2612_50207
