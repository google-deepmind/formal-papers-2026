/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianBulkTransformRows
public import Papers.arxiv_2612_50207.FanJohnstoneInput
import Mathlib.Tactic

/-! # Product law of the two views in the canonical Gaussian noise sample -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory ProbabilityTheory WithLp

/-- Raw coordinates of the canonical sample, with the second view first to
match a signed sample covariance conditional on that view. -/
def canonicalBulkViewPair (n p q : ℕ) (d : CanonicalBulkSample n p q) :
    Matrix (Fin n) (Fin q) ℝ × Matrix (Fin n) (Fin p) ℝ :=
  (fun i j ↦ d i (.inr j), fun i j ↦ d i (.inl j))

/-- Splitting the Gaussian rows into their two coordinate blocks gives the
product of the two independent Gaussian matrix laws, including empty blocks. -/
theorem canonicalBulkViewPair_measurePreserving (n p q : ℕ) :
    MeasurePreserving (canonicalBulkViewPair n p q) (canonicalBulkLaw n p q)
      ((gaussianDesignLaw n q).prod (gaussianDesignLaw n p)) := by
  let γ := gaussianReal 0 1
  let νX := Measure.pi (fun _ : Fin p ↦ γ)
  let νY := Measure.pi (fun _ : Fin q ↦ γ)
  have hcoords : MeasurePreserving (ofLp : EuclideanSpace ℝ (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → ℝ)
      (stdGaussian _) (Measure.pi fun _ ↦ γ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hsplit := measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q ↦ γ)
  have hswap : MeasurePreserving Prod.swap (νX.prod νY) (νY.prod νX) := Measure.measurePreserving_swap
  let row := fun z : EuclideanSpace ℝ (Fin p ⊕ Fin q) ↦
    ((fun j : Fin q ↦ z (.inr j)),(fun j : Fin p ↦ z (.inl j)))
  have hrow : MeasurePreserving row (multivariateGaussian 0 1) (νY.prod νX) := by
    rw [multivariateGaussian_zero_one]
    exact hswap.comp (hsplit.comp hcoords)
  have hrows := measurePreserving_pi _ _ (fun _ : Fin n ↦ hrow)
  have hmatrix := measurePreserving_arrowProdEquivProdArrow (Fin q → ℝ) (Fin p → ℝ)
    (Fin n) (fun _ ↦ νY) (fun _ ↦ νX)
  exact hmatrix.comp hrows

end Papers.arxiv_2612_50207.SphericalDesign
