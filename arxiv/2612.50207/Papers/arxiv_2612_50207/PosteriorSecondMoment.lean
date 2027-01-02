/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Posterior second moments on a pair of spheres

Fix the data and let the measure be the posterior law. Its second moment matrix uses the
concatenation of the two unit directions. Testing against a vector supported in one view gives
the posterior second moment of the score in that view.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory WithLp
open scoped RealInnerProductSpace

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)

private abbrev joined (ω : Ω) : ι ⊕ κ → ℝ := Sum.elim (U ω).ofLp (V ω).ofLp

/-- The matrix E[wwᵀ] under the posterior, with w the concatenation of the two directions. -/
noncomputable def posteriorSecondMoment : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fun i j ↦ ∫ ω, (Sum.elim (U ω).ofLp (V ω).ofLp i) * (Sum.elim (U ω).ofLp (V ω).ofLp j) ∂μ

variable [IsProbabilityMeasure μ] (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)

include hU hV hu hv in
private theorem integrable_joined_mul (i j : ι ⊕ κ) :
    Integrable (fun ω ↦ joined U V ω i * joined U V ω j) μ := by
  have hm (k : ι ⊕ κ) : Measurable (fun ω ↦ joined U V ω k) := by
    cases k with
    | inl k => exact (PiLp.continuous_apply 2 _ k).measurable.comp hU
    | inr k => exact (PiLp.continuous_apply 2 _ k).measurable.comp hV
  apply (integrable_const (1 : ℝ)).mono' ((hm i).mul (hm j)).aestronglyMeasurable
  filter_upwards [hu, hv] with ω h₁ h₂
  have hb (k : ι ⊕ κ) : ‖joined U V ω k‖ ≤ 1 := by
    cases k with
    | inl k => exact (PiLp.norm_apply_le (U ω) k).trans_eq h₁
    | inr k => exact (PiLp.norm_apply_le (V ω) k).trans_eq h₂
  change ‖joined U V ω i * joined U V ω j‖ ≤ 1
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul (hb i) (hb j) (norm_nonneg _) zero_le_one

include hU hV hu hv in
/-- A quadratic form of the posterior second moment is the second moment of the projection. -/
theorem posteriorSecondMoment_quadratic (z : ι ⊕ κ → ℝ) :
    (∫ ω, (z ⬝ᵥ Sum.elim (U ω).ofLp (V ω).ofLp) ^ 2 ∂μ) =
      z ⬝ᵥ (posteriorSecondMoment μ U V *ᵥ z) := by
  classical
  let f (i j : ι ⊕ κ) (ω : Ω) := (z i * z j) * (joined U V ω i * joined U V ω j)
  have hf i j : Integrable (f i j) μ :=
    (integrable_joined_mul μ U V hU hV hu hv i j).const_mul _
  have expand (ω : Ω) : (z ⬝ᵥ joined U V ω) ^ 2 = ∑ i, ∑ j, f i j ω := by
    simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    ring
  change (∫ ω, (z ⬝ᵥ joined U V ω) ^ 2 ∂μ) = _
  simp_rw [expand]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hf _ j]
  simp only [f, integral_const_mul, posteriorSecondMoment, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

include hU hV hu hv in
/-- A test vector supported in the first view measures its posterior squared projection. -/
theorem posteriorSecondMoment_left (x : EuclideanSpace ℝ ι) :
    (∫ ω, inner ℝ x (U ω) ^ 2 ∂μ) =
      let z : ι ⊕ κ → ℝ := Sum.elim x.ofLp 0
      z ⬝ᵥ (posteriorSecondMoment μ U V *ᵥ z) := by
  dsimp only
  rw [← posteriorSecondMoment_quadratic μ U V hU hV hu hv]
  apply integral_congr_ae
  filter_upwards with ω
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm (U ω).ofLp,
    dotProduct_block (Sum.elim x.ofLp (0 : κ → ℝ))]
  change (x.ofLp ⬝ᵥ (U ω).ofLp) ^ 2 = (x.ofLp ⬝ᵥ (U ω).ofLp + 0 ⬝ᵥ (V ω).ofLp) ^ 2
  rw [zero_dotProduct, add_zero]

include hU hV hu hv in
/-- A test vector supported in the second view measures its posterior squared projection. -/
theorem posteriorSecondMoment_right (y : EuclideanSpace ℝ κ) :
    (∫ ω, inner ℝ y (V ω) ^ 2 ∂μ) =
      let z : ι ⊕ κ → ℝ := Sum.elim 0 y.ofLp
      z ⬝ᵥ (posteriorSecondMoment μ U V *ᵥ z) := by
  dsimp only
  rw [← posteriorSecondMoment_quadratic μ U V hU hV hu hv]
  apply integral_congr_ae
  filter_upwards with ω
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm (V ω).ofLp,
    dotProduct_block (Sum.elim (0 : ι → ℝ) y.ofLp)]
  change (y.ofLp ⬝ᵥ (V ω).ofLp) ^ 2 = (0 ⬝ᵥ (U ω).ofLp + y.ofLp ⬝ᵥ (V ω).ofLp) ^ 2
  rw [zero_dotProduct, zero_add]

end Papers.arxiv_2612_50207
