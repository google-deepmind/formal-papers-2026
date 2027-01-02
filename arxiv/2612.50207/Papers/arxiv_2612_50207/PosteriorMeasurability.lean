/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorOracleMatrix
public import Papers.arxiv_2612_50207.PosteriorRadialDerivatives
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic

/-! # Measurability for averaging posterior residuals over data -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {D Ω ι κ : Type*} [MeasurableSpace D] [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
local notation "A" => Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℝ κ

/-- Each squared derivative is jointly measurable in the sample covariance and both directions. -/
theorem measurable_radial_squares (S : D → A) (U : D → E) (V : D → F) (ρ : ℝ)
    (hS : Measurable S) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun d ↦ posteriorRadialX (S d) ρ (U d) (V d) ^ 2) ∧
    Measurable (fun d ↦ posteriorRadialY (S d) ρ (U d) (V d) ^ 2) := by
  have hx : Continuous (fun t : A × (E × F) ↦ posteriorRadialX t.1 ρ t.2.1 t.2.2 ^ 2) := by
    unfold posteriorRadialX toBlocks₁₂ toBlocks₁₁
    fun_prop
  have hy : Continuous (fun t : A × (E × F) ↦ posteriorRadialY t.1 ρ t.2.1 t.2.2 ^ 2) := by
    unfold posteriorRadialY toBlocks₂₁ toBlocks₂₂
    fun_prop
  let f (d : D) : A × (E × F) := (S d, (U d, V d))
  have hf : Measurable f := hS.prodMk (hU.prodMk hV)
  constructor
  · change Measurable ((fun t : A × (E × F) ↦ posteriorRadialX t.1 ρ t.2.1 t.2.2 ^ 2) ∘ f)
    exact hx.measurable.comp hf
  · change Measurable ((fun t : A × (E × F) ↦ posteriorRadialY t.1 ρ t.2.1 t.2.2 ^ 2) ∘ f)
    exact hy.measurable.comp hf

/-- With the posterior supplied as a kernel from the data, the residual is a measurable statistic. -/
theorem measurable_posterior_delta [DecidableEq ι] [DecidableEq κ] (ν : Kernel D Ω)
    (S : D → A) (U : Ω → E) (V : Ω → F) (γx γy ρ : ℝ)
    (hS : Measurable S) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun d ↦ ‖posteriorOracleMatrix (S d) γx γy ρ *
      posteriorSecondMoment (ν d) U V‖) := by
  have hK : Continuous (fun M : A ↦ posteriorOracleMatrix M γx γy ρ) := by
    apply continuous_matrix
    rintro (i|i) (j|j)
    all_goals dsimp [posteriorOracleMatrix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
    all_goals fun_prop
  have hC : Measurable (fun d ↦ posteriorSecondMoment (ν d) U V) := by
    apply Measurable.of_eval_matrix
    intro i j
    let w := fun ω ↦ Sum.elim (U ω).ofLp (V ω).ofLp
    have hm (k : ι ⊕ κ) : Measurable (fun ω ↦ w ω k) := by
      rcases k with k|k
      · exact (PiLp.continuous_apply 2 _ k).measurable.comp hU
      · exact (PiLp.continuous_apply 2 _ k).measurable.comp hV
    exact (((hm i).mul (hm j)).stronglyMeasurable.integral_kernel (κ := ν)).measurable
  exact ((hK.measurable.comp hS).mul hC).norm

end Papers.arxiv_2612_50207
