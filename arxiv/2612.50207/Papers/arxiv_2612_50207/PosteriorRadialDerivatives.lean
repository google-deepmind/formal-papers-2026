/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSecondMoment
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Radial derivatives of the spherical posterior in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory Metric Set

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ρ : ℝ)

/-- The first radial derivative, with the observed sample covariance held fixed. -/
noncomputable def posteriorRadialX (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ℝ :=
  (ρ * (u.ofLp ⬝ᵥ (S.toBlocks₁₂ *ᵥ v.ofLp)) - ρ^2 * (u.ofLp ⬝ᵥ (S.toBlocks₁₁ *ᵥ u.ofLp))) /
    (1 - ρ^2)

/-- The second radial derivative from the same joint sample covariance. -/
noncomputable def posteriorRadialY (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ℝ :=
  (ρ * (v.ofLp ⬝ᵥ (S.toBlocks₂₁ *ᵥ u.ofLp)) - ρ^2 * (v.ofLp ⬝ᵥ (S.toBlocks₂₂ *ᵥ v.ofLp))) /
    (1 - ρ^2)

private theorem radial_continuous :
    Continuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ posteriorRadialX S ρ z.1 z.2) ∧
    Continuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ posteriorRadialY S ρ z.1 z.2) := by
  constructor
  · unfold posteriorRadialX
    fun_prop
  · unfold posteriorRadialY
    fun_prop

/-- Both radial derivatives are uniformly bounded on the product of unit spheres at fixed data. -/
theorem posteriorRadial_bounded :
    ∃ M : ℝ, ∀ (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ), ‖u‖ = 1 → ‖v‖ = 1 →
      ‖posteriorRadialX S ρ u v‖ ≤ M ∧ ‖posteriorRadialY S ρ u v‖ ≤ M := by
  let K := sphere (0 : EuclideanSpace ℝ ι) 1 ×ˢ sphere (0 : EuclideanSpace ℝ κ) 1
  have hk : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  obtain ⟨X, Y⟩ := radial_continuous S ρ
  obtain ⟨A,hA⟩ := hk.bddAbove_image X.norm.continuousOn
  obtain ⟨B,hB⟩ := hk.bddAbove_image Y.norm.continuousOn
  refine ⟨max A B, fun u v hu hv ↦ ?_⟩
  have hmem : (u,v) ∈ K := ⟨by simpa [mem_sphere] using hu, by simpa [mem_sphere] using hv⟩
  exact ⟨(hA (mem_image_of_mem _ hmem)).trans (le_max_left _ _),
    (hB (mem_image_of_mem _ hmem)).trans (le_max_right _ _)⟩

variable [MeasurableSpace Ω] (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)

/-- The posterior radial derivatives are measurable functions of the two directions. -/
theorem posteriorRadial_measurable (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun ω ↦ posteriorRadialX S ρ (U ω) (V ω)) ∧
    Measurable (fun ω ↦ posteriorRadialY S ρ (U ω) (V ω)) := by
  obtain ⟨X,Y⟩ := radial_continuous S ρ
  have hm : Measurable (fun ω ↦ (U ω,V ω)) := hU.prodMk hV
  have hX := X.measurable.comp hm
  have hY := Y.measurable.comp hm
  exact ⟨hX,hY⟩

/-- At fixed data both derivatives have a finite posterior second moment. -/
theorem posteriorRadial_memLp (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ρ : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ) (hU : Measurable U)
    (hV : Measurable V) (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1) :
    MemLp (fun ω ↦ posteriorRadialX S ρ (U ω) (V ω)) 2 μ ∧
    MemLp (fun ω ↦ posteriorRadialY S ρ (U ω) (V ω)) 2 μ := by
  obtain ⟨M,hM⟩ := posteriorRadial_bounded S ρ
  obtain ⟨X,Y⟩ := posteriorRadial_measurable S ρ U V hU hV
  have h := (hu.and hv).mono fun ω hω ↦ hM (U ω) (V ω) hω.1 hω.2
  exact ⟨MemLp.of_bound X.aestronglyMeasurable M (h.mono fun _ ↦ And.left),
    MemLp.of_bound Y.aestronglyMeasurable M (h.mono fun _ ↦ And.right)⟩

/-- The conditional expectation of the sum of squared radial derivatives is well defined. -/
theorem posteriorRadial_sq_sum_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ρ : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ) (hU : Measurable U)
    (hV : Measurable V) (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1) :
    Integrable (fun ω ↦ (posteriorRadialX S ρ (U ω) (V ω))^2 +
      (posteriorRadialY S ρ (U ω) (V ω))^2) μ := by
  obtain ⟨X,Y⟩ := posteriorRadial_memLp μ S ρ U V hU hV hu hv
  exact X.integrable_sq.add Y.integrable_sq

end Papers.arxiv_2612_50207
