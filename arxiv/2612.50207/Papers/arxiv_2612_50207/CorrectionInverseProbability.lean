/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactCorrectionInverse
public import Mathlib.MeasureTheory.Measure.Real

/-! # Uniform convergence in probability of matrix inverses -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator

/-- If the limiting factor is invertible throughout a compact set, a uniform
probability bound for factor errors controls both singularities and inverse errors.
The sample sizes may have different probability spaces. -/
theorem uniform_inverse_tail_on_compact {Z C d : Type*} [TopologicalSpace Z]
    [Fintype d] [DecidableEq d] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (K : Set Z) (hK : IsCompact K)
    (T : Z → Matrix d d ℝ) (hT : ContinuousOn T K) (hu : ∀ z ∈ K, IsUnit (T z))
    (H : ∀ n, C → Z → Ω n → Matrix d d ℝ)
    (htail : ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤ ‖H n c z ω - T z‖})
      atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      (¬IsUnit (H n c z ω) ∨ ε ≤ ‖(H n c z ω)⁻¹ - (T z)⁻¹‖)}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ,hδ,near⟩ := compact_uniform_inverse_perturbation K hK T hT hu hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail δ hδ)
    (fun _ ↦ zero_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨c,z,hz,bad⟩
  refine ⟨c,z,hz,le_of_not_gt ?_⟩
  intro close
  obtain ⟨unit,small⟩ := near z hz (H n c z ω) close
  exact bad.elim (fun h ↦ h unit) (not_le_of_gt small)

end Papers.arxiv_2612_50207
