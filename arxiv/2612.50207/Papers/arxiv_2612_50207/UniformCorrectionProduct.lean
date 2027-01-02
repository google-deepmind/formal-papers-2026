/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalDysonSchur
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! # Uniform convergence of the matrix in the trace correction -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set Matrix
open scoped Topology Matrix.Norms.L2Operator
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Uniform convergence in probability is preserved by a map continuous at each
limiting value, provided that the deterministic limit has compact image. The
random inputs may take values outside that image. -/
theorem uniform_transform_tail_on_compact {Z ι E F : Type*}
    [TopologicalSpace Z] [PseudoMetricSpace E] [PseudoMetricSpace F]
    (P : ∀ n, Measure (Ω n)) (K : Set Z) (hK : IsCompact K)
    (A : ∀ n, ι → Z → Ω n → E) (a : Z → E) (ha : ContinuousOn a K)
    (T : E → F) (hT : ∀ z ∈ K, ContinuousAt T (a z))
    (htail : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ dist (A n c z ω) (a z)}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ dist (T (A n c z ω)) (T (a z))}) atTop (𝓝 0) := by
  intro ε hε
  have cont : ∀ w ∈ a '' K, ContinuousAt T w := by
    rintro _ ⟨z,hz,rfl⟩
    exact hT z hz
  obtain ⟨δ,hδ,hclose⟩ := Metric.mem_uniformity_dist.mp
    ((hK.image_of_continuousOn ha).uniformContinuousAt_of_continuousAt T cont
      (Metric.dist_mem_uniformity hε))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail δ hδ)
    (fun _ ↦ zero_le) _
  intro n
  apply measure_mono
  rintro ω ⟨c,z,hz,he⟩
  refine ⟨c,z,hz,?_⟩
  by_contra! hn
  have hinput : dist (a z) (A n c z ω) < δ := (dist_comm ..).trans_lt hn
  have houtput : dist (T (a z)) (T (A n c z ω)) < ε := hclose hinput (mem_image_of_mem a hz)
  rw [dist_comm] at houtput
  exact he.not_gt houtput

/-- The product metric takes the maximum of the two marginal distances, so a
union bound suffices for a joint uniform tail. -/
theorem uniform_pair_tail_of_marginals {Z ι E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (P : ∀ n, Measure (Ω n)) (K : Set Z) (A : ∀ n, ι → Z → Ω n → E)
    (B : ∀ n, ι → Z → Ω n → F) (a : Z → E) (b : Z → F)
    (hA : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ dist (A n c z ω) (a z)}) atTop (𝓝 0))
    (hB : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ dist (B n c z ω) (b z)}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ dist (A n c z ω,B n c z ω) (a z,b z)}) atTop (𝓝 0) := by
  intro ε hε
  have total := (hA ε hε).add (hB ε hε)
  rw [add_zero] at total
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total (fun _ ↦ zero_le) _
  intro n
  apply (measure_mono _).trans (measure_union_le _ _)
  rintro ω ⟨c,z,hz,he⟩
  rcases le_max_iff.mp (show ε ≤ max (dist (A n c z ω) (a z))
    (dist (B n c z ω) (b z)) from he) with h | h
  · exact Or.inl ⟨c,z,hz,h⟩
  · exact Or.inr ⟨c,z,hz,h⟩

namespace SphericalDesign
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The coefficient in the two-view Dyson equations is continuous in the spectral parameter. -/
theorem continuous_dysonCoefficient : Continuous dysonCoefficient := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_id | exact continuous_const

/-- Joint uniform limits for the fitted trace and leading root give the uniform
operator norm limit of the matrix whose inverse defines the trace correction. -/
theorem uniform_correctionProduct_tail (P : ∀ n, Measure (Ω n)) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (G : ∀ n, Bool → (ℝ × ℝ) → Ω n → Two) (s : ∀ n, Bool → (ℝ × ℝ) → Ω n → ℝ)
    (Gstar : (ℝ × ℝ) → Two) (sstar : (ℝ × ℝ) → ℝ)
    (hGstar : ContinuousOn Gstar K) (hsstar : ContinuousOn sstar K)
    (hG : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖G n c z ω-Gstar z‖}) atTop (𝓝 0))
    (hs : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ |s n c z ω-sstar z|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖(1+G n c z ω*dysonCoefficient (s n c z ω)) -
        (1+Gstar z*dysonCoefficient (sstar z))‖}) atTop (𝓝 0) := by
  let T := fun v : Two × ℝ ↦ 1 + v.1*dysonCoefficient v.2
  have hT : Continuous T :=
    continuous_const.add (continuous_fst.mul (continuous_dysonCoefficient.comp continuous_snd))
  have hj := uniform_pair_tail_of_marginals P K G s Gstar sstar
    (by simpa only [dist_eq_norm] using hG) (by simpa only [Real.dist_eq] using hs)
  have H := uniform_transform_tail_on_compact P K hK (fun n c z ω ↦ (G n c z ω,s n c z ω))
    (fun z ↦ (Gstar z,sstar z)) (hGstar.prodMk hsstar) T (fun _ _ ↦ hT.continuousAt) hj
  simpa only [T,dist_eq_norm] using H

end SphericalDesign
end Papers.arxiv_2612_50207
