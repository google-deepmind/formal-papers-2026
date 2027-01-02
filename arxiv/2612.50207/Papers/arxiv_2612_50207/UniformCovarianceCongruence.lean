/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.UniformCorrectionProduct
import Mathlib.Topology.Instances.Matrix

/-! # Uniform covariance convergence after applying the trace correction -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set Matrix
open scoped Topology Matrix.Norms.L2Operator

variable {X r d : Type*} [TopologicalSpace X] [Fintype r] [Fintype d]
  [DecidableEq r] [DecidableEq d]

local notation "Rect" => Matrix r d ℝ
local notation "Mat" => Matrix d d ℝ

omit [Fintype r] [DecidableEq r] [DecidableEq d] in
private theorem continuous_covarianceCongruence :
    Continuous (fun u : Rect × Mat ↦ u.1 * u.2 * u.1ᵀ) :=
  (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_transpose

omit [Fintype r] [DecidableEq r] [DecidableEq d] in
/-- A continuous correction and a continuous covariance give a continuous corrected covariance. -/
theorem covarianceCongruence_continuousOn (K : Set X) (A : X → Rect) (V : X → Mat)
    (hA : ContinuousOn A K) (hV : ContinuousOn V K) :
    ContinuousOn (fun z ↦ A z * V z * (A z)ᵀ) K :=
  (continuous_covarianceCongruence (r := r) (d := d)).comp_continuousOn'
    (f := fun z : X ↦ (A z,V z)) (hA.prodMk hV)

/-- Joint uniform convergence of the correction and the covariance over all
centerings and parameters on a compact set implies the same convergence for
the corrected covariance. No independence or invertibility is needed here. -/
theorem uniform_covarianceCongruence_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} (P : ∀ n, Measure (Ω n)) (K : Set X) (hK : IsCompact K)
    (A : ∀ n, ι → X → Ω n → Rect) (V : ∀ n, ι → X → Ω n → Mat)
    (Astar : X → Rect) (Vstar : X → Mat)
    (hAstar : ContinuousOn Astar K) (hVstar : ContinuousOn Vstar K)
    (hA : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖A n c z ω - Astar z‖}) atTop (𝓝 0))
    (hV : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖V n c z ω - Vstar z‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖A n c z ω * V n c z ω * (A n c z ω)ᵀ - Astar z * Vstar z * (Astar z)ᵀ‖})
        atTop (𝓝 0) := by
  have joint := uniform_pair_tail_of_marginals P K A V Astar Vstar
    (by simpa only [dist_eq_norm] using hA) (by simpa only [dist_eq_norm] using hV)
  have lim := uniform_transform_tail_on_compact P K hK
    (fun n c z ω ↦ (A n c z ω, V n c z ω)) (fun z ↦ (Astar z, Vstar z)) (hAstar.prodMk hVstar)
    (fun u : Rect × Mat ↦ u.1 * u.2 * u.1ᵀ) (fun _ _ ↦ continuous_covarianceCongruence.continuousAt)
    joint
  simpa only [dist_eq_norm] using lim

/-- The covariance may range over a set, as happens when the leading root is
tied. One probability bound controls every admissible covariance simultaneously. -/
theorem uniform_covarianceCongruence_set_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} (P : ∀ n, Measure (Ω n)) (K : Set X) (hK : IsCompact K)
    (A : ∀ n, ι → X → Ω n → Rect) (V : ∀ n, ι → X → Ω n → Set Mat)
    (Astar : X → Rect) (Vstar : X → Mat)
    (hAstar : ContinuousOn Astar K) (hVstar : ContinuousOn Vstar K)
    (hA : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖A n c z ω - Astar z‖}) atTop (𝓝 0))
    (hV : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ∃ v ∈ V n c z ω, ε ≤ ‖v - Vstar z‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ v ∈ V n c z ω,
      ε ≤ ‖A n c z ω * v * (A n c z ω)ᵀ - Astar z * Vstar z * (Astar z)ᵀ‖}) atTop (𝓝 0) := by
  classical
  let B (n : ℕ) (k : ι × Mat) (z : X) (ω : Ω n) := if k.2 ∈ V n k.1 z ω then k.2 else Vstar z
  have ha (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ (k : ι × Mat) (z : X),
      z ∈ K ∧ ε ≤ ‖A n k.1 z ω - Astar z‖}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hA ε hε) (fun _ ↦ zero_le)
    exact fun n ↦ measure_mono fun _ ⟨k,z,hz,he⟩ ↦ ⟨k.1,z,hz,he⟩
  have hb (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ k z, z ∈ K ∧
      ε ≤ ‖B n k z ω - Vstar z‖}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hV ε hε) (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    rintro ω ⟨⟨c,v⟩,z,hz,he⟩
    by_cases hv : v ∈ V n c z ω
    · exact ⟨c,z,hz,v,hv,by simpa only [B, ite_eq_left hv] using he⟩
    · simp only [B, ite_eq_right hv, sub_self, norm_zero] at he
      exact (hε.not_ge he).elim
  have H := uniform_covarianceCongruence_tail P K hK (fun n (k : ι × Mat) z ω ↦ A n k.1 z ω) B Astar Vstar
    hAstar hVstar ha hb
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H ε hε) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro ω ⟨c,z,hz,v,hv,he⟩
  exact ⟨(c,v),z,hz,by simpa only [B, ite_eq_left hv] using he⟩

end Papers.arxiv_2612_50207
