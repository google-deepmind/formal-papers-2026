/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-! # Uniform stability of inversion on compact families of correction matrices -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Set Metric
open scoped Matrix.Norms.L2Operator

variable {X d : Type*} [TopologicalSpace X] [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℝ

private theorem matrixInverse_continuousAt_of_unit {A : Mat} (hA : IsUnit A) :
    ContinuousAt (Inv.inv : Mat → Mat) A := by
  obtain ⟨u,rfl⟩ := hA
  rw [show (Inv.inv : Mat → Mat) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
  exact NormedRing.inverse_continuousAt u

/-- Inversion preserves continuity on any parameter set on which the matrices are units. -/
theorem correction_inverse_continuousOn (K : Set X) (T : X → Mat)
    (hT : ContinuousOn T K) (hu : ∀ z ∈ K, IsUnit (T z)) :
    ContinuousOn (fun z ↦ (T z)⁻¹) K := fun z hz ↦
  (matrixInverse_continuousAt_of_unit (hu z hz)).comp_continuousWithinAt (hT z hz)

/-- A compact continuous family of invertible matrices has uniformly bounded inverse norms. -/
theorem compact_inverse_opNorm_bound (K : Set X) (hK : IsCompact K) (T : X → Mat)
    (hT : ContinuousOn T K) (hu : ∀ z ∈ K, IsUnit (T z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖(T z)⁻¹‖ ≤ C := by
  have hc := correction_inverse_continuousOn K T hT hu
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc.norm
  exact ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _),
    fun z hz ↦ (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩

/-- One radius works for every parameter in a compact set. The perturbed matrix
may lie outside the image of the parameter set. -/
theorem compact_uniform_inverse_perturbation (K : Set X) (hK : IsCompact K) (T : X → Mat)
    (hT : ContinuousOn T K) (hu : ∀ z ∈ K, IsUnit (T z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ A : Mat, ‖A - T z‖ < δ →
      IsUnit A ∧ ‖A⁻¹ - (T z)⁻¹‖ < ε := by
  have hc := hK.image_of_continuousOn hT
  have hsub : T '' K ⊆ {A : Mat | IsUnit A} := by
    rintro _ ⟨z,hz,rfl⟩
    exact hu z hz
  obtain ⟨r,hr,hunit⟩ := hc.exists_thickening_subset_open Units.isOpen hsub
  have hi (A : Mat) (hA : A ∈ T '' K) : ContinuousAt (Inv.inv : Mat → Mat) A :=
    matrixInverse_continuousAt_of_unit (hsub hA)
  obtain ⟨s,hs,hinv⟩ := Metric.mem_uniformity_dist.mp
    (hc.uniformContinuousAt_of_continuousAt (Inv.inv : Mat → Mat) hi (Metric.dist_mem_uniformity hε))
  refine ⟨min r s,lt_min hr hs,fun z hz A hclose ↦ ?_⟩
  have hz' : T z ∈ T '' K := mem_image_of_mem T hz
  have hd : dist A (T z) < min r s := by rwa [dist_eq_norm]
  have hA : A ∈ ball (T z) r := hd.trans_le (min_le_left r s)
  have hpair : dist (T z) A < s := by
    rw [dist_comm]
    exact hd.trans_le (min_le_right r s)
  have hi' : dist (T z)⁻¹ A⁻¹ < ε := hinv hpair hz'
  refine ⟨hunit (ball_subset_thickening hz' r hA), ?_⟩
  rwa [dist_comm, dist_eq_norm] at hi'

end Papers.arxiv_2612_50207
