/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Papers.quantum_learning_and_measurement.StopBridgeHull

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact family of responses giving the exact directional square root. -/
structure Supports (K : Set (E →L[ℝ] ℝ)) (F : E → ℝ) : Prop where
  /-- `Supports.compact` has type `IsCompact K`. -/
  compact : IsCompact K
  /-- `Supports.upper` has type `∀ z ∈ K, ∀ v, (z v) ^ 2 ≤ F v`. -/
  upper : ∀ z ∈ K, ∀ v, (z v) ^ 2 ≤ F v
  /-- `Supports.attained` has type `∀ v, ∃ z ∈ K, z v = √(F v)`. -/
  attained : ∀ v, ∃ z ∈ K, z v = √(F v)

variable {K : Set (E →L[ℝ] ℝ)} {F : E → ℝ}

theorem Supports.nonneg (h : Supports K F) (v : E) : 0 ≤ F v := by
  obtain ⟨z, hz, _⟩ := h.attained v
  exact (sq_nonneg _).trans (h.upper z hz v)

theorem Supports.abs_le (h : Supports K F) {z : E →L[ℝ] ℝ} (hz : z ∈ K) (v : E) :
    |z v| ≤ √(F v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.upper z hz v)

/-- `onResponses` in the companion construction. -/
def onResponses (K : Set (E →L[ℝ] ℝ)) : E →ₗ[ℝ] C(K, ℝ) where
  toFun v := ⟨fun z => z.val v,
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp continuous_subtypeVal⟩
  map_add' x y := ContinuousMap.ext fun z => map_add z.val x y
  map_smul' r x := ContinuousMap.ext fun z => map_smul z.val r x

theorem Supports.norm_onResponses [CompactSpace K] (h : Supports K F) (v : E) :
    ‖onResponses K v‖ = √(F v) := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
    intro z
    exact (Real.norm_eq_abs _).trans_le (h.abs_le z.property v)
  · obtain ⟨z, hz, he⟩ := h.attained v
    exact he.symm.trans_le ((le_abs_self _).trans
      ((Real.norm_eq_abs (z v)).symm.trans_le
        (ContinuousMap.norm_coe_le_norm (onResponses K v) ⟨z, hz⟩)))

variable [FiniteDimensional ℝ E]

theorem norm_slice_minimum {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : E →ₗ[ℝ] W) (g : E →ₗ[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ ∀ w, g w = 1 → ‖A v‖ ≤ ‖A w‖ := by
  obtain ⟨u, hu⟩ := (LinearMap.surjective_iff_ne_zero.mpr hg) 1
  let : ProperSpace (LinearMap.range A) := FiniteDimensional.proper ℝ _
  let B := A.rangeRestrict
  let S := (LinearMap.ker g).map B
  obtain ⟨y, hy, he⟩ := S.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, S.zero_mem⟩ (B u)
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  refine ⟨u - x, by rw [map_sub, hu, LinearMap.mem_ker.mp hx, sub_zero], ?_⟩
  intro w hw
  have hw' : B (u - w) ∈ S := Submodule.mem_map.mpr
    ⟨u - w, LinearMap.mem_ker.mpr (by rw [map_sub, hu, hw, sub_self]), rfl⟩
  have hd := he.symm.trans_le (Metric.infDist_le_dist_of_mem hw')
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, sub_sub_cancel] at hd
  exact hd

/-- The infimum over the normalized target slice is achieved even when the
responses have a nontrivial common kernel. -/
theorem Supports.minimum (h : Supports K F) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ ∀ w, g w = 1 → F v ≤ F w := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  have hgn : g.toLinearMap ≠ 0 := by
    intro he
    exact hg (ContinuousLinearMap.ext fun x => LinearMap.congr_fun he x)
  obtain ⟨v, hv, hm⟩ := norm_slice_minimum (onResponses K) _ hgn
  refine ⟨v, hv, fun w hw => (Real.sqrt_le_sqrt_iff (h.nonneg w)).mp ?_⟩
  rw [← h.norm_onResponses, ← h.norm_onResponses]
  exact hm w hw

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
