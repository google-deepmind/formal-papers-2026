/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OutlierCoordinate
import Mathlib.Tactic

/-! # Scalar coordinate of the limiting leading ridge root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set SphericalPath

/-- The leading root uses the stationary coordinate up to and including the detection
threshold. Above the threshold it uses the unique exterior solution of the signal equation. -/
noncomputable def performanceCoordinate (g k ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if ρ ^ 2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z) then
    stationaryPoint g k z
  else
    Classical.epsilon fun w : ℝ ↦ w ∈ Ioo 0 (stationaryPoint g k z) ∧
      scalarCriticalSquaredCorrelation g k z.1 z.2 w = ρ ^ 2

theorem performanceCoordinate_eq_stationary {g k ρ : ℝ} {z : ℝ × ℝ}
    (hsub : ρ ^ 2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)) :
    performanceCoordinate g k ρ z = stationaryPoint g k z := by
  simp [performanceCoordinate, hsub]

theorem performanceCoordinate_outlier_spec {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (hsup : scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z) < ρ ^ 2) :
    performanceCoordinate g k ρ z ∈ Ioo 0 (stationaryPoint g k z) ∧
      scalarCriticalSquaredCorrelation g k z.1 z.2 (performanceCoordinate g k ρ z) = ρ ^ 2 := by
  simp only [performanceCoordinate, not_le.mpr hsup, ite_false]
  exact Classical.epsilon_spec (existsUnique_outlierCoordinate hg hk hx hy hsup).exists

/-- The critical squared correlation at the selected coordinate always bounds the squared
signal from above, with equality throughout the interior branch. -/
theorem performanceCoordinate_spec {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) :
    0 < performanceCoordinate g k ρ z ∧ performanceCoordinate g k ρ z ≤ stationaryPoint g k z ∧
      ρ ^ 2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (performanceCoordinate g k ρ z) ∧
      (performanceCoordinate g k ρ z < stationaryPoint g k z →
        scalarCriticalSquaredCorrelation g k z.1 z.2 (performanceCoordinate g k ρ z) = ρ ^ 2) := by
  by_cases hs : ρ ^ 2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)
  · rw [performanceCoordinate_eq_stationary hs]
    exact ⟨(stationaryPoint_spec hg hk hx hy).1, le_rfl, hs, fun h ↦ (lt_irrefl _ h).elim⟩
  · obtain ⟨⟨hp, he⟩, hr⟩ := performanceCoordinate_outlier_spec hg hk hx hy (lt_of_not_ge hs)
    exact ⟨hp, he.le, hr.ge, fun _ ↦ hr⟩

/-- At any fixed positive coordinate the critical squared correlation is continuous in
the two positive penalties. -/
theorem scalarCriticalSquaredCorrelation_penalty_continuousAt {g k w : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hw : 0 < w) :
    ContinuousAt (fun p : ℝ × ℝ ↦ scalarCriticalSquaredCorrelation g k p.1 p.2 w) z := by
  have hx' := (lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1).1
  have hy' := (lt_min_iff.mp (scalar_root_spec hk hy hw.le).2.1).1
  unfold scalarCriticalSquaredCorrelation
  apply ContinuousAt.div
  · fun_prop
  · unfold SphericalPath.z
    fun_prop
  · exact (mul_pos (mul_pos hw (sub_pos.mpr hx')) (sub_pos.mpr hy')).ne'

end Papers.arxiv_2612_50207.SphericalDesign
