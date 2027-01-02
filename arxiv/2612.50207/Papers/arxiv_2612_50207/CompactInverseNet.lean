/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TraceCorrection
public import Papers.arxiv_2612_50207.InversePerturbationBounds
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Extending an inverse bound from a fixed finite net -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open scoped Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- A compact search set admits a single finite net for every correction factor
with Lipschitz constant L and inverse norm bounded by B on the net. -/
theorem exists_finset_uniform_inverse (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 < B) :
    ∃ N : Finset (ℝ × ℝ), (↑N : Set _) ⊆ K ∧
      ∀ A : (ℝ × ℝ) → Two, LipschitzOnWith (Real.toNNReal L) A K →
        (∀ z ∈ N, IsUnit (A z) ∧ ‖(A z)⁻¹‖ ≤ B) →
        (∀ z ∈ K, IsUnit (A z) ∧ ‖(A z)⁻¹‖ ≤ 2*B) ∧
        LipschitzOnWith (Real.toNNReal ((2*B)^2*L)) (fun z ↦ (A z)⁻¹) K := by
  classical
  let r := 1/(2*B*(L+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : B*(L*r) ≤ 1/2 := by
    calc
      _ ≤ B*((L+1)*r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : L ≤ L+1) hr.le) hB.le
      _ = _ := by dsimp [r]; field_simp [hB.ne', (by linarith : L+1 ≠ 0)]
  obtain ⟨s, hsub, hfin, hcover⟩ := hK.finite_cover_balls hr
  refine ⟨hfin.toFinset, by simpa using hsub, ?_⟩
  intro A hLip hnet
  have hdist {z w : ℝ × ℝ} (hz : z ∈ K) (hw : w ∈ K) : ‖A z-A w‖ ≤ L*dist z w := by
    have h := hLip.dist_le_mul z hz w hw
    rwa [dist_eq_norm, Real.coe_toNNReal _ hL] at h
  have hall (z : ℝ × ℝ) (hz : z ∈ K) : IsUnit (A z) ∧ ‖(A z)⁻¹‖ ≤ 2*B := by
    obtain ⟨w, hw, hzw⟩ : ∃ w ∈ s, dist z w < r := by
      simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hcover hz
    have hwB := hnet w (hfin.mem_toFinset.mpr hw)
    have hnear : ‖A w-A z‖ ≤ L*r := (hdist (hsub hw) hz).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_comm w z] using hzw.le) hL)
    obtain ⟨hu, hb, _⟩ := correction_inverse_perturbation (A w) (A z) hwB.1 hwB.2 hnear hsmall
    exact ⟨hu, hb⟩
  refine ⟨hall, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro z hz w hw
  rw [dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hL)]
  exact (inverse_sub_opNorm_le (A z) (A w) (hall z hz).1 (hall w hw).1
    (hall z hz).2 (hall w hw).2).trans
    ((mul_le_mul_of_nonneg_left (hdist hz hw) (sq_nonneg _)).trans_eq (by ring))

end Papers.arxiv_2612_50207
