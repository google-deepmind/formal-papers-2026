module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.Foundations.PercolationRiemannSum

/-!
# Axis-parallel boxes in the scaling limit

The product of open intervals has the same volume as the corresponding
closed box. It lies in the interior, so the boundary has volume zero even
when some side length vanishes.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall MeasureTheory Set

namespace SandpileIntegration

private theorem real_box_eq {d : ℕ} (a b : Fin d → ℝ) :
    {x : Space d | ∀ i, a i ≤ x i ∧ x i ≤ b i} =
      WithLp.ofLp ⁻¹' (univ.pi fun i => Icc (a i) (b i)) := by
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc]

/-- A closed box is a compact continuity set for ambient Lebesgue measure. -/
theorem compact_real_box {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact {x : Space d | ∀ i, a i ≤ x i ∧ x i ≤ b i} ∧
    volume (frontier {x : Space d | ∀ i, a i ≤ x i ∧ x i ≤ b i}) = 0 := by
  rw [real_box_eq]
  let J : Set (Space d) := WithLp.ofLp ⁻¹' (univ.pi fun i => Icc (a i) (b i))
  let U : Set (Space d) := WithLp.ofLp ⁻¹' (univ.pi fun i => Ioo (a i) (b i))
  have hJ : IsCompact J := isCompact_ofLp_preimage_pi_Icc a b
  have hU : IsOpen U := by
    have he : U = ⋂ i, {x : Space d | x i ∈ Ioo (a i) (b i)} := by
      ext x
      simp only [U, mem_preimage, mem_univ_pi, mem_iInter, mem_ofPred_eq]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hsub : U ⊆ J := by
    intro x hx
    simp only [U, J, mem_preimage, mem_univ_pi, mem_Ioo, mem_Icc] at hx ⊢
    exact fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hvol : volume U = volume J := by
    unfold U J
    rw [volume_ofLp_preimage_pi fun _ => measurableSet_Ioo,
      volume_ofLp_preimage_pi fun _ => measurableSet_Icc]
    simp only [Real.volume_Ioo, Real.volume_Icc]
  refine ⟨hJ, ?_⟩
  change volume (frontier J) = 0
  have hfront : frontier J ⊆ J \ U := by
    rw [frontier, hJ.isClosed.closure_eq]
    exact sdiff_subset_sdiff_right (interior_maximal hsub hU)
  apply measure_mono_null hfront
  rw [measure_sdiff hsub hU.measurableSet.nullMeasurableSet
    (ne_top_of_le_ne_top hJ.measure_lt_top.ne (measure_mono hsub)), hvol, tsub_self]

/-- Side lengths contribute their positive parts, so reversed endpoints
give volume zero without an ordering assumption. -/
theorem volume_real_box {d : ℕ} (a b : Fin d → ℝ) :
    volume.real {x : Space d | ∀ i, a i ≤ x i ∧ x i ≤ b i} =
      ∏ i, max (b i - a i) 0 := by
  rw [real_box_eq, measureReal_def, volume_ofLp_preimage_pi fun _ => measurableSet_Icc,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.volume_Icc]
  rcases le_total 0 (b i - a i) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_left h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_right h]

/-- The box volume in the denominator of the local density is positive
when every side has positive length. -/
theorem volume_real_box_pos {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) :
    0 < volume.real {x : Space d | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
  rw [volume_real_box]
  exact Finset.prod_pos fun i _ => (sub_pos.mpr (hab i)).trans_le (le_max_left _ _)

end SandpileIntegration

end

end Papers.sandpile_density
