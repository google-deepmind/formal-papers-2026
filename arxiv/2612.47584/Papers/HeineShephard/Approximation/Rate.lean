/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Approximation.BodyCoefficients

/-!
# Nearest points of the normalized volume locus

Compactness gives an actual nearest point. The triangle inequality now
gives continuity of the distance in the coefficient ℓ¹ norm.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Approximation

open VolumePolynomials CoeffSpace ConvexBody MeasureTheory Finset
open scoped Pointwise

variable {n d : ℕ}

open Filter Topology

/-- Distance in the coefficient ℓ¹ norm from c to the normalized volume locus. -/
def distOne (c : Coefficients n d) : ℝ := sInf (gap c '' Normalized n d)

theorem normalized_nonempty (hn : 2 ≤ n) (hd : 2 ≤ d) : (Normalized n d).Nonempty := by
  let K : Fin n → Body d := fun _ => (1 : ℝ) • coordinateCube d
  have hp : 0 < ∑ a, coefficientMap K a := by
    rw [total_coefficients (coefficientMap_realizes K)]
    unfold K
    rw [sum_smul_constant _ zero_le_one, card_univ, Fintype.card_fin,
      bodyVolume_smul _ (by positivity), coordinateCube_volume]
    positivity
  exact ⟨_, (normalize_iff (by omega) hp).mp ⟨K, coefficientMap_realizes K⟩⟩

theorem continuous_gap (c : Coefficients n d) : Continuous (gap c) := by
  unfold gap
  fun_prop

theorem nearest (hn : 2 ≤ n) (hd : 2 ≤ d) (c : Coefficients n d) :
    ∃ x ∈ Normalized n d, distOne c = gap c x ∧ ∀ y ∈ Normalized n d, distOne c ≤ gap c y := by
  obtain ⟨x, hx, h⟩ := (normalized_compact n (show 0 < d by omega)).exists_isMinOn
    (normalized_nonempty hn hd) (continuous_gap c).continuousOn
  have he : IsLeast (gap c '' Normalized n d) (gap c x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h hy
  exact ⟨x, hx, he.csInf_eq, fun _ hy => he.csInf_eq.trans_le (h hy)⟩

theorem distOne_change (hn : 2 ≤ n) (hd : 2 ≤ d) (c y : Coefficients n d) :
    distOne y - distOne c ≤ gap c y := by
  obtain ⟨x, hx, he, _⟩ := nearest hn hd c
  obtain ⟨_, _, _, hu⟩ := nearest hn hd y
  have h := (hu x hx).trans (gap_triangle y c x)
  rw [gap_comm y c, ← he] at h
  linarith

theorem continuous_distOne (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Continuous (distOne (n := n) (d := d)) := by
  rw [continuous_iff_continuousAt]
  intro c
  apply Metric.tendsto_nhds.mpr
  intro r hr
  have h0 : gap c c < r := by simpa [gap] using hr
  filter_upwards [(continuous_gap c).continuousAt.eventually (gt_mem_nhds h0)] with y hy
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_, distOne_change hn hd c y⟩) hy
  linarith [distOne_change hn hd y c, gap_comm c y]

end Papers.HeineShephard.Approximation
