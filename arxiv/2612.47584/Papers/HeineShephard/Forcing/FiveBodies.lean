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

public import Papers.HeineShephard.Forcing.Expansion
public import Papers.HeineShephard.Forcing.Series

/-!
# Realizing the rational cubic

The fifth body lies in the same plane as the second. Its mixed volumes
with the four marked bodies follow from the two horizontal widths.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

/-- The order b, c, s, i, e of the five summands in (6.5). -/
def fiveBodies : Option Mark → K3
  | none => Cplane E
  | some i => marked Z 1 1 i

theorem vertical_mixed : polar Z E = 1 ∧ polar (shear Z) E = 2 := by
  simp only [E, polar_bar, detDir_vertical, abs_one, one_mul]
  exact series_width

theorem extra_repeated (i : Option Mark) :
    triple (fiveBodies i) (Cplane E) (Cplane E) = 0 := by
  have he : polar E E = 0 := by simp [E, polar_self]
  rcases i with _ | i
  · exact triple_CCC _ _ _
  cases i <;> simp only [fiveBodies, marked, place]
  · rw [triple_cycle, triple_CCB, he, zero_mul]
  · exact triple_CCC _ _ _
  · rw [triple_cycle, triple_CCr, he]
  rw [triple_cycle, central, triple_CCr, he]

theorem extra_single (i j : Mark) :
    triple (marked Z 1 1 i) (marked Z 1 1 j) (Cplane E) = (extra i j : ℝ) := by
  have h₁ := vertical_mixed.1
  have h₂ : polar E (mapBody (tilt 1 1) Z) = 2 := by
    rw [polar_comm]
    exact vertical_mixed.2
  cases i <;> cases j <;> simp only [marked, place, extra]
  · rw [triple_BBC, polar_self, series_areas.1, vertical_height]
    norm_num
  · rw [triple_cycle, triple_CCB, h₁, series_height]
    norm_num
  · rw [triple_flip, triple_BCr, h₂]
    norm_num
  · rw [triple_flip, triple_BCI, h₁]
    norm_num
  · rw [triple_flip, triple_CCB, h₁, series_height]
    norm_num
  · rw [triple_CCC]
    norm_num
  · rw [triple_flip, triple_CCr, h₁]
    norm_num
  · rw [triple_flip, central, triple_CCr, h₁]
    norm_num
  · rw [triple_cycle, triple_BCr, h₂]
    norm_num
  · rw [triple_cycle, triple_CCr, h₁]
    norm_num
  · rw [← triple_cycle (Cplane E), triple_repeated_ref]
    norm_num
  · rw [← triple_cycle (Cplane E), triple_CSI, sub_self, detDir_horizontal, vertical_height]
    norm_num
  · rw [triple_cycle, triple_BCI, h₁]
    norm_num
  · rw [triple_cycle, central, triple_CCr, h₁]
    norm_num
  · rw [triple_swap, ← triple_cycle (Cplane E), triple_CSI, sub_self, detDir_horizontal,
      vertical_height]
    norm_num
  rw [← triple_cycle (Cplane E), central, triple_repeated_ref]
  norm_num

theorem five_table : bodyTable fiveBodies = realTable fiveTable := by
  have hf : (diagram (2 / 3) (5 / 6)).Fits (marked Z 1 1) :=
    Diagram.placement le_rfl ((data_iff _ _ Z).mpr ⟨series_height, series_areas⟩)
  funext i j k
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k
  · exact (extra_repeated none).trans Rat.cast_zero.symm
  · unfold bodyTable
    rw [← triple_cycle (fiveBodies (some k))]
    exact (extra_repeated (some k)).trans Rat.cast_zero.symm
  · unfold bodyTable
    rw [triple_swap]
    exact (extra_repeated (some j)).trans Rat.cast_zero.symm
  · unfold bodyTable
    rw [triple_cycle]
    exact extra_single j k
  · exact (extra_repeated (some i)).trans Rat.cast_zero.symm
  · unfold bodyTable
    rw [triple_flip]
    exact extra_single i k
  · exact extra_single i j
  rw [table_marks]
  exact hf i j k

theorem five_table_symmetric : TableSymm (realTable fiveTable) := by
  rw [← five_table]
  exact bodyTable_symm _

theorem five_realization :
    Realizes (fiveBodies ∘ five) (fun α => (fiveCubic α : ℝ)) := by
  rw [five_cast, ← five_table]
  exact evaluate_bodyTable dim3 five fiveBodies

end Papers.HeineShephard.Arithmetic.Forcing
