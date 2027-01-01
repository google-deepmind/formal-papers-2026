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

public import Papers.HeineShephard.Reduction.Radix.AllPairs
public import Papers.HeineShephard.Reduction.ZonoidPromise

/-!
# From the cubic (6.13) back to the four binary pairs

The reduction works on arbitrary tuples of binary words, with no promise
about the entries, the empty word, or the signs of the computed data.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume MixedVolume.SeriesSupport MixedVolume.CoefficientCoding

variable {U V : Tiles} {Z : Fin 6 → K2}

theorem recovered_equation (h : (target U V).Data Z) (hz : ∀ i, InQuadrant (Z i)) :
    Equation U V (fun i => support (Z i)) := by
  have hp : 0 < area (Z 0) := by
    have h₀ := positive_area U V
    rw [h.m, polar_self] at h₀
    linarith
  have ha (s : Source) : Anchored (branch Z s) := by
    rcases s with _ | ⟨a,j⟩
    · exact seed_anchored
    · exact ((hz j).image a).anchored
  intro i l
  have hr := anchored_kernel (branch Z) (row U V i) hp (hz i).anchored ha
    (state_relation h i i) (branch_relation h i) (state_relation h i 0) l
  have hs : support seed.P l = max (l (0,1)) 0 := by
    simpa [linearSupport, seed] using seed_support l
  simpa only [Fintype.sum_option, Fintype.sum_prod_type, row, branch, hs,
    SeriesSupport.support_map, coeff, mul_assoc, Finset.mul_sum] using hr

/-- After translating the planar states to their lowest points, the cubic
determines each of their support functions. -/
theorem recover (h : (target U V).Data Z) (i : Fin 6) :
    ∃ p, ∀ l, signed (weight U V i) l = support (translateBody p (Z i)) l := by
  choose v hv using fun j => (state_range h j).place
  exact ⟨v i, fun l => (unique U V (recovered_equation (translate_data h v) hv) i l).symm⟩

/-- The cubic (6.13) is realizable precisely in the absence of a match (6.7). -/
theorem T_iff (U V : Tiles) : T U V ∈ VolumeLocus 17 3 ↔ ¬ Match U V := by
  refine ⟨fun h => ?_, realizable_of_no_match U V⟩
  obtain ⟨W, hw⟩ := calibrated h
  obtain ⟨p, hp⟩ := recover hw 5
  exact (sixth_iff U V).mp ⟨_, hp⟩

/-- The positive case of (6.13) is realizable by origin-symmetric zonoids. -/
theorem zonoid (h : ¬ Match U V) : ZonoidRealizable (T U V) := by
  refine ZonoidRealizable.placement coordinates (show (1:ℝ) ≤ 4 by norm_num)
    (data_of_no_match U V h) fun i => ?_
  refine ⟨-halfSum U V i, ?_⟩
  rw [body, translateBody_translate, neg_add_cancel, translateBody_zero]
  exact segmentSeries_isZonoid _ _

end Papers.HeineShephard.Arithmetic.Radix

end
