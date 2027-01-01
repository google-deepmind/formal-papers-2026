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

public import Papers.HeineShephard.Three.Cumulative
public import Papers.HeineShephard.Sections.Shear

/-!
# Where the supporting lines touch

The right limit of the contact abscissae selects the rightmost maximizer,
even when the supporting line contains an edge. Reflection gives the
leftmost contact on the upper boundary.
-/

@[expose] public section

namespace Papers.HeineShephard.Sections

open Arithmetic MeasureTheory Filter Set Topology
open scoped Pointwise

variable {K : K2}

private theorem cumulative_zero (h : ht K = 0) (f : ℝ → ℝ) (s : ℝ) :
    cumulative K f s = 0 := by
  rw [cumulative_eq, measureReal_def]
  apply le_antisymm _ ENNReal.toReal_nonneg
  refine (ENNReal.toReal_mono (measure_ne_top (slopes (ht K) f) univ)
    (measure_mono (subset_univ _))).trans ?_
  simp [slopes_mass, h]

private theorem left_tracks_all (K : K2) : Tracks (leftLaw K) (profile K) := by
  rcases (ht_nonneg K).eq_or_lt with h | h
  · have hp (s : ℝ) : profile K s = -lower K 0 := by
      obtain ⟨x, hx, he, _⟩ := profile_max K s
      have hx' : x = 0 := le_antisymm (hx.2.trans_eq h.symm) hx.1
      rw [he, hx', mul_zero, zero_sub]
    have hz (s : ℝ) : (leftLaw K).real (Iic s) = 0 := by
      rw [leftLaw, ← cumulative_eq]
      exact cumulative_zero h.symm _ _
    intro s t hst
    have hz' : (leftLaw K).real (Iio s) = 0 :=
      le_antisymm ((measureReal_mono Iio_subset_Iic_self).trans_eq (hz s)) measureReal_nonneg
    simp [hp, hz, hz']
  · exact left_tracks h

private theorem left_add_all (K L : K2) : leftLaw (K + L) = leftLaw K + leftLaw L := by
  apply (left_tracks_all _).unique
  exact ((left_tracks_all K).add (left_tracks_all L)).congr (by
    intro s t
    rw [profile_add, profile_add])

/-- Both cumulative lengths are additive, including zero-width summands. -/
theorem cumulative_add (K L : K2) (s : ℝ) :
    cumulative (K + L) (lower (K + L)) s =
      cumulative K (lower K) s + cumulative L (lower L) s ∧
    cumulative (K + L) (upper (K + L)) s =
      cumulative K (upper K) s + cumulative L (upper L) s := by
  simp only [cumulative_eq]
  change (leftLaw (K + L)).real _ = (leftLaw K).real _ + (leftLaw L).real _ ∧
    (rightLaw (K + L)).real _ = (rightLaw K).real _ + (rightLaw L).real _
  rw [left_add_all, right_eq_left_turn, right_eq_left_turn, right_eq_left_turn,
    turn_add, left_add_all, measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ⟨rfl, rfl⟩

/-- At slope s the lower supporting line touches the body furthest to the
right at the cumulative horizontal length p(s). -/
theorem lower_contact (K : K2) (s : ℝ) :
    IsGreatest {x | x ∈ Icc 0 (ht K) ∧
      ∀ y ∈ Icc 0 (ht K), s * y - lower K y ≤ s * x - lower K x}
      (cumulative K (lower K) s) := by
  rcases (ht_nonneg K).eq_or_lt with h | h
  · rw [cumulative_zero h.symm, ← h]
    simp [IsGreatest, upperBounds]
  let μ := leftLaw K
  choose x hx hv hm using profile_max K
  have hs (t) := (lower_curve h).split (hx t) (s := t)
    (fun y hy => (hm t y hy).trans_eq (hv t))
  have hl : ∀ᶠ t in 𝓝[>] s, μ.real (Iic s) ≤ x t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (measureReal_mono (Iic_subset_Iio.mpr ht)).trans (hs t).1
  have hxt : Tendsto x (𝓝[>] s) (𝓝 (μ.real (Iic s))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (cumulative_limit μ s)
      hl (Eventually.of_forall fun t => (hs t).2)
  have hc : μ.real (Iic s) ∈ Icc 0 (ht K) :=
    isClosed_Icc.mem_of_tendsto hxt (Eventually.of_forall hx)
  have hlim := (lower_continuous h _ hc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hxt, Eventually.of_forall hx⟩)
  rw [cumulative_eq]
  refine ⟨⟨hc, fun y hy => ?_⟩, fun y hy => ((lower_curve h).split hy.1 hy.2).2⟩
  have ht' : Tendsto (fun t : ℝ => t) (𝓝[>] s) (𝓝 s) := tendsto_id.mono_left
    nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto
    ((ht'.mul tendsto_const_nhds).sub tendsto_const_nhds) ((ht'.mul hxt).sub hlim)
    (Eventually.of_forall fun t => (hm t y hy).trans_eq (hv t))

/-- The upper supporting line at slope s touches furthest to the left at
w − q(s), with the width w measured in the horizontal coordinate. -/
theorem upper_contact (K : K2) (s : ℝ) :
    IsLeast {x | x ∈ Icc 0 (ht K) ∧
      ∀ y ∈ Icc 0 (ht K), s * x - upper K x ≤ s * y - upper K y}
      (ht K - cumulative K (upper K) s) := by
  have he : cumulative K (upper K) s = cumulative (turn K) (lower (turn K)) s := by
    rw [cumulative_eq, cumulative_eq]
    exact congrArg (fun μ : Measure ℝ => μ.real (Iic s)) (right_eq_left_turn K)
  rw [he]
  have h := lower_contact (turn K) s
  rw [turn_ht] at h
  let q := cumulative (turn K) (lower (turn K)) s
  have hq : q ∈ Icc 0 (ht K) := h.1.1
  have reflect (x : ℝ) (hx : x ∈ Icc 0 (ht K)) : ht K - x ∈ Icc 0 (ht K) :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  refine ⟨⟨reflect q hq, ?_⟩, ?_⟩
  · intro y hy
    have hh := h.1.2 _ (reflect y hy)
    simp only [upper, sub_sub_cancel]
    linarith
  · intro x hx
    have hx' : ht K - x ≤ q := by
      refine h.2 ⟨reflect x hx.1, ?_⟩
      intro y hy
      have hh := hx.2 _ (reflect y hy)
      simp only [upper, sub_sub_cancel] at hh
      linarith
    exact sub_le_comm.mp hx'

end Papers.HeineShephard.Sections
