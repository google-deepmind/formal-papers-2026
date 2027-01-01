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

public import Papers.HeineShephard.Forcing.Examples
public import Papers.HeineShephard.Three.Contacts
public import Papers.HeineShephard.Three.Hexagon
public import Papers.HeineShephard.VolumePolynomial.RightTrianglePrism

/-!
# The boundary of the hexagon in Figure 1

The section functions use the second coordinate as the independent
variable. Swapping the two coordinates therefore computes horizontal
lengths for the drawing. The inequalities include each jump at its slope.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Planar.Hexagon

open Arithmetic Sections VolumePolynomials VolumePolynomials.PlanarInteraction

private theorem sum_bars : body = ∑ i, bar ((1 / 2 : ℝ) • edge i) := by
  rw [body, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bar_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- The drawing has exactly six extreme points. -/
theorem six_vertices : Forcing.Polygon 6 body := by
  rw [sum_bars]
  apply Forcing.three_bars _ 1 <;> norm_num [edge]

private theorem lower_segment (w s u : ℝ) (hw : 0 ≤ w) :
    let K := bar (w * s, w)
    cumulative K (lower K) u = if s ≤ u then w else 0 := by
  intro K
  have hh : ht K = w := by simp [K, ht, breadth_bar, abs_of_nonneg hw]
  have line (x) (hx : x ∈ Set.Icc 0 (ht K)) : lower K x = s * (bottom K + x) := by
    obtain ⟨t, _, he⟩ := bar_mem.mp (lower_mem hx)
    have h₁ : t * (w * s) = lower K x := congrArg Prod.fst he
    have h₂ : t * w = bottom K + x := congrArg Prod.snd he
    rw [← h₁, ← h₂]
    ring
  have hc := lower_contact K u
  obtain ⟨hm, hg⟩ := hc
  split
  next h =>
    refine le_antisymm (hm.1.2.trans_eq hh) (hg ⟨by rw [hh]; exact ⟨hw, le_rfl⟩, ?_⟩)
    intro x hx
    rw [line x hx, line w (by rw [hh]; exact ⟨hw, le_rfl⟩)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hx.2.trans_eq hh))]
  next h =>
    have h₀ : (0 : ℝ) ∈ Set.Icc 0 (ht K) := ⟨le_rfl, ht_nonneg _⟩
    have he := hm.2 0 h₀
    rw [line 0 h₀, line _ hm.1] at he
    refine le_antisymm (le_of_not_gt fun h' => ?_) hm.1.1
    nlinarith only [he, mul_pos (sub_pos.mpr (lt_of_not_ge h)) h']

private theorem bars :
    swapBody body = bar (0, 1 / 2) + bar (1 / 2, 1) + bar (1 / 2, 1 / 2) := by
  rw [sum_bars, Fin.sum_univ_three, swapBody, mapBody_add, mapBody_add, bar_map, bar_map, bar_map]
  norm_num [edge]

private theorem central (v : P2) : Sections.turn (bar v) = bar v := by
  rw [Sections.turn, bar_map]
  change bar (-v) = _
  simpa using bar_scale (-1) v

/-- Both cumulative horizontal lengths, with the values at the three slopes. -/
theorem figure_one (u : ℝ) :
    let K := swapBody body
    cumulative K (lower K) u = cumulative K (upper K) u ∧
    cumulative K (lower K) u =
      if u < 0 then 0 else if u < 1 / 2 then 1 / 2 else if u < 1 then 3 / 2 else 2 := by
  intro K
  constructor
  · have h : Sections.turn K = K := by
      unfold K
      rw [bars, turn_add, turn_add, central, central, central]
    rw [cumulative_eq, cumulative_eq]
    exact congrArg (fun μ : MeasureTheory.Measure ℝ => μ.real (Set.Iic u))
      ((right_eq_left_turn K).trans (congrArg leftLaw h)).symm
  · have h₀ := lower_segment (1 / 2) 0 u (by norm_num)
    have h₁ := lower_segment 1 (1 / 2) u (by norm_num)
    have h₂ := lower_segment (1 / 2) 1 u (by norm_num)
    simp only [mul_zero, one_mul, mul_one] at h₀ h₁ h₂
    unfold K
    rw [bars, (cumulative_add _ _ _).1, (cumulative_add _ _ _).1, h₀, h₁, h₂]
    split_ifs <;> first | norm_num; done | linarith

end Papers.HeineShephard.Planar.Hexagon

end
end
