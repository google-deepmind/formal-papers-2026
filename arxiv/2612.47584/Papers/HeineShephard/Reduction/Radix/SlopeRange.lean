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

public import Papers.HeineShephard.Reduction.Directions

/-! # The bounding parallelogram and the determinant identity (6.11)–(6.12) -/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix
open VolumePolynomials
open scoped Pointwise

/-- The linear form supplied by the two projections for digit a. -/
def normal (a : Digit) : L2 := (3 : ℝ) • xAxis - (a.val : ℝ) • yAxis

@[simp] theorem normal_apply (a : Digit) (v : P2) :
    normal a v = 3 * v.1 - a.val * v.2 := rfl

/-- Equation (6.11) in the two coordinates x, t−x. -/
def InRange (K : K2) : Prop := breadth K xAxis + breadth K (yAxis - xAxis) = ht K

/-- Displacement from the lowest to the highest point. -/
def rise (K : K2) : P2 := (breadth K xAxis, ht K)

theorem inRange_iff (K : K2) : InRange K ↔
    breadth K (normal 0) + breadth K (normal 3) = 3 * ht K := by
  have h₀ : normal 0 = (3 : ℝ) • xAxis := by simp [normal]
  have h₃ : normal 3 = (-3 : ℝ) • (yAxis - xAxis) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [normal_apply]
    change 3 * x.1 - ((3 : Digit).val : ℝ) * x.2 = -3 * (x.2 - x.1)
    norm_num
    ring
  rw [h₀, h₃, breadth_scale, breadth_scale, InRange]
  norm_num
  constructor <;> intro h <;> linarith

variable {K L : K2} {a b : Digit}

/-- Both opposite corners occur. Every point lies in the resulting parallelogram. -/
theorem InRange.corners (h : InRange K) :
    ∃ p ∈ K, ∃ q ∈ K, p - q = rise K ∧ ∀ x ∈ K,
      0 ≤ (x - q).1 ∧ (x - q).1 ≤ breadth K xAxis ∧
      0 ≤ (x - q).2 - (x - q).1 ∧ (x - q).2 - (x - q).1 ≤ breadth K (yAxis - xAxis) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_breadth K yAxis
  have hx := sub_le_breadth K xAxis hp hq
  have hy := sub_le_breadth K (yAxis - xAxis) hp hq
  change p.2 - q.2 = ht K at hpq
  unfold InRange at h
  simp only [_root_.sub_apply, xAxis_apply, yAxis_apply] at hx hy
  refine ⟨p, hp, q, hq, Prod.ext ?_ hpq, ?_⟩
  · change p.1 - q.1 = breadth K xAxis
    linarith
  intro x hx'
  have hu := sub_le_breadth K xAxis hp hx'
  have hv := sub_le_breadth K (yAxis - xAxis) hp hx'
  have hw := sub_le_breadth K (yAxis - xAxis) hx' hq
  refine ⟨?_, sub_le_breadth K xAxis hx' hq, ?_, ?_⟩
  all_goals
    simp only [_root_.sub_apply, xAxis_apply, yAxis_apply, Prod.fst_sub,
      Prod.snd_sub] at hu hv hw ⊢
    linarith

theorem InRange.lowest (h : InRange K) : ∃! q : P2, q ∈ K ∧ ∀ x ∈ K, q.2 ≤ x.2 := by
  obtain ⟨p, hp, q, hq, he, hc⟩ := h.corners
  refine ⟨q, ⟨hq, fun x hx => ?_⟩, ?_⟩
  · have ⟨hu, _, hv, _⟩ := hc x hx
    simp only [Prod.fst_sub, Prod.snd_sub] at hu hv
    linarith
  · rintro x ⟨hx, hmin⟩
    have ⟨hu, _, hv, _⟩ := hc x hx
    simp only [Prod.fst_sub, Prod.snd_sub] at hu hv
    exact Prod.ext (by linarith [hmin q hq]) (by linarith [hmin q hq])

private def diagonal (K : K2) := breadth K xAxis • ((1,1) : P2)
private def vertical (K : K2) := breadth K (yAxis - xAxis) • ((0,1) : P2)

private theorem add_edges (h : InRange K) : diagonal K + vertical K = rise K := by
  unfold InRange at h
  ext <;> simp [diagonal, vertical, rise, h]

private theorem small_bar {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (v : P2) :
    (s-t/2) • v ∈ bar (t • v) := by
  rcases lt_or_eq_of_le (hs.trans hst) with ht|ht
  · apply bar_mem.mpr
    refine ⟨(s-t/2)/t, ⟨(le_div_iff₀ ht).mpr ?_, (div_le_iff₀ ht).mpr ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [smul_smul, div_mul_cancel₀ _ ht.ne']
  · subst t
    have h : s = 0 := by linarith
    exact bar_mem.mpr ⟨0, by constructor <;> norm_num, by simp [h]⟩

private theorem enclosure (h : InRange K) :
    ∃ v, (K : Set P2) ⊆ (translateBody v (bar (diagonal K) + bar (vertical K)) : Set P2) := by
  obtain ⟨_, _, q, _, _, hc⟩ := h.corners
  refine ⟨q + (1/2:ℝ) • (diagonal K + vertical K), ?_⟩
  rw [coe_translateBody, ConvexBody.coe_add]
  intro x hx
  obtain ⟨hu, hu', hv, hv'⟩ := hc x hx
  refine ⟨_, Set.add_mem_add (small_bar hu hu' (1,1))
    (small_bar hv hv' (0,1)), ?_⟩
  dsimp only
  rw [vadd_eq_add]
  ext <;> simp [diagonal, vertical] <;> ring

theorem InRange.linear (h : InRange K) (l : L2) (h₀ : 0 ≤ l (0, 1)) (h₁ : 0 ≤ l (1, 1)) :
    breadth K l = l (rise K) := by
  obtain ⟨v, hv⟩ := enclosure h
  obtain ⟨p, hp, q, hq, he, _⟩ := h.corners
  apply le_antisymm
  · have hb : breadth K l ≤
        breadth (translateBody v (bar (diagonal K) + bar (vertical K))) l :=
      breadth_le _ _ fun _ hx _ hy => sub_le_breadth _ _ (hv hx) (hv hy)
    have hu : 0 ≤ l (diagonal K) := by
      rw [diagonal, map_smul, smul_eq_mul]
      exact mul_nonneg (breadth_nonneg _ _) h₁
    have hw : 0 ≤ l (vertical K) := by
      rw [vertical, map_smul, smul_eq_mul]
      exact mul_nonneg (breadth_nonneg _ _) h₀
    rwa [breadth_translate, breadth_add, breadth_bar, breadth_bar, abs_of_nonneg hu,
      abs_of_nonneg hw, ← map_add, add_edges h] at hb
  · rw [← he, map_sub]
    exact sub_le_breadth K l hp hq

theorem InRange.linear_neg (h : InRange K) (l : L2) (h₀ : l (0, 1) ≤ 0) (h₁ : l (1, 1) ≤ 0) :
    breadth K l = -l (rise K) := by
  have he := h.linear (-l) (neg_nonneg.mpr h₀) (neg_nonneg.mpr h₁)
  rwa [breadth_neg, _root_.neg_apply] at he

theorem gap (h : a < b) : (a.val : ℝ) + 1 ≤ b.val := by
  exact_mod_cast (show a.val + 1 ≤ b.val from h)

private theorem ordered (h : a < b) (hK : InRange K) {v : P2} (hx : 0 ≤ v.1) (ht : 0 ≤ v.2) :
    breadth (mapBody (R a) K) (detDir (R b v)) = detDir (R b v) (R a (rise K)) := by
  rw [breadth_map]
  apply hK.linear
  all_goals
    simp only [ContinuousLinearMap.comp_apply, detDir_apply, R_apply]
    linarith [mul_le_mul_of_nonneg_right (gap h) ht]

/-- Equation (6.12), allowing consecutive digits with a common endpoint. -/
theorem separated (h : a < b) (hK : InRange K) (hL : InRange L) :
    polar (mapBody (R a) K) (mapBody (R b) L) = detDir (R b (rise L)) (R a (rise K)) := by
  rw [polar_comm]
  apply le_antisymm
  · obtain ⟨v, hv⟩ := enclosure hL
    have hs : (mapBody (R b) L : Set P2) ⊆
        (mapBody (R b) (translateBody v (bar (diagonal L) + bar (vertical L))) : Set P2) :=
      Set.image_mono hv
    have hh := polar_mono_left hs (mapBody (R a) K)
    have hu := breadth_nonneg L xAxis
    have hw := breadth_nonneg L (yAxis - xAxis)
    rw [mapBody_translate, mapBody_add, bar_map, bar_map, polar_translate_left,
      polar_add_left, bar_polar, bar_polar,
      ordered h hK (v := diagonal L) (by simpa [diagonal] using hu) (by simpa [diagonal] using hu),
      ordered h hK (v := vertical L) (by simp [vertical]) (by simpa [vertical] using hw)] at hh
    apply hh.trans
    rw [← add_edges hL, map_add]
    simp only [detDir_apply, Prod.fst_add, Prod.snd_add]
    exact le_of_eq (by ring)
  · obtain ⟨p, hp, q, hq, he, _⟩ := hL.corners
    have hp' : R b p ∈ mapBody (R b) L := Set.mem_image_of_mem _ hp
    have hq' : R b q ∈ mapBody (R b) L := Set.mem_image_of_mem _ hq
    have hh := polar_endpoint hp' hq' (mapBody (R a) K)
    rw [← map_sub, he,
      ordered h hK (v := rise L) (breadth_nonneg L xAxis) (ht_nonneg L)] at hh
    exact hh

end Papers.HeineShephard.Arithmetic.Radix

end
