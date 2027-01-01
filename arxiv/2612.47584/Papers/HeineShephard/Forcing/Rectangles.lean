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

public import Papers.HeineShephard.Reduction.ShiftFrame

/-!
# The exceptional orientation in the shear section

With one reference segment projecting one plane to the reflection of the
other, the two projected sets fit, up to translation, in a rectangle of
area one half. Its mixed area bound works also for areas at most one half.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

/-- Centered rectangle of height one and horizontal width w when 0 ≤ w. -/
def rectangle (w : ℝ) : K2 := bar (w, 0) + bar (0, 1)

theorem rectangle_area {w : ℝ} (hw : 0 ≤ w) : area (rectangle w) = w := by
  simp [rectangle, area_plus, polar_bars, abs_of_nonneg hw]

theorem detDir_vertical (K : K2) (t : ℝ) :
    breadth K (detDir (0, t)) = |t| * breadth K xAxis := by
  have he : detDir (0, t) = (-t) • xAxis := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [he, breadth_scale, abs_neg]

theorem inside_rectangle {K : K2} {w : ℝ} (hw : 0 < w)
    (hx : breadth K xAxis = w) (hy : ht K = 1) :
    ∃ p, (K : Set P2) ⊆ translateBody p (rectangle w) := by
  let p : P2 := (support K xAxis - w / 2, support K yAxis - 1 / 2)
  refine ⟨p, ?_⟩
  intro x h
  apply (mem_translateBody p (rectangle w) x).mpr
  have h₁ : x.1 ≤ support K xAxis := le_support K xAxis h
  have h₂ : x.2 ≤ support K yAxis := le_support K yAxis h
  have h₃ : -x.1 ≤ support K (-xAxis) := le_support K (-xAxis) h
  have h₄ : -x.2 ≤ support K (-yAxis) := le_support K (-yAxis) h
  unfold ht breadth at hy
  unfold breadth at hx
  refine Set.mem_add.mpr ⟨(x.1 - p.1, 0), bar_mem.mpr ?_,
    (0, x.2 - p.2), bar_mem.mpr ?_, by ext <;> simp⟩
  · refine ⟨(x.1 - p.1) / w, ⟨(le_div_iff₀ hw).mpr ?_, (div_le_iff₀ hw).mpr ?_⟩, ?_⟩
    · dsimp [p]
      linarith
    · dsimp [p]
      linarith
    ext <;> simp [div_mul_cancel₀ _ hw.ne']
  refine ⟨x.2 - p.2, ⟨?_, ?_⟩, by ext <;> simp⟩ <;> dsimp [p] <;> linarith

theorem reflection_bound {K : K2} (hx : breadth K xAxis = 1 / 2) (hy : ht K = 1) :
    polar K (mapBody (tilt 0 (-1)) K) ≤ 1 := by
  obtain ⟨p, hp⟩ := inside_rectangle (by norm_num : (0 : ℝ) < 1 / 2) hx hy
  refine (polar_mono_left hp _).trans ?_
  rw [polar_translate_left, rectangle, polar_add_left, bar_polar, bar_polar,
    detDir_horizontal, detDir_vertical, ht_tilt, hy, breadth_map]
  have he : xAxis.comp (tilt 0 (-1)) = xAxis := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [he, hx]
  norm_num

theorem orientation {A V : ℝ} (hA : 0 < A) (hV : 1 / 2 < V)
    {B C : Unit → K2} {a b : Unit → ℝ}
    (hf : (diagram A V).Fits (place B C a b)) (hb : ∀ i, |b i| = 1) :
    b = (fun _ => 1) ∧ |a ()| = 1 := by
  have hp : 0 < (diagram A V).mix () () := mul_pos (by norm_num) hA
  rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp (hb ()) with h | h
  · have hh : ht (C ()) = 1 := hf.height_C hp ()
    have hw : breadth (C ()) (detDir (-a (), 1 - b ())) = 1 := hf.width_C () ()
    rw [h, sub_self, detDir_horizontal, abs_neg, hh, mul_one] at hw
    exact ⟨by funext i; exact h, hw⟩
  obtain ⟨B', C', h'⟩ := hf.move 1 (a () / 2) abs_one
  have he : (fun i => 1 * a i + a () / 2 * (b i - 1)) = fun _ => (0 : ℝ) := by
    funext i
    cases i
    rw [h]
    ring
  rw [he] at h'
  have hg := h'.identify hp
  have hh : ht (B' ()) = 1 := hg.height_C hp ()
  have hw : breadth (B' ()) (detDir (-0, 1 - b ())) = 1 := hg.width_C () ()
  have hm : polar (B' ()) (mapBody (tilt 0 (b ())) (B' ())) = 2 * V :=
    hg.cross () () ()
  rw [h] at hm
  rw [h, neg_zero, detDir_vertical] at hw
  norm_num at hw
  linarith [reflection_bound (by linarith) hh, hm]

end Papers.HeineShephard.Arithmetic.Forcing
