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

public import Papers.HeineShephard.Forcing.Cubic

/-!
# The exceptional square in Proposition 6.1
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

/-- The extra segment is vertical, so the shear projection has q = 0. -/
def squareDiagram (R : Type) [Field R] : Diagram Unit Unit R where
  q := 0
  label _ := 0
  height _ := 1
  mix _ _ := 2
  breadth _ _ := 1
  cross _ _ _ := 1

theorem square_cast : realTable (squareDiagram ℚ).table = (squareDiagram ℝ).table := by
  funext i j k
  cases i <;> cases j <;> cases k <;>
    norm_num [realTable, squareDiagram, Diagram.table]

theorem square_data : (squareDiagram ℝ).Data (fun _ => rectangle 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    norm_num [squareDiagram, ht, rectangle, breadth_add, breadth_bar]
  · intro i j
    norm_num [squareDiagram, polar_self, rectangle_area]
  · intro i j
    norm_num [squareDiagram, rectangle, breadth_add, breadth_bar]
  · intro i j k
    norm_num [squareDiagram, rectangle, mapBody_add, bar_map, polar_add_left, polar_add_right,
      polar_bars]

theorem square_places : (squareDiagram ℝ).Fits (marked (rectangle 1) 0 0) :=
  Diagram.placement_nonnegative le_rfl (Or.inr fun _ _ => rfl) square_data

theorem forces_square {Z : K2} (h : (squareDiagram ℝ).Fits (marked Z 0 0)) :
    ∃ p : P2, Z = translateBody p (rectangle 1) := by
  have hp : 0 < (squareDiagram ℝ).mix () () := by norm_num [squareDiagram]
  have hd : (squareDiagram ℝ).Data (fun _ => Z) := Diagram.Fits.data h hp
  have h₁ : 1 = ht Z := hd.h ()
  have h₂ : 2 = polar Z Z := hd.m () ()
  have h₃ : 1 = breadth Z (detDir (-(0 : ℝ), 1 - (0 : ℝ))) := hd.w () ()
  rw [neg_zero, sub_zero] at h₃
  have hm : polar Z (rectangle 1) = 2 := by
    rw [rectangle, polar_add_right, polar_bar, polar_bar, detDir_horizontal, abs_one,
      one_mul, ← h₁, ← h₃]
    norm_num
  apply polar_rigidity (by rw [rectangle_area zero_le_one]; norm_num)
  · rw [polar_self, rectangle_area zero_le_one, hm, mul_one]
  · rw [polar_comm, hm, h₂]

theorem marks_translate {Z W : K2} {t q : ℝ} {K : Mark → K3}
    (h : Equivalent K (marked Z t q)) {p : P2} (he : Z = translateBody p W) :
    Equivalent K (marked W t q) := by
  obtain ⟨T, hd, ht⟩ := h
  refine ⟨T, hd, ht.translate ?_⟩
  intro i
  cases i with
  | B _ =>
    exact ⟨Holonomy.embedXZ p, by simp only [marked, place, Bplane, he, mapBody_translate]⟩
  | C _ =>
    exact ⟨Holonomy.embedXY p, by simp only [marked, place, Cplane, he, mapBody_translate]⟩
  | S _ => exact ⟨0, (translateBody_zero _).symm⟩
  | I => exact ⟨0, (translateBody_zero _).symm⟩

/-- If the vertical diagram is realized at all, the first two bodies are unit squares
in the normalized planes. The third and fourth labels are fixed by the same map. -/
theorem square_rigidity {K : Mark → K3} (h : (squareDiagram ℝ).Fits K) :
    Equivalent K (marked (rectangle 1) 0 0) := by
  have hp : 0 < (squareDiagram ℝ).mix () () := by norm_num [squareDiagram]
  obtain ⟨T, B, C, a, b, ht, hf, hb⟩ := normalized_marks hp zero_lt_one h
  have h₀ : b () = 0 := abs_eq_zero.mp (hb ())
  obtain ⟨Z, hz, h'⟩ := standardize hp zero_lt_one h ht hf (r := 1) (a ()) 0 0 abs_one
    (by rw [h₀]; ring) h₀
  obtain ⟨p, he⟩ := forces_square h'
  exact marks_translate hz he

end Papers.HeineShephard.Arithmetic.Forcing
