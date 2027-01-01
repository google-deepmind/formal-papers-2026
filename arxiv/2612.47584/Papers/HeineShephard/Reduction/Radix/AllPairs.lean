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

public import Papers.HeineShephard.Reduction.Radix.Calibration
public import Papers.HeineShephard.Reduction.Radix.Kernel

/-!
# The full mixed-area matrix in §6.5

The entries involving two different digit images do not occur directly in
the cubic. The determinant formula (6.12) determines them, including the
boundary case where two adjacent slope intervals meet.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open VolumePolynomials MixedVolume
open scoped Pointwise

/-- Labels for the seed and the twenty-four images on the right of (6.9). -/
abbrev Source := Option (Digit × Fin 6)

/-- The seed and images of the signed sums. -/
def formal (U V : Tiles) : Source → Virtual.V
  | none => seed
  | some (a,i) => image a (K U V i)

/-- The corresponding planar bodies of a realization. -/
def branch (Z : Fin 6 → K2) : Source → K2
  | none => seed.P
  | some (a,i) => mapBody (R a) (Z i)

/-- Coefficients of one row of (6.9). -/
def row (U V : Tiles) (j : Fin 6) : Source → ℝ
  | none => q U V j
  | some (a,i) => coeff U V a j i

theorem formal_relation (U V : Tiles) (j : Fin 6) (Y : Virtual.V) :
    Virtual.polar (K U V j) Y =
      ∑ i, row U V j i * Virtual.polar (formal U V i) Y := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  exact K_polar U V j Y

private def actual (Z : K2) : Virtual.V := ⟨Z, 0⟩

private theorem actual_polar (Z W : K2) :
    Virtual.polar (actual Z) (actual W) = polar Z W := by
  simp [actual, Virtual.polar]

private theorem actual_image (a : Digit) (Z : K2) :
    image a (actual Z) = actual (mapBody (R a) Z) := by
  simp [image, actual, map_zero_body]

private theorem zero_range : InRange 0 := by
  simp [InRange, breadth]

variable {U V : Tiles} {Z : Fin 6 → K2} (h : (target U V).Data Z)
include h

theorem widths (a : Digit) (i : Fin 6) :
    width a (K U V i) = breadth (Z i) (normal a) := by
  rw [← normal_eq]
  exact h.w a i

theorem state_range (i : Fin 6) : InRange (Z i) := by
  obtain ⟨h₁, h₂⟩ := K_range U V i
  have hh : Virtual.ht (K U V i) = ht (Z i) := h.h i
  rw [inRange_iff, ← widths h, ← widths h, ← hh, Virtual.ht_sub]
  rw [inRange_iff] at h₁ h₂
  unfold width Virtual.breadth
  linarith

theorem translate_data (v : Fin 6 → P2) :
    (target U V).Data (fun i => translateBody (v i) (Z i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [h.h, ht, ht, breadth_translate]
  · intro i j
    rw [h.m, polar_translate_left, polar_translate_right]
  · intro a i
    rw [h.w, breadth_translate]
  · intro i a j
    rw [h.x, mapBody_translate, polar_translate_left, polar_translate_right]

private theorem same_height (i : Fin 6) :
    Virtual.ht (K U V i) = Virtual.ht (actual (Z i)) := by
  rw [Virtual.ht_sub (actual _)]
  simpa only [actual, ht_zero, sub_zero] using
    (show Virtual.ht (K U V i) = ht (Z i) from h.h i)

private theorem same_moment (i : Fin 6) :
    moment (K U V i) = moment (actual (Z i)) := by
  have he := widths h 0 i
  have hn : normal 0 = (3:ℝ) • xAxis := by simp [normal]
  simp only [width, Virtual.breadth, hn, breadth_scale] at he
  norm_num at he
  simp only [moment, Virtual.breadth, actual]
  have hz : breadth (0 : K2) xAxis = 0 := by simp [breadth]
  linarith

theorem state_branch (i : Fin 6) (s : Source) :
    Virtual.polar (K U V i) (formal U V s) = polar (Z i) (branch Z s) := by
  rcases s with _ | ⟨a,j⟩
  · change Virtual.polar (K U V i) seed = polar (Z i) seed.P
    rw [Virtual.polar_comm, seed_polar, same_moment h, ← seed_polar,
      polar_comm, ← actual_polar]
    rfl
  · exact h.x i a j

private theorem seed_image (a : Digit) (i : Fin 6) :
    Virtual.polar seed (image a (K U V i)) =
      polar seed.P (mapBody (R a) (Z i)) := by
  have hz : Both (actual (Z i)) := ⟨state_range h i, zero_range⟩
  rw [seed_polar, image_moment a (K_range U V i), same_height h, same_moment h,
    ← image_moment a hz, ← seed_polar, actual_image, ← actual_polar]
  rfl

private theorem two_images (a b : Digit) (i j : Fin 6) :
    Virtual.polar (image a (K U V i)) (image b (K U V j)) =
      polar (mapBody (R a) (Z i)) (mapBody (R b) (Z j)) := by
  have hz (t) : Both (actual (Z t)) := ⟨state_range h t, zero_range⟩
  have hm : Virtual.polar (K U V i) (K U V j) = polar (Z i) (Z j) := h.m i j
  rw [← actual_polar, ← actual_image, ← actual_image,
    polar_split a b (K_range U V i) (K_range U V j), polar_split a b (hz i) (hz j)]
  simp only [separatedArea, orderedArea, same_height h, same_moment h, hm, actual_polar]

theorem branch_branch (s t : Source) :
    Virtual.polar (formal U V s) (formal U V t) = polar (branch Z s) (branch Z t) := by
  rcases s with _ | ⟨a,i⟩ <;> rcases t with _ | ⟨b,j⟩
  · exact actual_polar seed.P seed.P
  · exact seed_image h b j
  · rw [Virtual.polar_comm, polar_comm]
    exact seed_image h a i
  · exact two_images h a b i j

theorem state_relation (i j : Fin 6) :
    polar (Z i) (Z j) = ∑ s, row U V i s * polar (branch Z s) (Z j) := by
  have hm : Virtual.polar (K U V i) (K U V j) = polar (Z i) (Z j) := h.m i j
  rw [← hm, formal_relation]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Virtual.polar_comm, state_branch h, polar_comm]

theorem branch_relation (i : Fin 6) (t : Source) :
    polar (Z i) (branch Z t) = ∑ s, row U V i s * polar (branch Z s) (branch Z t) := by
  rw [← state_branch h, formal_relation]
  simp only [branch_branch h]

end Papers.HeineShephard.Arithmetic.Radix

end
