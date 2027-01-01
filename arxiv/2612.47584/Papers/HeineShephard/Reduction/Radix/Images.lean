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

public import Papers.HeineShephard.Reduction.Radix.SignedData

/-! # Widths and mixed areas of the four digit images -/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix
open VolumePolynomials
open Virtual (V)

local notation "H" => Virtual.ht
local notation "G" => Virtual.polar

/-- Horizontal displacement of the formal difference. -/
def moment (X : V) := Virtual.breadth X xAxis

/-- Width in the linear form 3x−at. -/
def width (a : Digit) (X : V) := Virtual.breadth X (normal a)

variable {a b : Digit} {X Y : V}

theorem K_breadth (U V' : Tiles) (j : Fin 6) (l : L2) :
    Virtual.breadth (K U V' j) l = (q U V' j : ℝ) * |l (0,1)| +
      ∑ a, ∑ i, coeff U V' a j i * Virtual.breadth (image a (K U V' i)) l := by
  have he (A : V) : Virtual.breadth A l = linearSupport A l + linearSupport A (-l) := by
    unfold Virtual.breadth breadth linearSupport
    ring
  have hs : linearSupport seed l + linearSupport seed (-l) = |l (0,1)| := by
    simp only [seed_support, _root_.neg_apply]
    rcases le_total (l (0,1)) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  rw [he, K_equation, K_equation, add_add_add_comm, ← mul_add, hs]
  simp only [he, Finset.sum_add_distrib, mul_add]

theorem image_height (a : Digit) (X : V) : H (image a X) = 4 * H X := by
  simp [Virtual.ht_sub, image, R, ht_tilt, mul_sub]

theorem image_moment (a : Digit) (h : Both X) :
    moment (image a X) = moment X + (a.val : ℝ) * H X := by
  have he (L : K2) (hl : InRange L) :
      breadth (mapBody (R a) L) xAxis = breadth L xAxis + a.val * ht L := by
    rw [breadth_map, hl.linear]
    · rfl
    · simp
    · simp only [ContinuousLinearMap.comp_apply, R_apply, mul_one, xAxis_apply]
      positivity
  simp only [moment, image, Virtual.breadth, he _ h.1, he _ h.2, Virtual.ht_sub]
  ring

theorem image_width (a : Digit) (X : V) : width a (image a X) = width a X := by
  have he : (normal a).comp (R a) = normal a := by
    apply ContinuousLinearMap.ext
    intro v
    simp
    ring
  simp only [width, Virtual.breadth, image, breadth_map, he]

/-- Linear contribution when the projection normal lies in a different digit interval. -/
def outside (a b : Digit) (X : V) :=
  if a < b then 3 * moment X + (3 * b.val - 4 * (a.val : ℝ)) * H X
  else if b < a then -(3 * moment X + (3 * b.val - 4 * (a.val : ℝ)) * H X)
  else 0

theorem width_split (a b : Digit) (h : Both X) :
    width a (image b X) = outside a b X + if b = a then width a X else 0 := by
  have ha : (a.val : ℝ) ≤ 3 := by exact_mod_cast (show a.val ≤ 3 by omega)
  rcases lt_trichotomy a b with hab | rfl | hba
  · have he (L : K2) (hl : InRange L) : breadth (mapBody (R b) L) (normal a) =
        3 * breadth L xAxis + (3 * b.val - 4 * (a.val : ℝ)) * ht L := by
      rw [breadth_map, hl.linear]
      · simp [rise]
        ring
      all_goals simp only [ContinuousLinearMap.comp_apply, normal_apply, R_apply]
      all_goals linarith [gap hab]
    simp only [outside, hab, ite_true, ite_eq_right hab.ne', width, image, Virtual.breadth,
      he _ h.1, he _ h.2, moment, Virtual.ht_sub]
    ring
  · simp [outside, image_width]
  · have he (L : K2) (hl : InRange L) : breadth (mapBody (R b) L) (normal a) =
        -(3 * breadth L xAxis + (3 * b.val - 4 * (a.val : ℝ)) * ht L) := by
      rw [breadth_map, hl.linear_neg]
      · simp [rise]
        ring
      all_goals simp only [ContinuousLinearMap.comp_apply, normal_apply, R_apply]
      all_goals linarith [gap hba, Nat.cast_nonneg (α := ℝ) a.val]
    simp only [outside, ite_eq_right hba.not_gt, hba, ite_true, ite_eq_right hba.ne, width, image,
      Virtual.breadth, he _ h.1, he _ h.2, moment, Virtual.ht_sub]
    ring

theorem seed_polar (X : V) : G seed X = moment X := by
  have he : detDir (0,1) = -xAxis := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  simp [seed, Virtual.polar, bar_polar, he, moment, Virtual.breadth]

theorem polar_same (a : Digit) (X Y : V) : G (image a X) (image a Y) = 4 * G X Y := by
  simp [Virtual.polar, image, R, polar_tilt, mul_sub]

/-- Determinant in (6.12) expanded in the signed heights and moments. -/
def orderedArea (a b : Digit) (X Y : V) :=
  4 * (((b.val : ℝ) - a.val) * H X * H Y + H X * moment Y - H Y * moment X)

theorem polar_ordered (hab : a < b) (hx : Both X) (hy : Both Y) :
    G (image a X) (image b Y) = orderedArea a b X Y := by
  simp only [Virtual.polar, image, separated hab hx.1 hy.1, separated hab hx.2 hy.1,
    separated hab hx.1 hy.2, separated hab hx.2 hy.2, orderedArea, Virtual.ht_sub,
    moment, Virtual.breadth, detDir_apply, R_apply, rise]
  ring

/-- The part of the mixed area obtained from displacements alone. -/
def separatedArea (a b : Digit) (X Y : V) :=
  if a < b then orderedArea a b X Y else if b < a then orderedArea b a Y X else 0

theorem polar_split (a b : Digit) (hx : Both X) (hy : Both Y) :
    G (image a X) (image b Y) =
      separatedArea a b X Y + if a = b then 4 * G X Y else 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [separatedArea, hab, hab.ne, polar_ordered hab hx hy]
  · simp [separatedArea, polar_same]
  · rw [Virtual.polar_comm]
    simp [separatedArea, hba.not_gt, hba, hba.ne', polar_ordered hba hy hx]

end Papers.HeineShephard.Arithmetic.Radix

end
