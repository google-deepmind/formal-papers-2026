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

public import Papers.HeineShephard.Forcing.WidthTail

/-!
# The shear equation excludes a polygon

The shear shifts the width function by one. Convexity of the width of
the remaining summand forces every affine tail to continue backwards.
Positive height makes that continuation eventually negative.
This gives a direct alternative to counting the distinct edge directions.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

theorem width_shear (K : K2) (t : ℝ) : w (shear K) t = w K (t - 1) := by
  rw [w, w, shear, breadth_map]
  apply congrArg (breadth K)
  apply ContinuousLinearMap.ext
  intro x
  simp
  ring

theorem convex_width (K : K2) (t : ℝ) :
    2 * w K (t + 1) ≤ w K t + w K (t + 2) := by
  let l := fun r : ℝ => xAxis + r • (-yAxis)
  have he : l t + l (t + 2) = (2 : ℝ) • l (t + 1) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [l]
    ring
  have hb := breadth_subadd K (l t) (l (t + 2))
  rw [he, breadth_scale_pos K _ (by norm_num : (0 : ℝ) ≤ 2)] at hb
  exact hb

theorem backward {K J : K2} (he : ∀ t, 2 * w K t = w J t + w K (t - 1))
    {a b : ℝ} (h : ∀ t, a ≤ t → w K t = b + t) : ∀ t, a - 1 ≤ t → w K t = b + t := by
  intro t ht
  have hc := convex_width J (t + 1)
  have h₁ := h (t + 1) (by linarith)
  have h₂ := h (t + 2) (by linarith)
  have h₃ := h (t + 3) (by linarith)
  have h₄ := he (t + 1)
  have h₅ := he (t + 2)
  have h₆ := he (t + 3)
  rw [show t + 1 - 1 = t by ring] at h₄
  rw [show t + 2 - 1 = t + 1 by ring] at h₅
  rw [show t + 3 - 1 = t + 2 by ring] at h₆
  rw [show t + 1 + 1 = t + 2 by ring, show t + 1 + 2 = t + 3 by ring] at hc
  linarith [convex_width K t]

theorem no_polygon {K J : K2} {v : P2} (hh : ht K = 1)
    (h : J + shear K = translateBody v (K + K)) :
    ¬IsFiniteHull (K : Set P2) := by
  have he (t : ℝ) : 2 * w K t = w J t + w K (t - 1) := by
    have H := congrArg (fun L => w L t) h
    rw [← width_shear, two_mul]
    simpa [w, breadth_add] using H.symm
  intro hp
  obtain ⟨a, b, hab⟩ := width_tail hp hh
  have hi (n : ℕ) : ∀ t, a - n ≤ t → w K t = b + t := by
    induction n with
    | zero => simpa using hab
    | succ n ih =>
      rw [Nat.cast_succ, ← sub_sub]
      exact backward he ih
  obtain ⟨n, hn⟩ := exists_nat_gt (a + b)
  have hx := hi n (a - n) le_rfl
  have hh' : 0 ≤ w K (a - n) := breadth_nonneg _ _
  linarith

/-- The kernel relation (6.6) follows already from the three mixed areas
and the two diagonal areas. The identity determines a translate of 2K. -/
theorem shear_equation {K J : K2} (hA : area K = 2 / 3) (hV : mixed K = 5 / 6)
    (hJ : polar J J = 0) (hKJ : polar K J = 1) (hRJ : polar (shear K) J = 2) :
    ∃ v, J + shear K = translateBody v (K + K) := by
  have hr : area (shear K) = 2 / 3 := by
    rw [shear, R, area_tilt, abs_one, one_mul, hA]
  apply polar_rigidity
  · rw [area_plus, polar_self, hA]
    norm_num
  · simp only [polar_add_left, polar_add_right]
    norm_num [polar_comm J K, polar_comm (shear K) K, polar_eq, polar_self, hV, hKJ, hA]
  simp only [polar_add_left, polar_add_right]
  rw [hJ, polar_comm J (shear K), hRJ, hKJ, polar_eq, polar_self, hr, hV]
  norm_num

end Papers.HeineShephard.Arithmetic.Forcing
