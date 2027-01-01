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

public import Papers.HeineShephard.Five.BinarySlice

/-!
# The three coefficients in Proposition 5.3

The paper indexes by the exponent of the first variable. Here k
counts copies of the second, so Mₖ corresponds to its M_{d−k}.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials BinaryMixed PlanarExtrusion PlanarMixedForm Set MeasureTheory

variable {n : ℕ} {i j : Fin n} {h : ℝ}

private theorem back_prism {m : ℕ} (B : ConvexBody Plane) (C : Body m) :
    mapBody (back m) (prism B C) = C := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_prism.mp hy).2
  · intro hx
    obtain ⟨y, hy⟩ := B.nonempty
    exact ⟨join y x, ⟨(y, x), ⟨hy, hx⟩, rfl⟩, back_join _ _⟩

private theorem unit_mixed (m : ℕ) :
    coefficient volume m (unit m) (unit m) 1 = 1 := by
  have he : patternBody (unit m) (unit m) (firstPattern m 1) = fun _ => unit m := by
    funext j
    simp [patternBody]
  rw [coefficient, he, mixedVolume_diagonal volume (by simp)]
  exact unit_volume m

/-- The gap M_d − M_{d−1} before normalization. -/
def defect (m : ℕ) (h : ℝ) : ℝ := 2 * b h / ((m + 2 : ℕ) : ℝ)

theorem M_zero (m : ℕ) (hh : 0 < h) (hij : i ≠ j) :
    M i j (form m h i j) 0 = a h - b h + 2 * defect m h := by
  have he : patternBody (K₀ m h) (L m h) (firstPattern (m + 2) 0) = fun _ => K₀ m h := by
    funext j
    simp [patternBody, firstPattern]
  rw [M_corrected _ _ hij (by omega), coefficient, he, mixedVolume_diagonal volume (by simp)]
  change bodyVolume (K₀ m h) + _ = _
  rw [K₀, prism_volume, unit_volume, (base_areas hh).1]
  simp only [ite_true, correction, defect]
  ring

theorem M_one (m : ℕ) (hh : 0 < h) (hij : i ≠ j) :
    M i j (form m h i j) 1 = a h - b h + defect m h := by
  have he := first_prism (K₀_finite m h) (K₀_interior m h) (L m h)
  rw [L, front_prism, mixedArea_symm volume (mid h) (B₀ h), (mid_areas hh).2.1, unit_volume,
    (base_areas hh).1, back_prism, unit_mixed] at he
  rw [M_corrected _ _ hij (by omega), ← first_eq, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
    add_zero, K₀, L, defect]
  apply mul_left_cancel₀ (by positivity : (((m + 2 : ℕ) : ℝ)) ≠ 0)
  rw [he, mul_add, mul_div_cancel₀ _ (by positivity)]
  push_cast
  ring

theorem M_last (m : ℕ) (hh : 0 < h) (hij : i ≠ j) :
    M i j (form m h i j) (m + 2) = a h := by
  have he : patternBody (K₀ m h) (L m h) (firstPattern (m + 2) (m + 2)) =
      fun _ => L m h := by
    funext j
    simp [patternBody, firstPattern, j.isLt]
  rw [M_corrected _ _ hij le_rfl, coefficient, he, mixedVolume_diagonal volume (by simp),
    ite_eq_right (by omega : m + 2 ≠ 0), add_zero]
  change bodyVolume (L m h) = _
  rw [L, prism_volume, unit_volume, (mid_areas hh).1, mul_one]

theorem defect_bounds (m : ℕ) (hh : 0 < h) : 0 < defect m h ∧ defect m h ≤ b h := by
  have hd : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast show 2 ≤ m + 2 by omega
  have hb : 0 < b h := by unfold b; positivity
  exact ⟨div_pos (mul_pos (by norm_num) hb) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

end Papers.HeineShephard.Comparison.Sharp

end
