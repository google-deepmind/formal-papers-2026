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

public import Papers.HeineShephard.Forcing.Rigidity

/-!
# The two chains have the same shift

The total horizontal face length vanishes at a minimizer. Both chains
therefore join the same endpoints. The equality of their first moments
makes their translated atomic slope distributions coincide.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory _root_.Set Sections

variable {K L : K2} {n : ℕ} {l : ℝ} {w : Fin n → ℝ}

theorem lower_displacement (hh : 0 < ht K) :
    (∫ x, x ∂leftLaw K) = lower K (ht K) - lower K 0 := by
  rw [leftLaw, slopes, integral_map (measurable_deriv _).aemeasurable (by fun_prop),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
  exact (lower_curve hh).delta le_rfl le_rfl hh.le

theorem upper_displacement (hh : 0 < ht K) :
    (∫ x, x ∂rightLaw K) = upper K (ht K) - upper K 0 := by
  rw [right_eq_left_turn, lower_displacement (by rwa [turn_ht]), turn_ht, upper, upper,
    sub_self, sub_zero]
  ring

theorem same_mean (hh : 0 < ht K) (h : faceLength K = 0) :
    (∫ x, x ∂leftLaw K) = ∫ x, x ∂rightLaw K := by
  rw [lower_displacement hh, upper_displacement hh]
  rw [faceLength_eq] at h
  have h₀ := bounds (K := K) (left_mem_Icc.mpr hh.le)
  have h₁ := bounds (K := K) (right_mem_Icc.mpr hh.le)
  linarith

theorem atomic_mean (hw : Law w) (t : ℝ) :
    (∫ x, x ∂atomic w (locations n t)) = t + ∑ i, w i * i.val := by
  rw [hw.atomic_integral]
  simp only [locations, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul]

theorem same_shift (hh : 0 < ht K) (h : faceLength K = 0) (hw : Law w)
    {t u : ℝ} (ht : leftLaw K = atomic w (locations n t))
    (hu : rightLaw K = atomic w (locations n u)) : t = u := by
  have he := same_mean hh h
  rw [ht, hu, atomic_mean hw, atomic_mean hw] at he
  exact add_right_cancel he

end Papers.HeineShephard.Arithmetic.Forcing
