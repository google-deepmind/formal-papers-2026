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

public import Papers.HeineShephard.Forcing.Edges
public import Papers.HeineShephard.Reduction.SeriesBounds
public import Papers.HeineShephard.Reduction.SignedWidths

/-!
# The six signed sums in §6.3 and the final observation in §6.5

The centered sum is translated by half the sum of the generators so that
the support functions use segments from zero, as in the manuscript.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume.IndexedSeries MixedVolume.SeriesSupport
open scoped Pointwise

variable (U V : Tiles)

/-- Signed coefficient of the word in component `j`. -/
def weight (j : Fin 6) (w : Word) : ℝ := mass U V w.val j

theorem weight_sum (j : Fin 6) : Summable fun w : Word => |weight U V j w| :=
  (summable_mass U V j).comp_injective (Subtype.val_injective (p := Normal))

/-- Directed segment vector of the word in component `j`. -/
def generator (j : Fin 6) (w : Word) : P2 := weight U V j w • dir w.val

theorem generator_sum (j : Fin 6) : Summable fun w => ‖generator U V j w‖ := by
  simpa only [generator, norm_smul, Real.norm_eq_abs, dir_norm, mul_one] using weight_sum U V j

/-- The origin-symmetric sum of the centred segments. -/
def centered (j : Fin 6) : K2 := segmentSeriesBody (generator U V j) (generator_sum U V j)

/-- The translation taking centred segments to segments based at zero. -/
def halfSum (j : Fin 6) : P2 := (1 / 2 : ℝ) • ∑' w : Word, generator U V j w

/-- Minkowski series of segments based at the origin. -/
def body (j : Fin 6) : K2 := translateBody (halfSum U V j) (centered U V j)

theorem signed_eq (j : Fin 6) (h : ∀ w, 0 ≤ weight U V j w) (l : L2) :
    signed (weight U V j) l = support (body U V j) l := by
  have hs := generator_sum U V j
  have hl := summable_abs_image l _ hs
  rw [body, support_translate, halfSum, map_smul, smul_eq_mul, l.map_tsum hs.of_norm,
    centered, support_series, ← mul_add, ← hl.of_abs.tsum_add hl, ← tsum_mul_left, signed]
  apply tsum_congr
  intro w
  rw [generator, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (h w)]
  rcases le_total (l (dir w.val)) 0 with hn | hp
  · rw [max_eq_right hn, abs_of_nonpos hn]
    ring
  · rw [max_eq_left hp, abs_of_nonneg hp]
    ring

private theorem bar_subset (j : Fin 6) (w : Word) :
    (bar (generator U V j w) : Set P2) ⊆ centered U V j := by
  intro x hx
  apply (mem_iff_le_support _).mpr
  intro l
  apply (le_support _ l hx).trans
  rw [support_bar, centered, support_series]
  have h := (summable_abs_image l _ (generator_sum U V j)).le_tsum w (fun _ _ => abs_nonneg _)
  linarith

theorem weight_pos (j : Fin 6) (hj : j < 5) (w : Word) : 0 < weight U V j w :=
  Rat.cast_pos.mpr (mass_first U V _ _ hj)

/-- The first five entries are support functions of bodies of positive area. -/
theorem first_five (j : Fin 6) (hj : j < 5) :
    0 < area (body U V j) ∧ ∀ l, signed (weight U V j) l = support (body U V j) l := by
  refine ⟨?_, signed_eq U V j (fun w => (weight_pos U V j hj w).le)⟩
  let a : Word := ⟨[1], by simp [Normal]⟩
  let b : Word := ⟨[2], by simp [Normal]⟩
  have h := (polar_mono_left (bar_subset U V j b) _).trans
    (polar_mono_right (bar_subset U V j a) (centered U V j))
  rw [polar_bars, polar_self] at h
  have ha : slope a.val = 1 / 4 := by norm_num [a, slope]
  have hb : slope b.val = 2 / 4 := by norm_num [b, slope]
  simp only [generator, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dir, mul_one, ha, hb] at h
  rw [body, area_translate]
  have hp := mul_pos (weight_pos U V j hj b) (weight_pos U V j hj a)
  linarith [(le_abs_self _).trans h]

/-- The sixth signed sum is a support function exactly when (6.7) has no permitted match. -/
theorem sixth_iff :
    (∃ K : K2, ∀ l, signed (weight U V 5) l = support K l) ↔
      ¬ ∃ w : Digits, w.head? ≠ some 0 ∧
        U 1 ++ Machines.spell U w = V 1 ++ Machines.spell V w := by
  constructor
  · rintro ⟨K, hK⟩ ⟨w, hw, he⟩
    let u : Word := ⟨w.reverse, by simpa [Normal] using hw⟩
    have hu := mass_of_support (weight_sum U V 5) K hK u
    apply hu.not_gt
    have hu' := (mass_last U V u.val).mpr (by simpa [u] using he)
    unfold weight
    exact_mod_cast hu'
  · intro hn
    refine ⟨_, signed_eq U V 5 fun w => ?_⟩
    apply Rat.cast_nonneg.mpr
    exact not_lt.mp fun h => hn ⟨w.val.reverse, w.property, (mass_last U V _).mp h⟩

/-- Each terminating slope in [0,1) occurs as an exposed edge of K₁, and
in fact of each of the first five bodies. -/
theorem terminating_edges (j : Fin 6) (hj : j < 5) (k i : ℕ) (hi : i < 4 ^ k) :
    let s := (i : ℝ) / 4 ^ k
    ∃ (a : P2) (t : ℝ), 0 < t ∧ (transverse s).toExposed (body U V j : Set P2) =
      (translateBody a (bar (t • (s, (1 : ℝ)))) : Set P2) := by
  let s := (i : ℝ) / 4 ^ k
  obtain ⟨w, hw⟩ := terminating k i hi
  have he (v : Word) :
      transverse s (generator U V j v) = weight U V j v * (slope v.val - s) := by
    rw [generator, map_smul, smul_eq_mul, transverse_apply, dir, mul_one]
  have hn (v : Word) (hv : v ≠ w) : transverse s (generator U V j v) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (weight_pos U V j hj v).ne' (sub_ne_zero.mpr
      fun h => hv (slope_injective (h.trans hw.symm)))
  obtain ⟨b, hb⟩ := exposed_face_eq_centered_segment (transverse s) _
    (generator_sum U V j) w (by
      rw [he, hw, show (i : ℝ) / 4 ^ k = s from rfl, sub_self, mul_zero]) hn
  refine ⟨halfSum U V j + b, weight U V j w, weight_pos U V j hj w, ?_⟩
  have hg : generator U V j w = weight U V j w • (s, (1 : ℝ)) := by rw [generator, dir, hw]
  change (transverse s).toExposed (body U V j : Set P2) =
    (translateBody _ (bar (weight U V j w • (s, (1 : ℝ)))) : Set P2)
  rw [body, Forcing.exposed_translate, ← hg]
  change halfSum U V j +ᵥ (transverse s).toExposed (segmentSeries _) = _
  rw [hb, coe_translateBody, add_vadd]
  congr 1
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, bar_mem.mpr ⟨t, t.property, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := bar_mem.mp hy
    exact ⟨⟨t, ht⟩, rfl⟩

end Papers.HeineShephard.Arithmetic.Radix
end
